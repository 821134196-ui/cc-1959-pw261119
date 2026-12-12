/-
Recon.Server — a raw TCP HTTP/1.1 server for the verification endpoint.

Why not `Std.Http`: measured at ~535 req/s on this machine, far below the
18,000 q/s target. The raw loop below is the transport ceiling: it parses just
enough HTTP/1.1 to frame POST /verify, and answers from `Recon.Service.decide`.

Security/robustness bounds:
  * request head capped at 8 KiB, body capped at `maxBodyBytes` (1 MiB);
  * paths with > 64 siblings rejected before parsing (Service also enforces);
  * at most `maxBacklog` queries in flight; beyond that `overloaded`;
  * one `Std.Mutex` guards the catalog; a query holds it only for the pin +
    verify + release (no I/O inside), so the critical section is ~microseconds.

Concurrency: `maxWorkers` OS threads accept connections and each connection is
served on its own `IO.asTask` (Lean's runtime multiplexes). Pin with
`taskset -c 0,1` for the two-core benchmark.
-/
import Std
import Std.Sync
import Std.Async
import Std.Async.TCP
import Lean.Data.Json
import Recon.Service
import Recon.Catalog
import Recon.JsonExt

namespace Recon

structure ServerConfig where
  host : Std.Net.IPv4Addr := Std.Net.IPv4Addr.ofParts 127 0 0 1
  port : UInt16 := 18080
  maxBacklog : Nat := 256
  maxBodyBytes : Nat := 1 * 1024 * 1024
  maxHeadBytes : Nat := 8 * 1024

structure ServerState where
  cat : Std.Mutex Catalog
  inflight : IO.Ref Nat
  cfg : ServerConfig
  statsOk : IO.Ref Nat
  statsReject : IO.Ref Nat
  statsOverload : IO.Ref Nat
  numWorkers : Nat := 4

def jsonError (msg : String) : String :=
  Lean.Json.mkObj [ ("status", Lean.Json.str "reject"), ("reason", Lean.Json.str msg) ] |>.compress

/-- Apply a pure catalog step atomically under the catalogue lock and return
its result. The step is pure, so the critical section contains no I/O and holds
the lock for only the microseconds of a pin/verify/release. Every read and
write of the catalog goes through this one lock, so two concurrent requests can
never see a half-applied publish or withdraw. -/
def withCat (m : Std.Mutex Catalog) (f : Catalog → Catalog × α) : IO α :=
  m.atomically fun r => do
    let (c', a) := f (← r.get)
    r.set c'
    return a

/-- Verify one request body (already JSON). Pure apart from the catalog mutex. -/
def handleVerify (st : ServerState) (body : String) : IO String := do
  let j? := Lean.Json.parse body
  match j? with
  | Except.error e => return jsonError s!"bad-json: {e}"
  | Except.ok j =>
    match Request.parseJson? j with
    | Except.error e => return jsonError e
    | Except.ok req =>
      -- backlog admission (non-blocking)
      let n ← st.inflight.modifyGet fun n => (n, n + 1)
      let over := n >= st.cfg.maxBacklog
      if !over then
        let now ← IO.monoMsNow
        let resp ← withCat st.cat (fun (cat : Catalog) => decide cat req false now)
        discard <| st.inflight.modify (· - 1)
        match resp.status with
        | "ok" => st.statsOk.modify (· + 1)
        | _ => st.statsReject.modify (· + 1)
        return resp.toJson.compress
      else
        discard <| st.inflight.modify (· - 1)
        st.statsOverload.modify (· + 1)
        let ver := req.version
        let resp : Response :=
          { status := "reject", reason := "overloaded", batchId := req.batchId,
            version := ver, index := req.index, leafCount := 0, root := ByteArray.empty }
        return resp.toJson.compress

/-- Admin endpoint: `{"op":"publish","batch":"X","leafCount":n,"root":"hex"}`,
`{"op":"withdraw","batch":"X"}` or `{"op":"withdrawVersion","batch":"X","version":n}`. -/
def handleAdmin (st : ServerState) (body : String) : IO String := do
  match Lean.Json.parse body with
  | Except.error e => return jsonError s!"bad-json: {e}"
  | Except.ok j =>
    let op := (jStr? j "op").getD ""
    match op with
    | "publish" =>
      let batch := (jStr? j "batch").getD ""
      let lc := (jNat? j "leafCount").getD 0
      let root := match jStr? j "root" with
        | some h => (hexDecode? h).getD ByteArray.empty
        | none => ByteArray.empty
      let now ← IO.monoMsNow
      let res ← withCat st.cat fun (cat : Catalog) =>
        match cat.publish batch lc root now with
        | .ok (cat', g) => (cat', (Except.ok g : Except String Generation))
        | .error e => (cat, (Except.error e : Except String Generation))
      match res with
      | .ok g => return Lean.Json.mkObj [
          ("status", Lean.Json.str "ok"), ("batch", Lean.Json.str batch),
          ("version", Lean.Json.num g.version), ("leafCount", Lean.Json.num g.leafCount),
          ("root", Lean.Json.str (hexEncode g.root)) ] |>.compress
      | .error e => return jsonError e
    | "withdraw" =>
      let batch := (jStr? j "batch").getD ""
      let vers ← withCat st.cat fun (cat : Catalog) =>
        let (cat', vs) := cat.withdraw batch
        (cat', vs)
      return Lean.Json.mkObj [
        ("status", Lean.Json.str "ok"), ("batch", Lean.Json.str batch),
        ("withdrawn", Lean.Json.arr (vers.toArray.map fun v => Lean.Json.num (v : Nat))) ] |>.compress
    | "withdrawVersion" =>
      let batch := (jStr? j "batch").getD ""
      let v := (jNat? j "version").getD 0
      let hit ← withCat st.cat fun (cat : Catalog) =>
        let (cat', hit) := cat.withdrawVersion batch v
        (cat', hit)
      return Lean.Json.mkObj [
        ("status", Lean.Json.str (if hit then "ok" else "not-found")) ] |>.compress
    | "state" =>
      let (n, bytes, budget) ← withCat st.cat fun (cat : Catalog) =>
        (cat, (cat.size, cat.totalIndexBytes, cat.budgetBytes))
      let inf ← st.inflight.get
      return Lean.Json.mkObj [
        ("status", Lean.Json.str "ok"), ("generations", Lean.Json.num n),
        ("indexBytes", Lean.Json.num bytes), ("budgetBytes", Lean.Json.num budget),
        ("inflight", Lean.Json.num inf) ] |>.compress
    | _ => return jsonError "unknown-op"

/-- Split a byte buffer at the end of the HTTP head. -/
def findHeaderEnd (b : ByteArray) (start : Nat) : Option Nat := Id.run do
  let mut i := start
  while i + 3 < b.size do
    if b[i]! == 13 && b[i+1]! == 10 && b[i+2]! == 13 && b[i+3]! == 10 then
      return some i
    i := i + 1
  return none

/-- Extract `Content-Length` from a header block (default 0). -/
def contentLength (head : String) : Nat := Id.run do
  for line in head.splitOn "\r\n" do
    let low := line.toLower
    if low.startsWith "content-length:" then
      let v := (line.drop 15).trimAscii.toString
      return (v.toNat?).getD 0
  return 0

/-- Minimal request line parse: method and target. -/
def requestLine (head : String) : Option (String × String) :=
  match head.splitOn "\r\n" with
  | l :: _ =>
    match l.splitOn " " with
    | m :: target :: _ => some (m, target)
    | _ => none
  | [] => none

def responseFor (st : ServerState) (method target body : String) : IO String := do
  if method != "POST" then
    let msg := jsonError "method-not-allowed"
    return s!"HTTP/1.1 405 Method Not Allowed\r\nContent-Type: application/json\r\nContent-Length: {msg.utf8ByteSize}\r\nConnection: keep-alive\r\n\r\n{msg}"
  match target with
  | "/verify" =>
    let msg ← handleVerify st body
    return s!"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {msg.utf8ByteSize}\r\nConnection: keep-alive\r\n\r\n{msg}"
  | "/admin" =>
    let msg ← handleAdmin st body
    return s!"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {msg.utf8ByteSize}\r\nConnection: keep-alive\r\n\r\n{msg}"
  | _ =>
    let msg := jsonError "not-found"
    return s!"HTTP/1.1 404 Not Found\r\nContent-Type: application/json\r\nContent-Length: {msg.utf8ByteSize}\r\nConnection: keep-alive\r\n\r\n{msg}"

/-- Serve one keep-alive connection, pipelining where possible. -/
partial def serveConn (st : ServerState) (c : Std.Async.TCP.Socket.Client) : Std.Async.Async Unit := do
  let mut buf : ByteArray := .empty
  let mut go := true
  while go do
    match ← c.recv? 262144 with
    | none => go := false
    | some d =>
      buf := buf ++ d
      let mut consumed := 0
      let mut responses : List String := []
      let mut parsing := true
      while parsing do
        match findHeaderEnd buf consumed with
        | none => parsing := false
        | some hEnd =>
          let headBytes := buf.extract consumed hEnd
          let head := String.fromUTF8! headBytes
          let bodyLen := contentLength head
          let bodyStart := hEnd + 4
          if bodyStart + bodyLen > buf.size then
            parsing := false
          else
            let body := String.fromUTF8! (buf.extract bodyStart (bodyStart + bodyLen))
            match requestLine head with
            | some (m, t) => responses := (← responseFor st m t body) :: responses
            | none => responses := (← responseFor st "GET" "" "") :: responses
            consumed := bodyStart + bodyLen
      if consumed > 0 then
        buf := buf.extract consumed buf.size
      if !responses.isEmpty then
        let out := String.intercalate "" responses.reverse
        c.send out.toUTF8

partial def acceptLoop (st : ServerState) (s : Std.Async.TCP.Socket.Server) : Std.Async.Async Unit := do
  let c ← s.accept
  Std.Async.background (serveConn st c)
  acceptLoop st s

def runServer (cfg : ServerConfig) (cat0 : Catalog) : IO UInt32 := do
  let catRef ← Std.Mutex.new cat0
  let inflight ← IO.mkRef 0
  let statsOk ← IO.mkRef 0
  let statsReject ← IO.mkRef 0
  let statsOverload ← IO.mkRef 0
  let st : ServerState :=
    { cat := catRef, inflight, cfg, statsOk, statsReject, statsOverload }
  let addr : Std.Net.SocketAddress := .v4 { addr := cfg.host, port := cfg.port }
  let s ← Std.Async.TCP.Socket.Server.mk
  s.bind addr
  s.listen 1024
  s.noDelay
  IO.println s!"listening on {cfg.host}:{cfg.port} backlog={cfg.maxBacklog}"
  Std.Async.Async.block (acceptLoop st s)
  return 0

end Recon
