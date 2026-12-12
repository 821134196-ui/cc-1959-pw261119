/-
Recon.Main — command-line entry point.

  recon gen   --scenarios all --out data/bundle.jsonl
  recon test  [--bundle FILE]                 # interleaved cases, exit 1 on failure
  recon verify --bundle FILE [--sample N]     # replay a bundle offline
  recon serve --bundle FILE [--port N] [--budget-mb N]
  recon bench --bundle FILE [--offline] [--conns N] [--depth N]
               [--duration-ms N] [--swap-ms N] [--rate QPS]
  recon selftest                              # SHA vectors + spec examples

All commands print machine-readable JSON summary lines to stdout and human
detail to stderr, so a script can parse results while a reader follows along.
-/
import Std
import Lean.Data.Json
import Recon.JsonExt
import Recon.Bundle
import Recon.Tests
import Recon.Bench
import Recon.Server
import Recon.Service
import Recon.Catalog

namespace Recon

structure Args where
  positional : List String := []
  flags : Std.HashMap String String := ∅
  deriving Inhabited

def parseArgs (args : List String) : Args := Id.run do
  let mut pos : List String := []
  let mut flags : Std.HashMap String String := ∅
  let mut rest := args
  let mut going := true
  while going do
    match rest with
    | [] => going := false
    | a :: more =>
      rest := more
      if a.startsWith "--" then
        let key := (a.drop 2).toString
        match more with
        | v :: more' =>
          if v.startsWith "--" then
            flags := flags.insert key "true"
          else
            flags := flags.insert key v
            rest := more'
        | [] => flags := flags.insert key "true"
      else
        pos := pos ++ [a]
  return { positional := pos, flags }

def Args.get (a : Args) (key : String) (default : String) : String :=
  (a.flags.get? key).getD default

def Args.getNat (a : Args) (key : String) (default : Nat) : Nat :=
  match (a.flags.get? key).bind String.toNat? with
  | some n => n
  | none => default

def Args.has (a : Args) (key : String) : Bool := a.flags.contains key

def readBundle (path : String) : IO Bundle := do
  let text ← IO.FS.readFile path
  match parseBundleFile text with
  | Except.ok b => return b
  | Except.error e => throw (IO.userError s!"bundle parse failed: {e}")

partial def writeFileLines (path : String) (text : String) : IO Unit := do
  IO.FS.writeFile path text

def cmdGen (a : Args) : IO UInt32 := do
  let names :=
    let s := a.get "scenarios" "all"
    if s == "all" then scenarios ++ ["badhash"]
    else s.splitOn ","
  let b := generateBundles names
  let out := a.get "out" "data/bundle.jsonl"
  let dir := (System.FilePath.mk out).parent.getD "."
  IO.FS.createDirAll dir
  writeFileLines out b.toJsonLines
  IO.println (Lean.Json.mkObj [
    ("status", Lean.Json.str "ok"), ("out", Lean.Json.str out),
    ("versions", Lean.Json.num b.manifest.size),
    ("queries", Lean.Json.num b.queries.size) ] |>.compress)
  return 0

def cmdTest (a : Args) : IO UInt32 := do
  match runAll with
  | Except.error e =>
    IO.eprintln s!"test setup failed: {e}"
    IO.println (Lean.Json.mkObj [("status", Lean.Json.str "error"), ("detail", Lean.Json.str e)] |>.compress)
    return 2
  | Except.ok results =>
    let mut passed : Nat := 0
    let mut failed : Nat := 0
    for r in results do
      if r.passed then passed := passed + 1
      else
        failed := failed + 1
        IO.eprintln s!"FAIL {r.name}: {r.detail}"
    -- also replay the bundle file if provided
    if a.has "bundle" then
      let b ← readBundle (a.get "bundle" "")
      let offline ← benchOffline b 1
      IO.eprintln s!"bundle replay: {offline.count} queries"
    IO.println (Lean.Json.mkObj [
      ("status", Lean.Json.str (if failed == 0 then "ok" else "fail")),
      ("passed", Lean.Json.num passed), ("failed", Lean.Json.num failed),
      ("total", Lean.Json.num results.length) ] |>.compress)
    return (if failed == 0 then 0 else 1)

def cmdVerify (a : Args) : IO UInt32 := do
  let b ← readBundle (a.get "bundle" "data/bundle.jsonl")
  let iterations := a.getNat "iterations" 1
  let mut cat : Catalog := {}
  for e in b.manifest do
    match cat.publish e.batchId e.leafCount e.root 0 with
    | .ok (c, _) => cat := c
    | .error e => IO.eprintln s!"publish: {e}"
  let mut ok := 0
  let mut rejected := 0
  let mut reasons : Std.HashMap String Nat := ∅
  let t0 ← IO.monoNanosNow
  let mut total := 0
  for _ in [0:iterations] do
    for q in b.queries do
      let req : Request :=
        { batchId := q.batchId, version := q.version, index := q.index,
          content := q.content, path := q.path }
      let (cat', resp) := decide cat req false 0
      cat := cat'
      total := total + 1
      if resp.status == "ok" then ok := ok + 1
      else
        rejected := rejected + 1
        reasons := reasons.insert resp.reason ((reasons.get? resp.reason).getD 0 + 1)
  let t1 ← IO.monoNanosNow
  for (r, n) in reasons.toList do
    IO.eprintln s!"  reject[{r}] = {n}"
  let elapsed := max 1 (t1 - t0)
  IO.println (Lean.Json.mkObj [
    ("status", Lean.Json.str "ok"), ("queries", Lean.Json.num total),
    ("ok", Lean.Json.num ok), ("rejected", Lean.Json.num rejected),
    ("elapsed_ns", Lean.Json.num elapsed),
    ("qps", Recon.numF (total.toFloat * 1.0e9 / elapsed.toFloat)) ] |>.compress)
  return 0

def cmdServe (a : Args) : IO UInt32 := do
  let b ← readBundle (a.get "bundle" "data/bundle.jsonl")
  let mut cat : Catalog := {}
  for e in b.manifest do
    match cat.publish e.batchId e.leafCount e.root 0 with
    | .ok (c, _) => cat := c
    | .error e => IO.eprintln s!"publish: {e}"
  let cfg : ServerConfig :=
    { port := (a.getNat "port" 18080).toUInt16
      maxBacklog := a.getNat "backlog" 256 }
  let budgetMb := a.getNat "budget-mb" 256
  let cat2 : Catalog := { cat with budgetBytes := budgetMb * 1024 * 1024 }
  runServer cfg cat2

def cmdBench (a : Args) : IO UInt32 := do
  let b ← readBundle (a.get "bundle" "data/bundle.jsonl")
  if a.has "offline" then
    let stats ← benchOffline b (a.getNat "iterations" 20)
    IO.println (Lean.Json.mkObj [
      ("status", Lean.Json.str "ok"), ("mode", Lean.Json.str "offline"),
      ("latency", stats.toJson) ] |>.compress)
    return 0
  let addr : Std.Net.SocketAddress := .v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := (a.getNat "port" 18080).toUInt16 }
  let res ← benchOnline addr b (a.getNat "conns" 8) (a.getNat "depth" 32)
    (a.getNat "duration-ms" 5000) (a.getNat "swap-ms" 0) (a.getNat "rate" 0)
  IO.println res.toJson.compress
  return 0

/-- Known-answer self test: SHA vectors and the tree-spec examples. -/
def cmdSelftest : IO UInt32 := do
  let hex (s : String) := hexEncode s.toUTF8
  let failsRef ← IO.mkRef 0
  let check (name expected actual : String) : IO Unit := do
    if expected == actual then IO.eprintln s!"PASS {name}"
    else
      failsRef.modify (· + 1)
      IO.eprintln s!"FAIL {name}: expected {expected}, got {actual}"
  check "sha256(abc)" "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" (hexEncode (shaPlain "abc".toUTF8))
  check "sha256(empty)" "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" (hexEncode (shaPlain ByteArray.empty))
  check "leaf(abc)" "609f6e36d2405585188d5cfd761f407c7cc46a7d3f314c88270469dde315fcd1" (hexEncode (shaLeaf "abc".toUTF8))
  -- RFC 6962-style MTH example: leaves 0x00..0x03
  let leaves : List ByteArray := [ByteArray.mk #[0], ByteArray.mk #[1], ByteArray.mk #[2]]
  let hs := hashLeaves leaves
  let m := mth hs
  check "n=3 top recomputable" (hexEncode m) (hexEncode (shaNode (mth (hs.extract 0 2)) (mth (hs.extract 2 3))))
  let root := buildRoot "SELFTEST" leaves
  let p := buildPath hs 2
  let v := verifyLeaf "SELFTEST" 3 2 leaves.toArray[2]! { siblings := p } root
  if !v.ok then
    failsRef.modify (· + 1)
    IO.eprintln s!"FAIL n=3 verify: {v.reason}"
  else IO.eprintln "PASS n=3 verify"
  let fails ← failsRef.get
  IO.println (Lean.Json.mkObj [
    ("status", Lean.Json.str (if fails == 0 then "ok" else "fail")),
    ("failures", Lean.Json.num (fails : Nat)) ] |>.compress)
  return (if fails == 0 then 0 else 1)

def main (args : List String) : IO UInt32 := do
  let a := parseArgs args
  match a.positional with
  | ["gen"] => cmdGen a
  | ["test"] => cmdTest a
  | ["verify"] => cmdVerify a
  | ["serve"] => cmdServe a
  | ["bench"] => cmdBench a
  | ["selftest"] => cmdSelftest
  | cmd :: _ =>
    IO.eprintln s!"unknown command '{cmd}'"
    IO.eprintln "usage: recon gen|test|verify|serve|bench|selftest [flags]"
    return 2
  | [] =>
    IO.eprintln "usage: recon gen|test|verify|serve|bench|selftest [flags]"
    return 2

end Recon

def main (args : List String) : IO UInt32 := Recon.main args
