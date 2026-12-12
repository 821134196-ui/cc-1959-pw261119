/-
Recon.Service — the query semantics that every transport shares.

A response is always a *definitive* answer about exactly one version:

  ok          the leaf verified at (index, version); carries version + index
              + leafCount + root hex
  reject      the request was refused for a stated reason; carries the version
              it was decided against (or the version it named)

The decision procedure:
  1. parse and validate the request (hash lengths are checked here, before any
     pinning, so a malformed path never touches the catalog);
  2. admit against the backlog (bounded);
  3. pin exactly one generation with `Catalog.acquire` (current or named);
  4. verify against that snapshot only;
  5. release the pin and account the racked bytes.

Because the snapshot is taken once and used for one verification, a root swap
or withdrawal that happens concurrently can never make a single response mix
two versions: either the pin happened before the change (old version number,
verification against the old root) or after (rejection naming the withdrawn or
new version).
-/
import Std
import Recon.Tree
import Recon.Catalog
import Recon.Bundle
import Recon.JsonExt

namespace Recon

/-- One request as it arrives from any transport. `version = 0` means "whatever
is current when the request is admitted". -/
structure Request where
  batchId : String
  version : Nat
  index : Nat
  content : ByteArray
  path : Array ByteArray
  deriving Inhabited

/-- A response is tagged with the outcome and the version it was decided for.
`root` is the published root of that version (empty for rejections that never
resolved a version). -/
structure Response where
  status : String        -- "ok" | "reject"
  reason : String        -- "ok" | "withdrawn" | "unknown-version" | "index-out-of-range" | ...
  batchId : String
  version : Nat
  index : Nat
  leafCount : Nat
  root : ByteArray
  deriving Inhabited

def Response.toJson (r : Response) : Lean.Json :=
  Lean.Json.mkObj
    [ ("status", Lean.Json.str r.status)
    , ("reason", Lean.Json.str r.reason)
    , ("batch", Lean.Json.str r.batchId)
    , ("version", Lean.Json.num r.version)
    , ("index", Lean.Json.num r.index)
    , ("leafCount", Lean.Json.num r.leafCount)
    , ("root", Lean.Json.str (hexEncode r.root)) ]

/-- Maximum accepted content length (a receipt), in bytes. Anything larger is
rejected before hashing. -/
def maxContentBytes : Nat := 65536

/-- Parse a wire request from JSON, validating hex strictly. Field `version` may
be omitted (treated as 0 = current). -/
def Request.parseJson? (j : Lean.Json) : Except String Request := do
  let batchId ← match jStr? j "batch" with
    | some s => pure s | none => throw "missing field 'batch'"
  let version := (jNat? j "version").getD 0
  let index ← match jNat? j "index" with
    | some n => pure n | none => throw "missing field 'index'"
  let content ← match jStr? j "content" with
    | some s => match hexDecode? s with
      | some b => pure b
      | none => throw "invalid-hex-content"
    | none =>
      if let some a := jArr? j "content" then
        let bytes ← a.toList.mapM fun e =>
          match (e.getNat?).toOption with
          | some n => if n < 256 then pure n.toUInt8 else throw "invalid-byte"
          | none => throw "invalid-byte"
        pure (ByteArray.mk bytes.toArray)
      else throw "missing field 'content'"
  let path ← match jArr? j "path" with
    | none => throw "missing field 'path'"
    | some arr =>
      if arr.size > 64 then throw "path-too-long"
      else arr.toList.mapM fun e =>
        match (e.getStr?).toOption with
        | none => throw "invalid-hash-length"
        | some s =>
          match hexDecode? s with
          | none => throw "invalid-hash-length"
          | some b => pure b
  if content.size > maxContentBytes then throw "content-too-large"
  return { batchId, version, index, content, path := path.toArray }

/-- Pure decision procedure over a catalog snapshot-pin. The caller is
responsible for `acquire`/`release`/backlog accounting; this function does the
pin, the verify, and the release.

`overloaded` is supplied by the caller (true when the backlog was full). -/
def decide (cat : Catalog) (req : Request) (overloaded : Bool)
    (now : Nat) : Catalog × Response :=
  if overloaded then
    let ver :=
      match cat.currentByBatch.get? req.batchId with
      | some gen => (cat.entries.get? gen).map (·.version) |>.getD 0
      | none => req.version
    (cat, { status := "reject", reason := "overloaded", batchId := req.batchId,
            version := ver, index := req.index, leafCount := 0, root := ByteArray.empty })
  else if req.content.size > maxContentBytes then
    (cat, { status := "reject", reason := "content-too-large", batchId := req.batchId,
            version := req.version, index := req.index, leafCount := 0, root := ByteArray.empty })
  else if req.path.any (·.size != 32) then
    (cat, { status := "reject", reason := "invalid-hash-length", batchId := req.batchId,
            version := req.version, index := req.index, leafCount := 0, root := ByteArray.empty })
  else
    match cat.acquire req.batchId req.version with
    | (cat', .missing reason) =>
      (cat', { status := "reject", reason, batchId := req.batchId, version := req.version,
               index := req.index, leafCount := 0, root := ByteArray.empty })
    | (cat', .withdrawn v lc root) =>
      (cat', { status := "reject", reason := "withdrawn", batchId := req.batchId,
               version := v, index := req.index, leafCount := lc, root })
    | (cat', .ok snap) =>
      let res := verifyLeaf snap.batchId snap.leafCount req.index req.content
                   { siblings := req.path } snap.root
      let cat'' := cat'.release snap.gen
      let resp : Response :=
        if res.ok then
          { status := "ok", reason := "ok", batchId := snap.batchId, version := snap.version,
            index := req.index, leafCount := snap.leafCount, root := snap.root }
        else
          { status := "reject", reason := res.reason, batchId := snap.batchId,
            version := snap.version, index := req.index, leafCount := snap.leafCount,
            root := snap.root }
      (cat'', resp)

end Recon
