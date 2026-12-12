/-
Recon.Bundle — public, reproducible proof bundles.

A bundle file is JSON Lines. The first line is a manifest:

  {"type":"manifest","noPadding":true,
   "versions":[{"batch":"B1","version":1,"leafCount":9,"root":"<hex>"}, ...]}

Every following line is one query (one receipt) with its full proof path:

  {"type":"query","batch":"B1","version":1,"index":3,
   "content":"<hex>","path":["<hex>",...],"root":"<hex>"}

`version` is the settlement version the receipt was published under; `0` is
reserved for "current version at the time the query is served". `root` repeats
the published root so a bundle can be replayed and checked even if the manifest
and query lines are separated.

The generator is deterministic: content is `RCPT|<batch>|<index>|<amount>`
where `amount = 1000 + (index * 37) % 9000` unless a scenario overrides it.
Anyone can regenerate the bundles from the scenario names below and compare
byte-for-byte, and independently recompute every root and path from
Recon.Tree's build specification.

Scenarios (all are generated for `--scenario all`):

  empty      a zero-leaf batch (no valid query; root is the empty-tree root)
  single     one batch with exactly one leaf (empty path)
  lastlayer  batches of 2,3,5,9 leaves: right subtrees that are shorter than
             the left, and single-leaf subtrees below the top
  dupes      one leaf content placed at several indices in one batch, and the
             same content again in a different batch (content alone cannot
             identify a receipt)
  withdraw   versions 1..3 of one batch, with a query pinned to version 1
  badhash    malformed bundles: a 31-byte sibling, 33-byte sibling, odd-length
             hex, and a path with a sibling too few
-/
import Std
import Lean.Data.Json
import Recon.Tree
import Recon.JsonExt

namespace Recon

open Lean

structure ManifestEntry where
  batchId : String
  version : Nat
  leafCount : Nat
  root : ByteArray
  deriving Inhabited

structure Query where
  batchId : String
  version : Nat
  index : Nat
  content : ByteArray
  path : Array ByteArray
  root : ByteArray
  deriving Inhabited

structure Bundle where
  manifest : Array ManifestEntry
  queries : Array Query
  deriving Inhabited

def ManifestEntry.toJson (e : ManifestEntry) : Json :=
  Json.mkObj [ ("batch", Json.str e.batchId), ("version", Json.num e.version),
               ("leafCount", Json.num e.leafCount), ("root", Json.str (hexEncode e.root)) ]

def Query.toJson (q : Query) : Json :=
  Json.mkObj [ ("type", Json.str "query"), ("batch", Json.str q.batchId),
               ("version", Json.num q.version), ("index", Json.num q.index),
               ("content", Json.str (hexEncode q.content)),
               ("path", Json.arr (q.path.map (fun b => Json.str (hexEncode b)))),
               ("root", Json.str (hexEncode q.root)) ]

def Bundle.manifestJson (b : Bundle) : Json :=
  Json.mkObj [ ("type", Json.str "manifest"), ("padding", Json.str "none"),
               ("versions", Json.arr (b.manifest.map ManifestEntry.toJson)) ]

def Bundle.toJsonLines (b : Bundle) : String :=
  let lines := b.manifestJson.compress :: b.queries.toList.map (fun q => q.toJson.compress)
  String.intercalate "\n" lines ++ "\n"

private def parseHex (j : Json) (field : String) : Except String ByteArray :=
  match jStr? j field with
  | none => .error s!"missing field '{field}'"
  | some s =>
    match hexDecode? s with
    | none => .error s!"field '{field}' is not valid even-length hex"
    | some b => .ok b

def parseQuery (j : Json) : Except String Query := do
  if jStr? j "type" != some "query" then throw "not a query line"
  let batchId ← match jStr? j "batch" with
    | some s => pure s | none => throw "missing field 'batch'"
  let version ← match jNat? j "version" with
    | some n => pure n | none => throw "missing field 'version'"
  let index ← match jNat? j "index" with
    | some n => pure n | none => throw "missing field 'index'"
  let content ← parseHex j "content"
  let path ← match jArr? j "path" with
    | none => throw "missing field 'path'"
    | some arr =>
      arr.toList.mapM fun e =>
        match (e.getStr?).toOption with
        | none => throw "path element is not a string"
        | some s =>
          match hexDecode? s with
          | none => throw "path element is not valid even-length hex"
          | some b => pure b
  let root ← parseHex j "root"
  return { batchId, version, index, content, path := path.toArray, root }

def parseManifest (j : Json) : Except String (Array ManifestEntry) := do
  let versions ← match jArr? j "versions" with
    | some a => pure a | none => throw "manifest has no 'versions'"
  versions.mapM fun e => do
    let batchId ← match jStr? e "batch" with
      | some s => pure s | none => throw "manifest entry missing 'batch'"
    let version ← match jNat? e "version" with
      | some n => pure n | none => throw "manifest entry missing 'version'"
    let leafCount ← match jNat? e "leafCount" with
      | some n => pure n | none => throw "manifest entry missing 'leafCount'"
    let root ← parseHex e "root"
    pure { batchId, version, leafCount, root : ManifestEntry }

/-- Parse a bundle file. Returns manifest and queries; a malformed line is an
error with its 1-based line number. -/
def parseBundleFile (text : String) : Except String Bundle := do
  let lines := (text.splitOn "\n").toArray.filter (fun l => !l.trimAscii.isEmpty)
  if lines.size == 0 then throw "empty bundle file"
  let manifestJson ← match Json.parse lines[0]! with
    | Except.ok j => pure j
    | Except.error e => throw s!"line 1: bad JSON: {e}"
  let manifest ← parseManifest manifestJson
  let mut qs : Array Query := #[]
  for i in [1:lines.size] do
    let j ← match Json.parse lines[i]! with
      | Except.ok j => pure j
      | Except.error e => throw s!"line {i+1}: bad JSON: {e}"
    match parseQuery j with
    | Except.ok q => qs := qs.push q
    | Except.error e => throw s!"line {i+1}: {e}"
  return { manifest, queries := qs }

/-! ## Deterministic generation -/

def leafText (batchId : String) (idx : Nat) : ByteArray :=
  s!"RCPT|{batchId}|{idx}|{1000 + (idx * 37) % 9000}".toUTF8

structure BatchSpec where
  batchId : String
  leaves : List ByteArray
  deriving Inhabited

def mkBatchSpec (batchId : String) (n : Nat) (override : List (Nat × ByteArray) := []) : BatchSpec :=
  let leaves := (List.range n).map fun i =>
    match override.find? (fun p => p.1 == i) with
    | some p => p.2
    | none => leafText batchId i
  { batchId, leaves }

/-- Build the manifest and all per-leaf queries for one batch version. -/
def queriesFor (batchId : String) (version : Nat) (leaves : List ByteArray) : Array Query :=
  let hs := hashLeaves leaves
  let root := batchCommit batchId hs.size (mth hs)
  let arr := leaves.toArray
  (Array.range arr.size).map fun i =>
    { batchId, version, index := i, content := arr[i]!,
      path := buildPath hs i, root }

/-- One manifest entry per batch version: the last version listed wins as
"current"; earlier versions remain retained as retired. -/
def scenarioBatches (name : String) : List (BatchSpec × Nat) :=
  match name with
  | "empty" => [(mkBatchSpec "EMPTY-0" 0, 1)]
  | "single" => [(mkBatchSpec "SINGLE-1" 1, 1)]
  | "lastlayer" =>
    [ (mkBatchSpec "LAST-2" 2, 1), (mkBatchSpec "LAST-3" 3, 1),
      (mkBatchSpec "LAST-5" 5, 1), (mkBatchSpec "LAST-9" 9, 1) ]
  | "dupes" =>
    let dup : ByteArray := "RCPT|DUP-TWIN|same-receipt".toUTF8
    [ (mkBatchSpec "DUP-A" 8 [(2, dup), (5, dup)], 1),
      (mkBatchSpec "DUP-B" 8 [(1, dup)], 1) ]
  | "withdraw" =>
    [ (mkBatchSpec "SWAP-1" 6, 1), (mkBatchSpec "SWAP-2" 7, 2), (mkBatchSpec "SWAP-3" 7, 3) ]
  | _ => []

def scenarios : List String := ["empty", "single", "lastlayer", "dupes", "withdraw"]

/-- The malformed queries used by the `badhash` scenario. Each is encoded with
the bad path it is meant to exercise. -/
def badHashQueries : List Query :=
  let leaves := (mkBatchSpec "BADHASH-1" 0).leaves
  let _ := leaves
  let good := mkBatchSpec "BADHASH-1" 4
  let hs := hashLeaves good.leaves
  let root := batchCommit "BADHASH-1" 4 (mth hs)
  let p0 := buildPath hs 0
  let short := ByteArray.mk (Array.replicate 31 0)
  let long := ByteArray.mk (Array.replicate 33 0)
  let tooFew := p0.extract 0 (p0.size - 1)
  [ { batchId := "BADHASH-1", version := 1, index := 0, content := good.leaves.toArray[0]!,
      path := p0.set! 0 short, root },
    { batchId := "BADHASH-1", version := 1, index := 0, content := good.leaves.toArray[0]!,
      path := p0.set! 0 long, root },
    { batchId := "BADHASH-1", version := 1, index := 0, content := good.leaves.toArray[0]!,
      path := tooFew, root } ]

/-- Generate the full bundle for the given scenario names (duplicates removed). -/
def generateBundles (names : List String) : Bundle :=
  let names := names.eraseDups
  let pairs := names.flatMap scenarioBatches
  -- manifest: one entry per (batch, version)
  let manifest := pairs.map fun (b, v) =>
    let hs := hashLeaves b.leaves
    { batchId := b.batchId, version := v, leafCount := hs.size,
      root := batchCommit b.batchId hs.size (mth hs) : ManifestEntry }
  let queries := pairs.flatMap fun (b, v) => (queriesFor b.batchId v b.leaves).toList
  let queries := if names.contains "badhash" then queries ++ badHashQueries else queries
  let manifest := if names.contains "badhash" then
      manifest ++ [{ batchId := "BADHASH-1", version := 1, leafCount := 4,
                     root := batchCommit "BADHASH-1" 4 (mth (hashLeaves (mkBatchSpec "BADHASH-1" 4).leaves)) }]
    else manifest
  { manifest := manifest.toArray, queries := queries.toArray }

end Recon

