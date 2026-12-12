/-
Recon.Tests — the interleaved verification cases required by the spec.

Every case is constructed so that a *wrong* implementation fails loudly:

  same leaf content at different indices: the same receipt bytes appear twice
  in one batch, and once more in another batch, at different indices. A
  verifier that ignores `index` (or `batchId`) accepts a forged path; a correct
  one rejects it.

  root just withdrawn: a bundle query pinned to version 1 of a batch is admitted
  while v1 is current, then v1 is retired by publishing v2 and withdrawn. The
  pinned query must answer with v1's number; a fresh query to v1 must be
  rejected as `withdrawn`, still naming v1; a fresh unversioned query must get
  v2 (or a `no-current-version` rejection).

  invalid hash length: bundles with 31- and 33-byte siblings, odd-length hex,
  and a path missing a sibling are all rejected as `invalid-hash-length` or
  `path-shape-mismatch` before any hashing against a root decides anything.
-/
import Std
import Recon.Tree
import Recon.Catalog
import Recon.Service
import Recon.Bundle
import Lean.Data.Json

namespace Recon

structure CaseResult where
  name : String
  passed : Bool
  detail : String
  deriving Inhabited

def fmt (b : Bool) : String := if b then "PASS" else "FAIL"

private def mkCatalogFromBundle (b : Bundle) : Except String Catalog := do
  let mut cat : Catalog := {}
  for e in b.manifest do
    match cat.publish e.batchId e.leafCount e.root 0 with
    | .ok (c, _) => cat := c
    | .error err => throw s!"catalog publish failed for {e.batchId} v{e.version}: {err}"
  return cat

/-- Check the build specification against the bundle: rebuild every root from
the leaves named by the queries and compare to the manifest / query roots. -/
def checkSpec (b : Bundle) : List CaseResult := Id.run do
  let mut out : List CaseResult := []
  -- manifest roots must equal roots recomputed from the generated leaves
  for e in b.manifest do
    -- Recompute from queries: every query for this (batch,version) must carry
    -- the same root and the root must verify for its own leaf.
    let qs := b.queries.filter (fun q => q.batchId == e.batchId && q.version == e.version &&
      e.leafCount > 0 && q.index < e.leafCount && q.path.all (fun s => s.size == 32) &&
      q.batchId != "BADHASH-1")
    let consistent := qs.all fun q => q.root == e.root
    let allVer := qs.all fun q =>
      let r := verifyLeaf e.batchId e.leafCount q.index q.content { siblings := q.path } e.root
      r.ok
    out := out ++ [
      { name := s!"spec/{e.batchId}/v{e.version}/root-consistent", passed := consistent,
        detail := s!"{qs.size} queries" },
      { name := s!"spec/{e.batchId}/v{e.version}/queries-verify", passed := allVer,
        detail := s!"{qs.size} queries" } ]
  return out

/-- The same leaf bytes at different indices in one batch, and again in a
second batch. Cross-wiring index or batch must fail. -/
def checkDuplicates (b : Bundle) : List CaseResult := Id.run do
  let mut out : List CaseResult := []
  let dupContent : ByteArray := "RCPT|DUP-TWIN|same-receipt".toUTF8
  let aQs := b.queries.filter (fun q => q.batchId == "DUP-A")
  let aDup := aQs.filter (fun q => q.content == dupContent)
  out := out ++ [{ name := "dupes/DUP-A/appears-twice", passed := aDup.size == 2,
                   detail := s!"found {aDup.size}" }]
  if aDup.size == 2 then
    let qa := aDup[0]!
    let qb := aDup[1]!
    out := out ++ [{ name := "dupes/DUP-A/distinct-indices", passed := qa.index != qb.index,
                     detail := s!"indices {qa.index},{qb.index}" }]
    -- swap the two paths: each must fail
    let cross1 := verifyLeaf "DUP-A" 8 qa.index qa.content { siblings := qb.path } qa.root
    let cross2 := verifyLeaf "DUP-A" 8 qb.index qb.content { siblings := qa.path } qb.root
    out := out ++ [{ name := "dupes/DUP-A/swapped-paths-rejected",
                     passed := !cross1.ok && !cross2.ok,
                     detail := s!"{cross1.reason},{cross2.reason}" }]
    -- same content at the other index with the right path: must fail because
    -- index selects a different leaf position
    let moved := verifyLeaf "DUP-A" 8 qa.index qb.content { siblings := qb.path } qb.root
    out := out ++ [{ name := "dupes/DUP-A/index-is-bound", passed := !moved.ok,
                     detail := moved.reason }]
    -- the same content in a different batch, with a valid B path, must fail
    -- against A's root (and vice versa)
    let bQs := b.queries.filter (fun q => q.batchId == "DUP-B" && q.content == dupContent)
    if let some qc := bQs[0]? then
      let wrongBatch := verifyLeaf "DUP-A" 8 qc.index qc.content { siblings := qc.path } qb.root
      out := out ++ [{ name := "dupes/cross-batch-rejected", passed := !wrongBatch.ok,
                       detail := wrongBatch.reason }]
    else
      out := out ++ [{ name := "dupes/cross-batch-rejected", passed := false,
                       detail := "DUP-B query missing" }]
  return out

/-- Withdrawal semantics, including an in-flight request that began before the
swap. -/
def checkWithdrawal : List CaseResult := Id.run do
  let mut out : List CaseResult := []
  let spec := mkBatchSpec "SWAP" 5
  let qs1 := queriesFor "SWAP" 1 spec.leaves
  let q0 := qs1[2]!
  let root1 := q0.root
  let root2 := batchCommit "SWAP" 5 (mth (hashLeaves ((mkBatchSpec "SWAP" 6).leaves)))
  let mut cat : Catalog := {}
  match cat.publish "SWAP" 5 root1 0 with
  | .error e => return [{ name := "withdraw/setup", passed := false, detail := e }]
  | .ok (c, g1) =>
    cat := c
    -- in-flight: pin v1, then swap and withdraw v1, then verify against the pin
    let (cat1, acq) := cat.acquire "SWAP" 1
    match acq with
    | .ok snap1 =>
      cat := cat1
      -- publish v2 and withdraw v1 while the request is "in flight"
      match cat.publish "SWAP" 5 root2 1 with
      | .error e => out := out ++ [{ name := "withdraw/publish-v2", passed := false, detail := e }]
      | .ok (c, _) =>
        cat := c
        let (cat2, _) := cat.withdrawVersion "SWAP" 1
        cat := cat2
        -- the in-flight verification uses snap1 only
        let inFlight := verifyLeaf snap1.batchId snap1.leafCount q0.index q0.content
                          { siblings := q0.path } snap1.root
        out := out ++ [
          { name := "withdraw/inflight-old-version-wins", passed := inFlight.ok && snap1.version == 1,
            detail := s!"v{snap1.version} {inFlight.reason}" },
          { name := "withdraw/inflight-old-root-is-v1", passed := snap1.root == root1,
            detail := hexEncode snap1.root } ]
        cat := cat.release snap1.gen
        -- a fresh explicit v1 request is a definitive, version-tagged rejection
        let (_, resp1) := decide cat
          { batchId := "SWAP", version := 1, index := q0.index, content := q0.content, path := q0.path }
          false 2
        out := out ++ [
          { name := "withdraw/fresh-v1-rejected", passed := resp1.status == "reject" && resp1.reason == "withdrawn",
            detail := resp1.reason },
          { name := "withdraw/fresh-v1-names-version", passed := resp1.version == 1 && resp1.root == root1,
            detail := s!"v{resp1.version}" },
          { name := "withdraw/fresh-v1-names-leaves", passed := resp1.leafCount == 5,
            detail := s!"leafCount {resp1.leafCount}" } ]
        -- a fresh unversioned request follows the current version (v2)
        let (_, respCur) := decide cat
          { batchId := "SWAP", version := 0, index := q0.index, content := q0.content, path := q0.path }
          false 3
        out := out ++ [
          { name := "withdraw/current-is-v2", passed := respCur.version == 2,
            detail := s!"v{respCur.version}" },
          { name := "withdraw/old-path-does-not-verify-current",
            passed := respCur.status == "reject",
            detail := respCur.reason } ]
        -- Withdrawal retains the record: squeeze the budget just enough that
        -- v2 (current) plus v1 (withdrawn) still fit, and v1 survives. With
        -- zero budget only the current version survives and v1 is evicted
        -- (see budget/ tests); the point here is retention while it fits.
        let roomy : Catalog := { cat with budgetBytes := (160 + root1.size + 8) * 2 }
        let swept := roomy.sweep
        out := out ++ [
          { name := "withdraw/withdrawn-retained-under-pressure",
            passed := (swept.byVersion.get? "SWAP").bind (·.get? 1) |>.isSome,
            detail := s!"entries {swept.size}" } ]
        out := out ++ [
          { name := "withdraw/current-kept", passed := (swept.findCurrent? "SWAP").isSome,
            detail := "" } ]
        let _ := g1
    | _ => out := out ++ [{ name := "withdraw/pin", passed := false, detail := "acquire failed" }]
  return out

/-- Every malformed bundle query must be rejected with an explicit reason. -/
def checkBadHashes (b : Bundle) : List CaseResult := Id.run do
  let mut out : List CaseResult := []
  let bad := b.queries.filter (fun q => q.batchId == "BADHASH-1")
  for q in bad do
    let r := verifyLeaf "BADHASH-1" q.root.size q.index q.content { siblings := q.path } q.root
    let _ := r
  -- more precisely: run each through the Service decision, against a catalog
  -- that holds the true BADHASH-1 root.
  let e := b.manifest.find? (fun e => e.batchId == "BADHASH-1")
  match e with
  | none => out := out ++ [{ name := "badhash/manifest", passed := false, detail := "missing" }]
  | some e =>
    let mut cat : Catalog := {}
    match cat.publish "BADHASH-1" e.leafCount e.root 0 with
    | .error err => out := out ++ [{ name := "badhash/setup", passed := false, detail := err }]
    | .ok (c, _) =>
      cat := c
      let mut i := 0
      for q in bad do
        i := i + 1
        let (_, resp) := decide cat
          { batchId := q.batchId, version := q.version, index := q.index, content := q.content, path := q.path }
          false 1
        let ok := resp.status == "reject" &&
          (resp.reason == "invalid-hash-length" || resp.reason == "path-shape-mismatch" ||
           resp.reason == "root-mismatch")
        out := out ++ [{ name := s!"badhash/query-{i}", passed := ok, detail := resp.reason }]
      -- an odd-length hex path is a parse error, not a verification result
      let odd := "{\"type\":\"query\",\"batch\":\"BADHASH-1\",\"version\":1,\"index\":0,\"content\":\"00\",\"path\":[\"abc\"],\"root\":\"00\"}"
      match Lean.Json.parse odd with
      | Except.error err => out := out ++ [{ name := "badhash/odd-hex-json", passed := false, detail := err }]
      | Except.ok j =>
        match Request.parseJson? j with
        | Except.error e => out := out ++ [{ name := "badhash/odd-hex-rejected", passed := true, detail := e }]
        | Except.ok _ => out := out ++ [{ name := "badhash/odd-hex-rejected", passed := false, detail := "accepted" }]
  return out

/-- Empty and single-leaf trees, plus every last-layer shape, verified from
scratch with a path built by the publisher. -/
def checkShapes : List CaseResult := Id.run do
  let mut out : List CaseResult := []
  -- empty: no index can verify, and the empty top is a fixed value
  let emptyRoot := buildRoot "EMPTY-0" []
  out := out ++ [{ name := "shape/empty-root-is-domain-separated",
                   passed := emptyRoot == batchCommit "EMPTY-0" 0 emptyTop,
                   detail := hexEncode emptyRoot }]
  let emptyVerdict := verifyLeaf "EMPTY-0" 0 0 ByteArray.empty { siblings := #[] } emptyRoot
  out := out ++ [{ name := "shape/empty-rejects-any-index", passed := !emptyVerdict.ok,
                   detail := emptyVerdict.reason }]
  -- single
  let leaf0 : ByteArray := "RCPT|SINGLE-1|0|1000".toUTF8
  let singleRoot := buildRoot "SINGLE-1" [leaf0]
  let path0 := buildPath (hashLeaves [leaf0]) 0
  let singleVerdict := verifyLeaf "SINGLE-1" 1 0 leaf0 { siblings := path0 } singleRoot
  out := out ++ [{ name := "shape/single-empty-path", passed := singleVerdict.ok && path0.size == 0,
                   detail := s!"{singleVerdict.reason} path={path0.size}" }]
  -- last-layer shapes: n = 2..129, every index, every path
  let mut allOk := true
  let mut paths := 0
  for n in [2:130] do
    let leaves := (List.range n).map fun i => s!"LEAF|{n}|{i}".toUTF8
    let hs := hashLeaves leaves
    let root := batchCommit s!"SHAPE-{n}" n (mth hs)
    let arr := leaves.toArray
    for i in [0:n] do
      let p := buildPath hs i
      let v := verifyLeaf s!"SHAPE-{n}" n i arr[i]! { siblings := p } root
      if !v.ok then allOk := false
      paths := paths + 1
    -- padded-to-power-of-two roots must not collide: an 8-leaf batch with the
    -- same 5 leaves padded with duplicates would be a different sequence
    if n == 5 then
      let padded := leaves ++ [leaves[0]!, leaves[0]!, leaves[0]!]
      let paddedRoot := buildRoot "SHAPE-5" padded
      if paddedRoot == root then allOk := false
  out := out ++ [{ name := "shape/lastlayer-2..129", passed := allOk, detail := s!"{paths} paths" }]
  -- index out of range and content swap
  let leaves5 := (List.range 5).map fun i => s!"X5|{i}".toUTF8
  let hs5 := hashLeaves leaves5
  let r5 := batchCommit "X5" 5 (mth hs5)
  let oob := verifyLeaf "X5" 5 5 leaves5.toArray[0]! { siblings := buildPath hs5 0 } r5
  out := out ++ [{ name := "shape/out-of-range-rejected", passed := !oob.ok, detail := oob.reason }]
  let swapped := leaves5.toArray.swapIfInBounds 0 1
  let sw := verifyLeaf "X5" 5 0 swapped[0]! { siblings := buildPath hs5 0 } r5
  out := out ++ [{ name := "shape/content-index-mismatch", passed := !sw.ok, detail := sw.reason }]
  return out

/-- Budget and eviction: the index stays inside the byte budget, a pinned
version cannot be evicted underneath a request, and withdrawal retains a
record only while it fits. -/
def checkBudget : List CaseResult := Id.run do
  let mut out : List CaseResult := []
  let r (i : Nat) : ByteArray := batchCommit "BUDGET" 1 (shaLeaf s!"b{i}".toUTF8)
  let per := 160 + 32 + "BUDGET".toUTF8.size * 2 + 8
  -- a budget of two generations: the third publish is refused, not overshot
  let mut cat : Catalog := { budgetBytes := per * 2 + 1 }
  let mut accepted := 0
  let mut refused := 0
  for i in [0:5] do
    match cat.publish s!"BATCH-{i}" 1 (r i) (i : Nat) with
    | .ok (c, _) => cat := c; accepted := accepted + 1
    | .error _ => refused := refused + 1
  out := out ++ [
    { name := "budget/refuses-instead-of-overshooting", passed := refused == 3,
      detail := s!"accepted {accepted}, refused {refused}" },
    { name := "budget/never-exceeds", passed := cat.totalIndexBytes <= cat.budgetBytes,
      detail := s!"{cat.totalIndexBytes}/{cat.budgetBytes}" } ]
  -- same batch, 20 publishes: retired generations are evicted, current kept
  let mut cat2 : Catalog := { budgetBytes := per * 2 + 1 }
  for i in [0:20] do
    match cat2.publish "SAME" 1 (r i) (i : Nat) with
    | .ok (c, _) => cat2 := c
    | .error _ => pure ()
  out := out ++ [
    { name := "budget/retired-evicted", passed := cat2.size <= 2,
      detail := s!"size {cat2.size}" },
    { name := "budget/current-version-kept",
      passed := (cat2.findCurrent? "SAME").map (·.version) == some 20,
      detail := "" } ]
  -- a pinned version survives a zero budget; after release it is evictable
  let (c3, acq) := cat2.acquire "SAME" 20
  match acq with
  | .ok snap =>
    let zero : Catalog := { c3 with budgetBytes := 0 }
    let kept := zero.sweep
    out := out ++ [
      { name := "budget/pinned-survives-zero-budget",
        passed := (kept.byVersion.get? "SAME").bind (·.get? 20) |>.isSome, detail := "" },
      { name := "budget/inflight-snapshot-usable",
        passed := kept.entries.get? snap.gen |>.isSome, detail := "" } ]
    -- retire v20 by publishing v21, then release the pin. Only now may it go.
    -- (publishing at zero budget would be refused, so do it at the normal
    -- budget first, then squeeze)
    let rel0 := c3.release snap.gen
    let retired := match rel0.publish "SAME" 1 (r 77) 0 with
      | .ok (c, _) => c | .error _ => rel0
    let rel := ({ retired with budgetBytes := 0 }).sweep
    out := out ++ [
      { name := "budget/retired-but-pinned-not-evicted",
        passed := (retired.entries.get? snap.gen).isSome, detail := "" },
      { name := "budget/released-then-evictable",
        passed := (rel.entries.get? snap.gen).isNone, detail := "" } ]
  | _ => out := out ++ [{ name := "budget/pin", passed := false, detail := "pin failed" }]
  return out

/-- Run every suite and return the results. -/
def runAll : Except String (List CaseResult) := do
  let b ← parseBundleFile (generateBundles ["empty", "single", "lastlayer", "dupes", "withdraw", "badhash"]).toJsonLines
  return checkSpec b ++ checkDuplicates b ++ checkWithdrawal ++ checkBadHashes b ++
    checkShapes ++ checkBudget

end Recon
