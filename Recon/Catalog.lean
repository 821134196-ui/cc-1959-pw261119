/-
Recon.Catalog — versioned root index with retention and no cross-version reads.

Design
------
Every published settlement version is a *generation*: an immutable
`(batchId, version, leafCount, root)` tuple plus mutable bookkeeping
(`status`, `refs`). Publishing a new root for a batch retires the previous
generation instead of deleting it. Withdrawing a root marks the generation
`withdrawn`; the record (and its root) is retained for as long as it may still
be named by a request.

A request *pins* exactly one generation at admission and verifies against that
snapshot only. It can never observe a mix of versions: the root, leafCount and
version number all come from the same immutable snapshot. A request that began
before a swap and is still in flight finishes with the old version number; a
request that arrives after a withdrawal of the version it names gets an
explicit, version-tagged rejection. Nothing is ever silently re-resolved
half-way through.

Retention/eviction
------------------
Generations are reference counted (`refs`). A generation may be evicted only
when it is not current, has zero refs, and eviction is needed to stay inside
the index budget. Eviction is oldest-retired-first, and retired versions go
before withdrawn ones. If a pinned generation
could be evicted underneath a request, that would be a use-after-free; refs
prevent it. If the budget cannot be met even after evicting everything
eligible, publishing fails with `index-budget-exceeded` rather than
overshooting the budget.

Backlog
-------
The service admits at most `maxBacklog` concurrent queries. When full it
answers `overloaded` (an explicit rejection that still carries the named or
current version number). This bounds the verification scratch space in
addition to the root index; both are counted against one 256 MiB budget.
-/
import Std
import Recon.Tree

namespace Recon

inductive VersionStatus where
  | current
  | retired
  | withdrawn
  deriving BEq, Repr, Inhabited

structure Generation where
  gen : Nat
  batchId : String
  version : Nat
  leafCount : Nat
  root : ByteArray
  status : VersionStatus := .current
  refs : Nat := 0
  publishedAt : Nat := 0
  deriving Inhabited

/-- Immutable snapshot handed to a verification. `root`/`leafCount`/`version`
are from one generation; there is no way to read another version through it. -/
structure Snapshot where
  gen : Nat
  batchId : String
  version : Nat
  leafCount : Nat
  root : ByteArray
  status : VersionStatus
  deriving Inhabited

structure Catalog where
  nextGen : Nat := 1
  entries : Std.HashMap Nat Generation := ∅
  /-- (batchId, version) → generation number. Retired/withdrawn versions stay
  indexed, so a request can always name an old version. -/
  byVersion : Std.HashMap String (Std.HashMap Nat Nat) := ∅
  currentByBatch : Std.HashMap String Nat := ∅
  indexBytes : Nat := 0
  budgetBytes : Nat := 256 * 1024 * 1024
  deriving Inhabited

/-- Book-keeping cost of one generation: the root, the id string, the map
entries and a fixed overhead allowance. This is what the budget accounts. -/
def genCost (g : Generation) : Nat :=
  160 + g.root.size + g.batchId.toUTF8.size * 2

def Catalog.totalIndexBytes (c : Catalog) : Nat :=
  c.entries.fold (fun acc _ g => acc + genCost g) 0

/-- Evict the oldest non-current, unreferenced generation. Retired versions
are evicted before withdrawn ones: a withdrawn root is still worth naming for
in-flight and post-withdrawal audits, so it is kept as long as the budget
allows, but it is not immortal. Without this, a service that withdraws roots
during a migration would leak index bytes until publishes start failing. -/
def Catalog.evictOldest (c : Catalog) : Catalog := Id.run do
  let mut victim : Option Generation := none
  for (_, g) in c.entries.toList do
    if (g.status == .retired || g.status == .withdrawn) && g.refs == 0 then
      match victim with
      | none => victim := some g
      | some v =>
        -- prefer retired over withdrawn; within a class, oldest first
        if (g.status == .retired) != (v.status == .retired) then
          if g.status == .retired then victim := some g
        else if g.gen < v.gen then victim := some g
  match victim with
  | none => c
  | some v =>
    let byVersion :=
      match c.byVersion.get? v.batchId with
      | none => c.byVersion
      | some m => c.byVersion.insert v.batchId (m.erase v.version)
    return { c with
      entries := c.entries.erase v.gen
      byVersion
      indexBytes := c.indexBytes - genCost v }

/-- Evict until the budget holds, or give up. -/
partial def Catalog.enforceBudget (c : Catalog) : Catalog :=
  if c.indexBytes <= c.budgetBytes then c
  else
    let c' := c.evictOldest
    if c'.indexBytes == c.indexBytes then c'  -- nothing evictable left
    else c'.enforceBudget

/-- Publish a new root for `batchId`. The previous current generation becomes
`retired` (retained for in-flight and explicitly pinned readers). Returns
`.error` when the index budget cannot accommodate the generation. -/
def Catalog.publish (c : Catalog) (batchId : String) (leafCount : Nat) (root : ByteArray)
    (now : Nat) : Except String (Catalog × Generation) := Id.run do
  let batchVersions := (c.byVersion.get? batchId).getD ∅
  let version := (batchVersions.fold (fun m v _ => max m v) 0) + 1
  let g : Generation :=
    { gen := c.nextGen, batchId, version, leafCount, root, status := .current,
      refs := 0, publishedAt := now }
  let mut entries := c.entries
  -- retire the previous current generation, if any
  if let some oldGen := c.currentByBatch.get? batchId then
    if let some old := entries.get? oldGen then
      entries := entries.insert oldGen { old with status := .retired }
  entries := entries.insert g.gen g
  let byVersion := c.byVersion.insert batchId (batchVersions.insert version g.gen)
  let currentByBatch := c.currentByBatch.insert batchId g.gen
  let c1 : Catalog :=
    { entries := entries, byVersion := byVersion,
      currentByBatch := currentByBatch,
      nextGen := c.nextGen + 1,
      indexBytes := c.indexBytes + genCost g,
      budgetBytes := c.budgetBytes }
  let c2 := c1.enforceBudget
  if c2.indexBytes > c2.budgetBytes then
    return .error "index-budget-exceeded"
  else if (c2.entries.get? g.gen).isNone then
    return .error "index-budget-exceeded"
  else
    return .ok (c2, g)

/-- Withdraw every retained version of a batch. The records stay retained: they
can still be named explicitly, and in-flight readers keep verifying against the
snapshot they pinned. Returns the withdrawn versions (ascending). -/
def Catalog.withdraw (c : Catalog) (batchId : String) : Catalog × List Nat := Id.run do
  let mut entries := c.entries
  let mut withdrawn : List Nat := []
  for (k, g) in c.entries.toList do
    if g.batchId == batchId && g.status != .withdrawn then
      entries := entries.insert k { g with status := .withdrawn }
      withdrawn := g.version :: withdrawn
  let currentByBatch := c.currentByBatch.erase batchId
  return ({ c with entries := entries, currentByBatch := currentByBatch }, withdrawn.reverse)

/-- Withdraw one specific version. -/
def Catalog.withdrawVersion (c : Catalog) (batchId : String) (version : Nat) : Catalog × Bool :=
  match (c.byVersion.get? batchId).bind (·.get? version) with
  | none => (c, false)
  | some gen =>
    match c.entries.get? gen with
    | none => (c, false)
    | some g =>
      if g.status == .withdrawn then (c, false)
      else
        let entries := c.entries.insert gen { g with status := .withdrawn }
        let currentByBatch :=
          if c.currentByBatch.get? batchId == some gen then c.currentByBatch.erase batchId
          else c.currentByBatch
        ({ c with entries := entries, currentByBatch := currentByBatch }, true)

inductive Acquire where
  | ok (s : Snapshot)
  /-- The named version exists but its root has been withdrawn: a definitive
  rejection that still names the version, its leaf count and its root. -/
  | withdrawn (version : Nat) (leafCount : Nat) (root : ByteArray)
  /-- No such version/generation (never published, or evicted after retirement). -/
  | missing (reason : String)
  deriving Inhabited

/-- Pin a generation. `version = 0` means "current"; any other value names a
specific version. Never returns a partially resolved record. -/
def Catalog.acquire (c : Catalog) (batchId : String) (version : Nat) : Catalog × Acquire :=
  let gen? : Option Nat :=
    if version == 0 then c.currentByBatch.get? batchId
    else (c.byVersion.get? batchId).bind (·.get? version)
  match gen? with
  | none =>
    (c, .missing (if version == 0 then "no-current-version" else "unknown-version"))
  | some gen =>
    match c.entries.get? gen with
    | none => (c, .missing "unknown-version")
    | some g =>
      if g.status == .withdrawn then (c, .withdrawn g.version g.leafCount g.root)
      else
        let c' := { c with entries := c.entries.insert gen { g with refs := g.refs + 1 } }
        (c', .ok { gen := g.gen, batchId, version := g.version, leafCount := g.leafCount,
                   root := g.root, status := g.status })

/-- Drop a pin. The generation becomes evictable again once retired. -/
def Catalog.release (c : Catalog) (gen : Nat) : Catalog :=
  match c.entries.get? gen with
  | none => c
  | some g => { c with entries := c.entries.insert gen { g with refs := g.refs - 1 } }

/-- Force a budget cycle (used at retirement boundaries when no publish occurs). -/
def Catalog.sweep (c : Catalog) : Catalog := c.enforceBudget

def Catalog.size (c : Catalog) : Nat := c.entries.size

def Catalog.findCurrent? (c : Catalog) (batchId : String) : Option Generation :=
  (c.currentByBatch.get? batchId).bind c.entries.get?

def Catalog.retainedVersions (c : Catalog) (batchId : String) : List (Nat × VersionStatus) :=
  ((c.byVersion.get? batchId).getD ∅).toList.filterMap fun (v, gen) =>
    (c.entries.get? gen).map fun g => (v, g.status)

end Recon
