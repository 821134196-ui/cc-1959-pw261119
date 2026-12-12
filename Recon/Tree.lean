/-
Recon.Tree — the ordered-Merkle build specification and path verifier.

## Build specification (normative)

A batch version is a `Batch` with `batchId`, `leafCount` and an ordered list of
`leafCount` leaves (the settlement entries). For `leafCount = 0` the *top hash*
is `SHA256(0x04)`; this is the only special case. For `leafCount > 0` the tree
is the RFC 6962 "largest power of two below n" split:

  MTH(D[0:n]) = node(MTH(D[0:k]), MTH(D[k:n]))      where k = largest power of
                                                     two strictly below n
  MTH(D[0:1]) = leafHash(D[0])

That split is what makes the tree ordered and unambiguous: there is no "pad to a
power of two with empty leaves" rule, and `MTH(D)` is injective on sequences up
to the leaf hashing. A verifier that knows only `(batchId, leafCount, index,
content, path)` can recompute the root exactly.

Note: RFC 6962's own MTH for `n = 1` is `SHA256(0x00 || D[0])` and for `n = 0`
is `SHA256()`. We keep those two behaviours except that our empty-tree top hash
is domain-separated (`SHA256(0x04)`) so that an empty batch can never collide
with a batch whose single leaf hashes to the empty digest.

The *published root* of a version is not the bare top hash but

  root = SHA256(0x05 || u64be(len(batchId)) || batchId || u64be(leafCount) || top)

which binds the batch identity and the leaf count into the root. Hence a path
that verifies for batch A at index i with count n cannot verify against batch B,
nor against a version of A with a different leaf count: change either and the
recomputed root differs.
-/
import Recon.Hash

namespace Recon

def isPow2 (n : Nat) : Bool := n > 0 && (n &&& (n - 1)) == 0

/-- Largest power of two strictly below `n`, for `n ≥ 2`. -/
def splitPoint (n : Nat) : Nat := Id.run do
  let mut k := 1
  while k * 2 < n do
    k := k * 2
  return k

/-- The build specification. `leaves` is the full ordered leaf-content list;
`leafCount` must match. Returns `(topHash, committedRoot)`. -/
partial def mth (leafHashes : Array ByteArray) : ByteArray :=
  if leafHashes.size == 0 then
    emptyTop
  else if leafHashes.size == 1 then
    leafHashes[0]!
  else
    let k := splitPoint leafHashes.size
    let left := mth (leafHashes.extract 0 k)
    let right := mth (leafHashes.extract k leafHashes.size)
    shaNode left right

/-- Hash a list of raw leaves with the domain-separated leaf function. -/
def hashLeaves (leaves : List ByteArray) : Array ByteArray :=
  leaves.toArray.map shaLeaf

/-- The normative build. Computes the committed root over `batchId` and the
ordered `leaves`. -/
def buildRoot (batchId : String) (leaves : List ByteArray) : ByteArray :=
  let hs := hashLeaves leaves
  batchCommit batchId hs.size (mth hs)

/-- A proof path: sibling hashes from the leaf up to the (uncommitted) top. -/
structure Path where
  siblings : Array ByteArray
  deriving Inhabited

/-- `true` when `n` is a valid index into a tree of `count` leaves. -/
def indexInRange (count idx : Nat) : Bool := idx < count

/--
Recompute the top hash for `index` in a tree of `leafCount` leaves from the
path. This is the *only* place a path is interpreted; it mirrors `mth`
branch-for-branch, including the last-layer behaviour where the right subtree
is shorter than the left and where a subtree with a single leaf needs no
sibling. Returns `none` on malformed paths: a path whose length does not match
the expected shape for `(leafCount, index)` is rejected, never silently
truncated or zero-padded.
-/
partial def computeTop? (leafHash : ByteArray) (leafCount idx : Nat)
    (sibs : Array ByteArray) (pos : Nat) : Option (ByteArray × Nat) :=
  if leafCount == 1 then
    some (leafHash, pos)
  else
    let k := splitPoint leafCount
    if idx < k then
      match computeTop? leafHash k idx sibs pos with
      | none => none
      | some (h, p') =>
        if p' < sibs.size then
          let sib := sibs[p']!
          if sib.size == 32 then some (shaNode h sib, p' + 1) else none
        else none
    else
      match computeTop? leafHash (leafCount - k) (idx - k) sibs pos with
      | none => none
      | some (h, p') =>
        if p' < sibs.size then
          let sib := sibs[p']!
          if sib.size == 32 then some (shaNode sib h, p' + 1) else none
        else none

/-- Verification decision for one query. `ok` means the recomputed committed
root equals the published root of that batch version. The version number is
always part of the answer (see Recon.Service). -/
structure VerifyResult where
  ok : Bool
  reason : String
  root : ByteArray

def verifyLeaf (batchId : String) (leafCount idx : Nat) (content : ByteArray)
    (path : Path) (expectedRoot : ByteArray) : VerifyResult :=
  if content.size > 65536 then
    { ok := false, reason := "content-too-large", root := ByteArray.empty }
  else if !indexInRange leafCount idx then
    { ok := false, reason := "index-out-of-range", root := ByteArray.empty }
  else if path.siblings.any (·.size != 32) then
    { ok := false, reason := "invalid-hash-length", root := ByteArray.empty }
  else
    let leaf := shaLeaf content
    match computeTop? leaf leafCount idx path.siblings 0 with
    | none => { ok := false, reason := "path-shape-mismatch", root := ByteArray.empty }
    | some (top, used) =>
      if used != path.siblings.size then
        { ok := false, reason := "path-shape-mismatch", root := ByteArray.empty }
      else
        let root := batchCommit batchId leafCount top
        if root == expectedRoot then
          { ok := true, reason := "ok", root := root }
        else
          { ok := false, reason := "root-mismatch", root := root }

/-- Build a path for `idx`, for publishing bundles. Not used by the verifier. -/
partial def buildPath (leafHashes : Array ByteArray) (idx : Nat) : Array ByteArray :=
  if leafHashes.size <= 1 then #[]
  else
    let k := splitPoint leafHashes.size
    if idx < k then
      buildPath (leafHashes.extract 0 k) idx |>.push (mth (leafHashes.extract k leafHashes.size))
    else
      buildPath (leafHashes.extract k leafHashes.size) (idx - k) |>.push (mth (leafHashes.extract 0 k))

end Recon
