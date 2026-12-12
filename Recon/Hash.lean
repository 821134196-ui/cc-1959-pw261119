/-
Recon.Hash — SHA-256 bindings and byte helpers.

All hashing is performed by the C core in `C/sha2.c` (FIPS 180-4), with the
domain separation rules of the recon tree:

  leaf  = SHA256(0x00 || data)
  node  = SHA256(0x01 || left || right)
  plain = SHA256(data)

The tree commitment (see Recon.Tree) additionally binds the batch identifier
and the leaf count:

  batchRoot = SHA256(0x05 || u64be(|batchId|) || batchId || u64be(leafCount) || top)
-/
import Std

namespace Recon

@[extern "recon_sha_leaf"] opaque shaLeaf (data : ByteArray) : ByteArray
@[extern "recon_sha_node"] opaque shaNode (l : ByteArray) (r : ByteArray) : ByteArray
@[extern "recon_sha_plain"] opaque shaPlain (data : ByteArray) : ByteArray

/-- 64-bit big-endian encoding. -/
def u64be (n : Nat) : ByteArray :=
  ByteArray.mk #[ (n >>> 56).toUInt8, (n >>> 48).toUInt8, (n >>> 40).toUInt8,
                  (n >>> 32).toUInt8, (n >>> 24).toUInt8, (n >>> 16).toUInt8,
                  (n >>> 8).toUInt8, n.toUInt8 ]

/-- Concatenate a list of byte arrays. -/
def concatBytes (parts : List ByteArray) : ByteArray :=
  Id.run do
    let mut total := 0
    for p in parts do total := total + p.size
    let mut out := ByteArray.mk (Array.replicate total 0)
    let mut off := 0
    for p in parts do
      out := p.copySlice 0 out off p.size
      off := off + p.size
    return out

def emptyTop : ByteArray := shaPlain (ByteArray.mk #[0x04])

/-- Domain-separated commitment over batch id, leaf count and padded/unpadded
top hash. This is the published root of a batch version. -/
def batchCommit (batchId : String) (leafCount : Nat) (top : ByteArray) : ByteArray :=
  let idb := batchId.toUTF8
  shaPlain (concatBytes
    [ ByteArray.mk #[0x05], u64be idb.size, idb, u64be leafCount, top ])

/-! ## Hex -/

private def hexVal (c : UInt8) : Option UInt8 :=
  if c >= 0x30 && c <= 0x39 then some (c - 0x30)
  else if c >= 0x61 && c <= 0x66 then some (c - 0x57)
  else if c >= 0x41 && c <= 0x46 then some (c - 0x37)
  else none

def hexEncode (b : ByteArray) : String :=
  Id.run do
    let mut out := String.ofList []
    let digits := "0123456789abcdef".toUTF8
    let mut buf : Array UInt8 := Array.mkEmpty (b.size * 2)
    for i in [0:b.size] do
      let v := b[i]!
      buf := buf.push (digits[(v >>> 4).toNat]!)
      buf := buf.push (digits[(v &&& 0xf).toNat]!)
    return String.fromUTF8! (ByteArray.mk buf)

/-- Strict hex decoder. Requires an even number of digits; any non-hex digit
yields `none`. Used to reject malformed bundle input early. -/
def hexDecode? (s : String) : Option ByteArray :=
  let b := s.toUTF8
  if b.size % 2 != 0 then none
  else Id.run do
    let mut out : Array UInt8 := Array.mkEmpty (b.size / 2)
    let mut ok := true
    for i in [0:b.size / 2] do
      match hexVal b[2*i]!, hexVal b[2*i+1]! with
      | some h, some l => out := out.push ((h <<< 4) ||| l)
      | _, _ => ok := false
    if ok then return some (ByteArray.mk out) else return none

end Recon
