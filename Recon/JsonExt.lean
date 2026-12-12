/-
Recon.JsonExt — small strict accessors over `Lean.Json`.

`Lean.Json.getStr?` etc. take the value and return `Except`; these helpers
combine a field lookup with a value parse and return `Option`, which keeps the
parsing code in Bundle/Service/Server linear.
-/
import Lean.Data.Json

namespace Recon

def jStr? (j : Lean.Json) (field : String) : Option String :=
  match j.getObjVal? field with
  | Except.ok v => (v.getStr?).toOption
  | Except.error _ => none

def jNat? (j : Lean.Json) (field : String) : Option Nat :=
  match j.getObjVal? field with
  | Except.ok v => (v.getNat?).toOption
  | Except.error _ => none

def jArr? (j : Lean.Json) (field : String) : Option (Array Lean.Json) :=
  match j.getObjVal? field with
  | Except.ok v => (v.getArr?).toOption
  | Except.error _ => none

end Recon
