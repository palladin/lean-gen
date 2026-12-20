import LeanGen.Examples.SDR.GnuRadioFm.Spec
import LeanGen.Examples.SDR.GnuRadioFm.Kernel
import LeanGen.Examples.ArrayCorrectness

set_option autoImplicit false

namespace LeanGen.Examples.SDR.GnuRadioFm

open Semantics Output

variable {cap : Nat}

theorem demodQuadFm_correct (gain : Float32) (samples : List (Float32 × Float32))
    (fits : (Spec.demodQuadFm Float32.atan2 gain samples).length ≤ cap) :
    Writes (Kernel.demodQuadFm backend gain (array (t := .f32) (samples.map Prod.fst).toArray)
      (array (t := .f32) (samples.map Prod.snd).toArray) (buffer .f32 cap))
      (Spec.demodQuadFm Float32.atan2 gain samples) := by
  apply writeArray_correct _ fits
  · intro s
    simp only [Spec.demodQuadFm, List.length_zipWith, List.length_drop, indexMin_apply, index_apply,
      bind_ok, pure_eq_ok, Cde.Dim.eval, List.size_toArray, List.length_map, Nat.min_self,
      ite_eq_left (Nat.min_le_right ..)]
    rw [Nat.min_eq_right (Nat.sub_le ..)]
    cases samples <;> simp
  · intro i hi s
    unfold Spec.demodQuadFm at hi ⊢
    rw [List.getElem_zipWith, List.getElem_drop]
    simp only [List.length_zipWith, List.length_drop] at hi
    have prev : i < samples.length := by omega
    have curr : i+1 < samples.length := by omega
    simp only [mul_apply, add_apply, sub_apply, lit_apply, Cde.C32.arg, Cde.C32.mulConj,
      Cde.complex, Cde.atan2,
      Cde.MathOp.eval, Cde.MathOp.eval32, getAtIndex_array,
      indexNext_apply, indexMin_apply, Cde.Dim.eval, bind_ok, pure_eq_ok, List.size_toArray,
      List.length_map, Nat.min_self, Nat.min_eq_left (Nat.le_of_lt curr), List.getElem?_toArray,
      List.getElem?_map, List.getElem?_eq_getElem prev, List.getElem?_eq_getElem curr,
      Option.map_some, readElement, Option.elim_some, Nat.add_comm 1 i]

end LeanGen.Examples.SDR.GnuRadioFm
