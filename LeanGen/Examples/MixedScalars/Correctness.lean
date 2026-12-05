import LeanGen.Examples.MixedScalars.Kernel
import LeanGen.Examples.MixedScalars.Spec
import LeanGen.Semantics

set_option autoImplicit false

namespace LeanGen.Examples.MixedScalars

open Semantics (backend)

theorem sumLevels_correct (samples : List Int16) (gains : List Float32) :
    Semantics.execute (Kernel.sumLevels backend samples.toArray gains.toArray) =
      some (Spec.sumLevels samples gains) := by
  let values := samples.zipWith (fun s g => (Spec.level s g).toUInt64) gains
  let step := fun (i : Nat) (s : UInt64 × Unit) => do
    let x ← samples[i]?
    let g ← gains[i]?
    return ((), (s.1 + (Spec.level x g).toUInt64, s.2))
  let update := fun (s : UInt64 × Unit) (v : UInt64) => (s.1 + v, s.2)
  have loop := Semantics.loop_eq_foldl values step update (by
    intro i v s hv
    simp only [values, List.getElem?_zipWith] at hv
    cases hx : samples[i]? <;> cases hg : gains[i]? <;>
      simp_all [step, update]) values 0 (0, ()) (by simp)
  have fold := List.foldl_hom (fun a : UInt64 => (a, ())) (g₁ := (· + ·))
    (g₂ := update) (l := values) (init := 0) (by intros; rfl)
  unfold Semantics.execute
  change (backend.withAccumulator (t := .u64) (fun _ => some (0 : UInt64)) _ ()).map Prod.fst = _
  rw [Semantics.withAccumulator_eq_some (t := .u64) 0 _ () () (Spec.sumLevels samples gains) ?_]
  · rfl
  change Semantics.loop _ 0 ((min samples.toArray.size gains.toArray.size) - 0) (0, ()) = _
  rw [List.size_toArray, List.size_toArray, Nat.sub_zero]
  have result : Semantics.loop step 0 (min samples.length gains.length) (0, ()) =
      some ((), Spec.sumLevels samples gains, ()) := by
    simpa only [values, List.length_zipWith, fold, Spec.sumLevels] using loop
  rw [← result]
  congr 1
  funext i s
  change (do
    let x ← samples.toArray[i]?.map Int16.toFloat32
    let product : Option Float32 := do return x * (← gains.toArray[i]?)
    let v ← product.map Float32.toUInt8
    return ((), (s.1 + v.toUInt64, s.2))) = step i s
  simp only [List.getElem?_toArray]
  cases hx : samples[i]? <;> cases hg : gains[i]? <;> simp [step, hx, hg, Spec.level]

end LeanGen.Examples.MixedScalars
