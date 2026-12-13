import LeanGenTests.Fixtures.MixedScalars.Kernel
import LeanGenTests.Fixtures.MixedScalars.Spec
import LeanGen.Semantics

/-!
# Mixed scalar types

`Spec.sumLevels` pairs signed 16-bit samples with Float32 gains using `zipWith`.
`Kernel.sumLevels` loops to the smaller array length. Each iteration converts
the sample to Float32, multiplies by its gain, converts the result to UInt8,
and adds that byte to a UInt64 accumulator.

Conversion to UInt8 truncates toward zero and clamps to the byte range.
NaN maps to zero. Both backends pass raw bits to Lean's numeric helpers.
The native tests in LeanGenTests/Scalars.lean exercise that calling convention,
including unequal lengths, infinities and NaN.
-/

set_option autoImplicit false

namespace LeanGenTests.Fixtures.MixedScalars
open LeanGen

open Semantics (backend)

-- The first three pairs yield 0, 3 and 255. The fourth sample has no gain.
#guard Spec.sumLevels [-10, 7, 300, 11] [1.0, 0.5, 1.0] == 258

theorem sumLevels_correct (samples : List Int16) (gains : List Float32) :
    Semantics.execute (Kernel.sumLevels backend (Semantics.array (t := .i16) samples.toArray)
      (Semantics.array (t := .f32) gains.toArray)) =
      .ok (Spec.sumLevels samples gains) := by
  let values := samples.zipWith (fun s g => (Spec.level s g).toUInt64) gains
  let update := fun (s : UInt64 × Unit) (v : UInt64) => (s.1 + v, s.2)
  have length_eq : values.length = min samples.length gains.length := List.length_zipWith
  have fold : values.foldl update (0, ()) = (Spec.sumLevels samples gains, ()) :=
    List.foldl_hom (fun a : UInt64 => (a, ())) (g₁ := (· + ·)) (g₂ := update)
      (l := values) (init := 0) (by intros; rfl)
  unfold Semantics.execute
  change (backend.withAccumulator (σ := .empty) (t := .u64) (fun _ => .ok (0 : UInt64)) _ ()).map Prod.fst = _
  rw [Semantics.withAccumulator_eq_ok (Γ := .empty) (t := .u64) 0 _ () () (Spec.sumLevels samples gains) ?_]
  · rfl
  simp only [Semantics.indexMin_apply, Semantics.bind_ok, Semantics.pure_eq_ok]
  change Semantics.loop _ 0 ((min samples.length gains.length) - 0) (0, ()) = _
  rw [Nat.sub_zero, ← length_eq, ← fold]
  refine Semantics.loop_eq_foldl values _ update ?_ values 0 (0, ()) (by simp)
  intro i v s hv
  simp only [values, List.getElem?_zipWith] at hv
  cases hx : samples[i]? <;> cases hg : gains[i]? <;>
    simp_all [Cde.addAssign, update, Spec.level]
  exact hv

end LeanGenTests.Fixtures.MixedScalars
