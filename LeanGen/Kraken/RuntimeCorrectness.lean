import LeanGen.Kraken.Runtime
import LeanGen.Semantics
import LeanGen.Cde.ScalarRepresentation

/-! Value contracts for external helpers. These cover the Lean functions called
by the model runner. A proof about a call instruction also needs a linked callee
that implements the corresponding contract and preserves the caller's state. -/

set_option autoImplicit false
namespace LeanGen.Runtime

/-- Raw register words denote Lean values. Decoding the result allows for
different bit patterns representing the same floating-point NaN. -/
def decode (k : Cde.Scalar) (w : UInt64) := k.ofBits w.toNat

private theorem round_trip (k : Cde.Scalar) (x : k.denote) :
    decode k (k.toBits x).toUInt64 = x := by
  have bound : k.toBits x < UInt64.size := by
    refine Nat.lt_of_lt_of_le (k.toBits_lt x) ?_
    cases k with
    | int i => cases i <;> decide
    | f32 | f64 => decide
  unfold decode
  rw [show (k.toBits x).toUInt64.toNat = k.toBits x from UInt64.toNat_ofNat_of_lt' bound,
    Cde.Scalar.ofBits_toBits]

theorem raw_cast (a b : Cde.Scalar) (x : UInt64) :
    cast (scalarTag a).toUInt64 (scalarTag b).toUInt64 x =
      (b.toBits (a.convert b (decode a x))).toUInt64 := by
  cases a <;> cases b <;> repeat' first | rfl | (rename_i k; cases k)

/-- All source and destination types, including conversions to and from floats. -/
theorem cast_correct (a b : Cde.Scalar) (x : UInt64) :
    decode b (cast (scalarTag a).toUInt64 (scalarTag b).toUInt64 x) =
      a.convert b (decode a x) := by
  rw [raw_cast, round_trip]

def FloatOp.matches (op : FloatOp) (k : Cde.Scalar) (x y out : UInt64) : Prop :=
  let a := decode k x
  let b := decode k y
  let num := Semantics.scalarNum k
  match op with
  | .add => decode k out = num.add a b
  | .sub => decode k out = num.sub a b
  | .mul => decode k out = num.mul a b
  | .div => decode k out = num.div a b
  | .eq => out = if num.equal a b then 1 else 0
  | .lt => out = if num.lt a b then 1 else 0
  | .gt => out = if num.gt a b then 1 else 0
  | .math f => match k with
    | .f32 => decode .f32 out = f.eval .f32 (decode .f32 x) (decode .f32 y)
    | .f64 => decode .f64 out = f.eval .f64 (decode .f64 x) (decode .f64 y)
    | .int _ => False

private theorem decoded32 (x : Float32) : decode .f32 x.toBits.toUInt64 = x := by
  simpa [Cde.Scalar.toBits] using round_trip .f32 x

private theorem decoded64 (x : Float) : decode .f64 x.toBits = x := by
  simpa [Cde.Scalar.toBits] using round_trip .f64 x

theorem f32_correct (op : FloatOp) (x y : UInt64) :
    op.matches .f32 x y (f32 op.tag.toUInt64 x y) := by
  cases op
  case math f => cases f <;> apply decoded32
  all_goals first | apply decoded32 | rfl | simp [FloatOp.matches, FloatOp.tag, f32]

theorem f64_correct (op : FloatOp) (x y : UInt64) :
    op.matches .f64 x y (f64 op.tag.toUInt64 x y) := by
  cases op
  case math f =>
    cases f <;> simp [FloatOp.matches, FloatOp.tag, f64, decoded64, Cde.MathOp.eval] <;>
      simp [decode, Cde.Scalar.ofBits]
  all_goals simp [FloatOp.matches, FloatOp.tag, f64, decoded64] <;>
    simp [decode, Cde.Scalar.ofBits]

end LeanGen.Runtime
