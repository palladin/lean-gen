import LeanGenX64.Preservation.Choose

/-! Overflow tests before bounded multiplication and addition. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {st : σ.denoteIn env} {w' : Words} {v : Slot} {raw : UInt64}
    {act : Build Slot} {res : Except Semantics.Fault (t.denoteIn env)}

variable {i j l : Slot} {x y z' : UInt64}

def fits (mul : Bool) (x y limit : Slot) : Build Slot := open Build in
  if mul then do
    let zero ← literal .size 0
    let bZero ← cmp .size .eq y zero
    let maxA ← bin .size .udiv limit y
    bin .flag .or bZero (← cmp .size .atMost x maxA)
  else do
    let aFits ← cmp .size .atMost x limit
    let remaining ← bin .size .sub limit x
    bin .flag .and aFits (← cmp .size .atMost y remaining)

def value (mul : Bool) (x y : Nat) := if mul then x * y else x + y

theorem Forward.fits (mul : Bool) (i j l : Slot) : Forward (Preservation.fits mul i j l) := by
  unfold Preservation.fits
  split
  · exact (Forward.literal ..).bind fun _ => (Forward.cmp ..).bind fun _ =>
      (Forward.bin ..).bind fun _ => (Forward.cmp ..).bind fun _ => Forward.bin ..
  · exact (Forward.cmp ..).bind fun _ => (Forward.bin ..).bind fun _ =>
      (Forward.cmp ..).bind fun _ => Forward.bin ..

theorem add_fits (x y z : UInt64) :
    (decide (x.toNat ≤ z.toNat) && decide (y.toNat ≤ (binResult .size .sub z x).toNat)) =
      decide (x.toNat + y.toNat ≤ z.toNat) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  by_cases h : x.toNat ≤ z.toNat
  · rw [sub_word h]
    omega
  · omega

theorem mul_fits (x y z : UInt64) :
    (decide (y = 0) || decide (x.toNat ≤ (binResult .size .udiv z y).toNat)) =
      decide (x.toNat * y.toNat ≤ z.toNat) := by
  have div : (binResult .size .udiv z y).toNat = z.toNat / y.toNat := by
    change (binResult .size .udiv z y).toBitVec.toNat = _
    rw [size_bin, binary, divU_eq, BitVec.toNat_udiv]; rfl
  rw [div, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  by_cases h : y = 0
  · simp [h]
  · have nz : 0 < y.toNat := Nat.pos_of_ne_zero (fun e => h (UInt64.toNat_inj.mp e))
    simp [h, Nat.le_div_iff_mul_le nz]

theorem Evaluates.logic {a b : Bool} (op : Build.Binary)
    (l : Operand g s w i (bit a)) (r : Operand g s w j (bit b))
    (p : Bool) (eq : binResult .flag op (bit a) (bit b) = bit p) :
    Evaluates g R s w st .bool (Build.bin .flag op i j) (.ok p) := by
  refine Evaluates.make (raw := binResult .flag op (bit a) (bit b)) eq ?_
  intro m w' e k ctx i u
  exact produces_bin _ _ ctx (l.keep e k).2.2 (r.keep e k).2.2

theorem Evaluates.fits (mul : Bool) (a : Operand g s w i x) (b : Operand g s w j y)
    (lim : Operand g s w l z') :
    Evaluates g R s w st .bool (Preservation.fits mul i j l)
      (.ok (decide (value mul x.toNat y.toNat ≤ z'.toNat))) := by
  have tail (op : Build.Binary) (p i r : Slot) :=
    (Forward.cmp .size .atMost i r).bind fun q => Forward.bin .flag op p q
  cases mul
  · simp only [Preservation.fits, value, Bool.false_eq_true, ↓reduceIte]
    rw [← add_fits]
    refine (Evaluates.cmp .atMost a lim (cmp_ls _ _ _)).let_ (Forward.cmp ..)
      (fun p => (Forward.bin .size .sub l i).bind (tail .and p j)) ?_
    intro u w1 p bits e k ok h
    refine (Evaluates.bin .sub (lim.keep e k) (a.keep e k) rfl).let_ (Forward.bin ..) (tail .and p j) ?_
    intro v w2 r raw f h' rem eq
    refine (Evaluates.cmp .atMost ((b.keep e k).keep f h') rem (cmp_ls _ _ _)).let_
      (Forward.cmp ..) (fun _ => Forward.bin ..) ?_
    intro t w3 q z m n good val
    change raw.toNat = (binResult .size .sub z' x).toNat at eq
    rw [← eq]
    refine Evaluates.logic .and (((ok.flag h).keep f h').keep m n) (good.flag val) _ ?_
    generalize decide (x.toNat ≤ z'.toNat) = a'
    generalize decide (y.toNat ≤ raw.toNat) = b'
    cases a' <;> cases b' <;> rfl
  · simp only [Preservation.fits, value, ↓reduceIte]
    rw [← mul_fits]
    have zero : Build.literal .size 0 = pure (.literal 0) := by simp [Build.literal, LeanGen.Native.NativeType.bytes]
    simp only [zero, pure_bind]
    have lit : Operand g s w (.literal 0) 0 := ⟨trivial, trivial, .lit (by decide)⟩
    refine (Evaluates.cmp .eq b lit (cmp_eq _ _ _)).let_ (Forward.cmp ..)
      (fun p => (Forward.bin .size .udiv l j).bind (tail .or p i)) ?_
    intro u w1 p bits e k ok h
    refine (Evaluates.bin .udiv (lim.keep e k) (b.keep e k) rfl).let_ (Forward.bin ..) (tail .or p i) ?_
    intro v w2 r raw f h' rem eq
    refine (Evaluates.cmp .atMost ((a.keep e k).keep f h') rem (cmp_ls _ _ _)).let_
      (Forward.cmp ..) (fun _ => Forward.bin ..) ?_
    intro t w3 q z m n good val
    change raw.toNat = (binResult .size .udiv z' y).toNat at eq
    rw [← eq]
    refine Evaluates.logic .or (((ok.flag h).keep f h').keep m n) (good.flag val) _ ?_
    generalize decide (y = 0) = a'
    generalize decide (x.toNat ≤ raw.toNat) = b'
    cases a' <;> cases b' <;> rfl


end Preservation
end LeanGen.X64
