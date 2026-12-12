import LeanGen.Kraken.Preservation.Unary

/-! Machine casts, including widening signed values and truncation. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

theorem int_conversion (k l : Cde.IntType) (x : k.denote) :
    l.toBitVec ((Cde.Scalar.int k).convert (.int l) x) =
    (if k.isSigned then (k.toBitVec x).signExtend 64 else (k.toBitVec x).setWidth 64).setWidth l.width := by
  have h (v : BitVec Cde.IntType.i64.width) : v.signExtend 64 = v := BitVec.signExtend_eq v
  cases k <;> cases l <;> first | rfl | (rw [ite_eq_left (by decide), h]; rfl)

theorem truncate_sign {a b : Nat} (le : b ≤ a) (x : BitVec a) :
    (x.signExtend 64).setWidth b = (x.setWidth 64).setWidth b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < a by omega]

theorem conversion_self (k : Cde.Scalar) (x : k.denote) : k.convert k x = x := by
  cases k with
  | int i =>
    have le : i.width ≤ 64 := (scalarWidth (.int i)).2
    apply Cde.IntType.toBitVec_inj.mp
    rw [int_conversion]
    split
    · rw [truncate_sign (Nat.le_refl _), BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_eq]
    all_goals rw [BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_eq]
  | _ => rfl

abbrev applyOne (input : Slot) (act : Build Unit) : Build Slot := do
  Build.load .X9 input
  act
  Build.save .X9

theorem produces_one {i : Slot} {x : UInt64} {out : BitVec 64}
    (ctx : Scope g R s) (h : Holds g.c w i x)
    (act : Build Unit) (fw : Forward act)
    (exec : ∀ (r : Reg64s) (a : StatusFlags),
      Registers act {r with X9 := x} {r with X9 := UInt64.ofBitVec out} a a) :
    Produces g s w (applyOne i act) (.ofBitVec out) := by
  intro v t built placed data pre
  unfold applyOne at built
  obtain ⟨_, u, load, rest⟩ := Build.bind_ok built
  obtain ⟨_, q, coreRun, save⟩ := Build.bind_ok rest
  have one := Forward.load _ _ load
  have two := fw coreRun
  have before := one.trans two
  have pq := placed.before (Forward.save _ save)
  obtain ⟨⟨_, sp, saved⟩, mem, fp, lr⟩ := pre
  apply g.image.prefix
  apply load_exec (r := data.regs) (flags := data.status) load
    (pq.before two).1 sp h _ data.dmem mem
  refine exec data.regs data.status coreRun pq.1 ?_
  intro m hm
  apply Eventually.done
  let d : MachineData := ⟨{data.regs with X9 := .ofBitVec out}, data.status, m⟩
  have held : g.c.storage w d := ⟨hm, fp, lr⟩
  have inside : g.c.inside d := ⟨⟨w, held⟩, sp, saved⟩
  have final := save_exec save (ctx.advance before) placed inside held
  refine eventually_weaken _ _ _ _ ?_ final
  exact fun q hq => ⟨hq.1, hq.2.before before⟩



def castCore (k l : Cde.IntType) : Build Unit := do
  if k.isSigned && k.width < l.width then Build.signExtend .X9 k.width
  Build.narrow .X9 l.width

def castWord (k l : Cde.IntType) (v : BitVec 64) : BitVec 64 :=
  narrow l.width (if k.isSigned && k.width < l.width then extend k.width v else v)

theorem int_cast {k l : Cde.IntType} {x : k.denote} {v : UInt64}
    (h : Raw env g (.scalar (.int k)) x v) :
    Raw env g (.scalar (.int l)) ((Cde.Scalar.int k).convert (.int l) x)
      (.ofBitVec (castWord k l v.toBitVec)) := by
  obtain ⟨pk, lk⟩ : 0 < k.width ∧ k.width ≤ 64 := scalarWidth (.int k)
  obtain ⟨pl, ll⟩ : 0 < l.width ∧ l.width ≤ 64 := scalarWidth (.int l)
  rw [int_iff, int_conversion]
  change castWord k l v.toBitVec = _
  rw [castWord, narrow_eq pl ll, extend_eq pk lk, int_iff.mp h,
    BitVec.setWidth_setWidth_of_le _ lk, BitVec.setWidth_eq]
  by_cases sign : k.isSigned
  · by_cases wider : k.width < l.width
    · simp [sign, wider]
    · simp [sign, wider, truncate_sign (Nat.le_of_not_gt wider)]
  · simp [sign]

theorem produces_cast {i : Slot} {v : UInt64} (k l : Cde.IntType)
    (ctx : Scope g R s) (h : Holds g.c w i v) :
    Produces g s w (applyOne i (castCore k l)) (.ofBitVec (castWord k l v.toBitVec)) := by
  refine produces_one ctx h _ ?_ ?_
  · unfold castCore
    split
    · exact (Forward.signExtend ..).bind fun _ => Forward.narrow ..
    · exact (Forward.pure ()).bind fun _ => Forward.narrow ..
  · intro r flags
    unfold castCore castWord
    split
    · exact Registers.bind (r := {r with X9 := v}) (a := flags) (Registers.extend .X9 k.width)
        (Registers.narrow .X9 l.width) (Forward.narrow ..)
    · exact Registers.narrow (r := {r with X9 := v}) (a := flags) .X9 l.width

theorem scalar_tag (k : Cde.Scalar) : Runtime.scalarTag k < 2 ^ 64 := by
  cases k with
  | int i => cases i <;> decide
  | _ => decide

theorem Expression.convert {k l : Cde.Scalar}
    {a : (Semantics.kernelOperations env).Exp σ (.scalar k)} {b : kernelOperations.Exp σ (.scalar k)}
    (da : Derives R (.exp σ (.scalar k)) a b) (e : Expression R a b) :
    Expression R ((Semantics.kernelOperations env).convert k l a) (kernelOperations.convert k l b) := by
  refine Expression.unary da e (k.convert l) (Build.convert k l) ?_ rfl
    (fun _ => Forward.convert ..) ?_
  · intro st
    change Functor.map (k.convert l) (a st) = _
    cases a st <;> rfl
  · intro g s w i v x ctx input val
    have runtime : Raw env g (.scalar l) (k.convert l x)
        (Runtime.cast (Runtime.scalarTag k).toUInt64 (Runtime.scalarTag l).toUInt64 v) := by
      obtain ⟨_, rfl⟩ := val
      refine ⟨?_, Runtime.cast_correct ..⟩
      rw [Runtime.raw_cast]
      exact scalar_fits _
    unfold Build.convert
    split
    · rename_i same
      obtain rfl := eq_of_beq same
      rw [conversion_self]
      exact ⟨v, val, input.pure⟩
    · split
      · rename_i _ _ a' b' eq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        refine ⟨_, int_cast (l := b') val, ?_⟩
        have eq : (do
            Build.load .X9 i
            if a'.isSigned && a'.width < b'.width then Build.signExtend .X9 a'.width
            Build.narrow .X9 b'.width
            Build.save .X9) = applyOne i (castCore a' b') := by
          unfold applyOne castCore
          split <;> simp only [bind_assoc]
        rw [eq]
        intro out final
        exact produces_cast a' b' ctx input.2.2
      · exact ⟨_, runtime, produces_invoke ctx (.lit (scalar_tag k)) (.lit (scalar_tag l))
          input.2.2 g.runtime.cast⟩

end Preservation
end LeanGen.AArch64
