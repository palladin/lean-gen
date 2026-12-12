import LeanGenX64.Preservation.Unary

/-! Machine casts, including widening signed values and truncation. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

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
  Build.load .lhs input
  act
  Build.save .lhs

theorem produces_one {i : Slot} {x : UInt64} {out : BitVec 64}
    (ctx : Scope g R s) (h : Holds g.c w i x)
    (act : Build Unit) (fw : Forward act)
    (exec : ∀ (r : Reg64s),
      Registers act {r with rax := x} {r with rax := UInt64.ofBitVec out}) :
    Produces g s w (applyOne i act) (.ofBitVec out) := by
  intro v t built placed data pre
  unfold applyOne at built
  obtain ⟨_, u, load, rest⟩ := Build.bind_ok built
  obtain ⟨_, q, coreRun, save⟩ := Build.bind_ok rest
  have one := Forward.load _ _ load
  have two := fw coreRun
  have before := one.trans two
  have pq := placed.before (Forward.save _ save)
  apply g.image.flatten
  apply Reaches.run _ pre.1 pre.2
  obtain ⟨⟨_, sp, saved⟩, mem⟩ := pre
  apply load_exec (r := data.regs) (flags := data.status) load
    (pq.before two).1 sp h
  refine exec data.regs coreRun pq.1 ?_
  intro flags zs m hm
  apply Eventually.done
  let d : MachineData := ⟨{data.regs with rax := .ofBitVec out}, zs, flags, false, m⟩
  have held : g.c.storage w d := hm
  have inside : g.c.inside d := ⟨⟨w, held⟩, sp, saved.1,saved.2.1,rfl⟩
  have final := save_exec save (ctx.advance before) placed inside held
  refine eventually_weaken _ _ _ _ ?_ final
  exact fun q hq => ⟨hq.1, hq.2.before before⟩



def castCore (k l : Cde.IntType) : Build Unit := do
  if k.isSigned && k.width < l.width then Build.extend .lhs (k.width / 8) true
  Build.extend .lhs (l.width / 8)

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
    · exact (Forward.extend ..).bind fun _ => Forward.extend ..
    · exact (Forward.pure ()).bind fun _ => Forward.extend ..
  · intro r
    have le (i : Cde.IntType) : i.width / 8 ≤ 8 := by cases i <;> decide
    have eq (i : Cde.IntType) : i.width/8 * 8 = i.width := by cases i <;> rfl
    unfold castCore castWord
    split
    · have h := @Registers.width {r with rax := v} .lhs (k.width/8) true (le k)
      have hl := @Registers.width {r with rax := .ofBitVec (extend k.width v.toBitVec)} .lhs (l.width/8) false (le l)
      rw [eq] at h hl
      intro s u m o f w post a run p next
      exact Registers.bind h hl (Forward.extend ..) run p next
    · have hl := @Registers.width {r with rax := v} .lhs (l.width/8) false (le l)
      rw [eq] at hl
      exact @hl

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
            Build.load .lhs i
            if a'.isSigned && a'.width < b'.width then Build.extend .lhs (a'.width / 8) true
            Build.extend .lhs (b'.width / 8)
            Build.save .lhs) = applyOne i (castCore a' b') := by
          unfold applyOne castCore
          split <;> simp only [bind_assoc]
        rw [eq]
        intro out final
        exact produces_cast a' b' ctx input.2.2
      · exact ⟨_, runtime, produces_invoke ctx (.lit (scalar_tag k)) (.lit (scalar_tag l))
          input.2.2 g.runtime.cast⟩

end Preservation
end LeanGen.X64
