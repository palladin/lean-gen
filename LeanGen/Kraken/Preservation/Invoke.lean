import LeanGen.Kraken.Preservation.Integer

/-! Three-word runtime calls under the caller's actual stack and memory contract. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

open Std.ExtHashMap Kraken.AArch64.AAPCS64

theorem invoke_three (name : String) (i j k : Slot) :
    Build.invoke name #[i,j,k] = (do
      Build.load .X0 i
      Build.load .X1 j
      Build.load .X2 k
      Build.emit (.BL (.label name))
      Build.save .X0) := by
  simp [Build.invoke, Build.loadArgs, bind_assoc, argReg, ofExcept]
  rfl

theorem helper_memory (g : World) (w : Words) (d : DataMem) :
    g.c.frame.holds w d ↔
      d =⋆ Kraken.Stack.Reserve g.extra g.c.sp.toBitVec ⋆
        ((cells g.c.frame.start w g.c.frame.count ⋆ g.c.borrow.part w) ⋆ g.memory) := by
  change (d =⋆ cells g.c.frame.start w g.c.frame.count ⋆ g.c.borrow.attach w g.c.caller) ↔ _
  rw [Borrow.separate, ← sep_assoc, g.outside, sep_comm_l]


theorem produces_invoke {name : String} {fn : UInt64 → UInt64 → UInt64 → UInt64}
    {i j k : Slot} {x y z : UInt64}
    (ctx : Scope g R s) (a : Holds g.c w i x) (b : Holds g.c w j y) (c : Holds g.c w k z)
    (link : helper g.image g.extra name fn) :
    Produces g s w (Build.invoke name #[i,j,k]) (fn x y z) := by
  intro v t built placed data pre
  rw [invoke_three] at built
  obtain ⟨_, u, first, rest⟩ := Build.bind_ok built
  obtain ⟨_, q, second, rest'⟩ := Build.bind_ok rest
  obtain ⟨_, l, third, afterLoad⟩ := Build.bind_ok rest'
  obtain ⟨_, h, transfer, save⟩ := Build.bind_ok afterLoad
  have one := Forward.load _ _ first
  have two := Forward.load _ _ second
  have three := Forward.load _ _ third
  have four := Forward.emit _ transfer
  have before := ((one.trans two).trans three).trans four
  have ph := placed.before (Forward.save _ save)
  have pl := ph.before four
  have pq := pl.before three
  obtain ⟨⟨_, sp, kept⟩, mem, fp, lr⟩ := pre
  have eq : push l (instr (.BL (.label name))) = h := (Prod.mk.inj (Except.ok.inj transfer)).2
  subst h
  obtain ⟨entry, call⟩ := link _ ph.1.last
  let frame := (cells g.c.frame.start w g.c.frame.count ⋆ g.c.borrow.part w) ⋆ g.memory
  apply g.image.prefix
  apply load_exec (r := data.regs) (flags := data.status) first
    (pq.before two).1 sp a _ data.dmem mem
  refine load_exec second pq.1 sp b ?_
  refine load_exec third pl.1 sp c ?_
  refine Reaches.bl_then ph.1.last (call frame) ?_ ?_
  · intro m hm
    have mem' := (helper_memory g w m).mp hm
    rw [← sp] at mem'
    refine ⟨?_, rfl, mem'⟩
    change data.regs.SP.toBitVec.toNat % 16 = 0
    rw [sp]
    have := congrArg BitVec.toNat g.c.alignment.2.2
    simpa using this
  · intro _ _ out ret
    obtain ⟨⟨sp', saved, hm⟩, val⟩ := ret
    change out.regs.SP.toBitVec = data.regs.SP.toBitVec at sp'
    change out.dmem =⋆ Kraken.Stack.Reserve g.extra data.regs.SP.toBitVec ⋆ frame at hm
    rw [sp] at hm
    have store : g.c.storage w out := ⟨(helper_memory g w _).mpr hm, fp, lr⟩
    have ins : g.c.inside out := by
      refine ⟨⟨_, store⟩, (UInt64.toBitVec_inj.mp sp').trans sp, ?_⟩
      change SavedRegs data out at saved
      unfold SavedRegs at saved kept ⊢
      grind
    have final := save_exec save (ctx.advance before) placed ins store
    rw [pos_push, show word out.regs .X0 = fn x y z from val] at final
    refine eventually_weaken _ _ _ _ ?_ final
    exact fun q hq => ⟨hq.1, hq.2.before before⟩

theorem float_tag (op : Runtime.FloatOp) : op.tag < 2 ^ 64 := by
  cases op
  case math f => cases f <;> decide
  all_goals decide

theorem f32_exec {i j : Slot} {x y : UInt64}
    (ctx : Scope g R s) (a : Holds g.c w i x) (b : Holds g.c w j y) (op : Runtime.FloatOp) :
    Produces g s w (Build.fp .f32 op i j) (Runtime.f32 op.tag.toUInt64 x y) :=
  produces_invoke ctx (.lit (float_tag op)) a b g.runtime.f32

theorem f64_exec {i j : Slot} {x y : UInt64}
    (ctx : Scope g R s) (a : Holds g.c w i x) (b : Holds g.c w j y) (op : Runtime.FloatOp) :
    Produces g s w (Build.fp .f64 op i j) (Runtime.f64 op.tag.toUInt64 x y) :=
  produces_invoke ctx (.lit (float_tag op)) a b g.runtime.f64

theorem f32_range (op : Runtime.FloatOp) (x y : UInt64) :
    Admissible (.scalar .f32) (Runtime.f32 op.tag.toUInt64 x y) := by
  have fits (x : UInt32) : x.toUInt64.toNat < 2 ^ 32 := by
    rw [UInt32.toNat_toUInt64]; exact x.toNat_lt_size
  refine ⟨by decide, ?_⟩
  cases op
  case math f => cases f <;> exact fits _
  all_goals first | exact fits _ | (simp [Runtime.f32, Runtime.FloatOp.tag]; split <;> decide)

theorem f64_range (z : UInt64) : Admissible (.scalar .f64) z :=
  ⟨by decide, z.toNat_lt_size⟩

end Preservation
end LeanGen.AArch64
