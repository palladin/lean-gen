import LeanGenX64.Preservation.Core

/-! Three-word runtime calls under the caller's actual stack and memory contract. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

open Std.ExtHashMap Kraken.X64.SysV

theorem invoke_three (name : String) (i j k : Slot) :
    Build.invoke name #[i,j,k] = (do
      Build.load .arg0 i
      Build.load .arg1 j
      Build.load .arg2 k
      Build.emit (.call name 3)
      Build.save .arg0) := by
  simp [Build.invoke, Build.loadArgs, bind_assoc, argument, ofExcept]
  rfl


open Kraken.Stack

theorem call_entry {m : Image} {k j bytes : Nat} {name : String} {P : DataMem → Prop}
    (hd : m.program[k]? = some (callOp name)) (hj : m.program[j]? = some (.label name))
    (room : 8 ≤ bytes) (fit : bytes ≤ 2^64) (aligned : d.regs.rsp.toBitVec.toNat % 16 = 0)
    (df : d.df = false) (mem : d.dmem =⋆ Reserve bytes d.regs.rsp.toBitVec ⋆ P) :
    Eventually m.step (fun q => q.pc = m.pc j ∧
      q.data.regs = {d.regs with rsp := d.regs.rsp - 8} ∧
      Kraken.X64.SysV.Call (bytes-8) P (m.pc (k+1)) q.data) (m.atPC k d) := by
  rw [reserve_split room fit] at mem
  obtain ⟨bs,len,bytes⟩ := Owned.elim mem
  have load := Mem.loadInt_sep _ _ Width.W64.bytes _ _ bytes len (by decide)
  have out := Mem.storeInt_sep _ 8 bs _ _ ⟨bytes, len⟩ (m.pc (k+1)).toBitVec.toInt
  apply m.lift
  apply step_at hd
  letI := m.program.toExecutable.labels
  have sp : d.regs.get64 .rsp - Width.W64.bytesv = d.regs.rsp.toBitVec - 8 := rfl
  change Mem.loadInt d.dmem (d.regs.rsp.toBitVec - 8) Width.W64.bytes = _ at load
  simp only [callOp,Frame.op,Directive.interp,Instr.interp,Operation.interp,RelRegOrMem.interp,
    rel,ConstExpr.interp!,relative,Int64.ofBitVec_toBitVec,MachineData.store,sp,
    Kraken.Labels.label!_of_label? (Image.resolve hj),load,Kraken.Effects.All_require_write_access,
    Kraken.Effects.All]
  refine .done _ ⟨rfl,rfl,?_,df,out⟩
  change (d.regs.rsp.toBitVec - 8).toNat % 16 = 8
  rw [BitVec.toNat_sub, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  omega

theorem call_return {bytes : Nat} {ra : Int64} {t : MachineData} {P : DataMem → Prop}
    (room : 8 ≤ bytes) (fit : bytes ≤ 2^64)
    (enter : t.regs = {d.regs with rsp := d.regs.rsp - 8}) {out : MachineData}
    (ret : Ret (bytes-8) P ra t out) :
    out.regs.rsp = d.regs.rsp ∧ out.df = false ∧ SavedRegs d out ∧
      (out.dmem =⋆ Reserve bytes d.regs.rsp.toBitVec ⋆ P) := by
  obtain ⟨sp,df,saved,mem⟩ := ret
  unfold SavedRegs at saved
  rw [enter] at sp mem saved
  refine ⟨UInt64.toBitVec_inj.mp (sp.trans (BitVec.sub_add_cancel ..)), df,saved,?_⟩
  rw [reserve_split room fit]
  exact mem

theorem move_result {m : Image} {k : Nat} {post : MachineState → Prop}
    (hd : m.program[k]? = some (Frame.op (.mov (.reg .rdi) (.reg .rax))))
    (cont : Frame.Runs m.program (k+1) {d with regs.rdi := d.regs.rax} post) :
    Frame.Runs m.program k d post := by
  apply step_at hd
  simp only [Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
    Reg.rax,get64_low,Reg64s.get64,Kraken.Effects.All]
  exact cont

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
  have eq : push l (.call name 3) = h := (Prod.mk.inj (Except.ok.inj transfer)).2
  subst h
  obtain ⟨tail,hd⟩ := ph.1.last
  change g.image.program.drop _ = callOp name :: Frame.op (.mov (.reg .rdi) (.reg .rax)) :: tail at hd
  obtain ⟨entry,hj,call⟩ := link _ (Frame.head hd)
  let frame := (cells g.c.frame.start w g.c.frame.count ⋆ g.c.borrow.part w) ⋆ g.memory
  apply g.image.flatten
  apply Reaches.run _ pre.1 pre.2
  obtain ⟨⟨_, sp, kept⟩, mem⟩ := pre
  apply load_exec first (pq.before two).1 sp a
  refine load_exec second pq.1 sp b ?_
  refine load_exec third pl.1 sp c ?_
  intro zs mm hm
  let d : MachineData := ⟨{data.regs with rdi := x,rsi := y,rdx := z},zs,data.status,false,mm⟩
  have mem' := (helper_memory g w mm).mp hm
  rw [← sp] at mem'
  have alignment : d.regs.rsp.toBitVec.toNat % 16 = 0 := by
    change data.regs.rsp.toBitVec.toNat % 16 = 0
    rw [sp]
    exact g.c.aligned
  have reach := call_entry (P := frame) (Frame.head hd) hj g.runtime.room g.runtime.fit alignment rfl mem'
  apply Eventually.done
  refine eventually_trans _ _ _ _ reach ?_
  rintro ⟨entryState,pc⟩ ⟨rfl,regEq,input⟩
  refine eventually_trans _ _ _ _ (call frame _ input) ?_
  rintro ⟨out,pc⟩ ⟨rfl,ret,val⟩
  have restored := call_return (d := d) g.runtime.room g.runtime.fit regEq ret
  obtain ⟨sp',df,saved,hm⟩ := restored
  change out.dmem =⋆ Reserve g.extra data.regs.rsp.toBitVec ⋆ frame at hm
  rw [sp] at hm
  apply g.image.prefix
  apply move_result (Frame.head (Frame.next hd))
  apply Eventually.done
  let e := {out with regs.rdi := out.regs.rax}
  have store : g.c.storage w e := (helper_memory g w _).mpr hm
  have ins : g.c.inside e :=
    ⟨⟨_, store⟩, sp'.trans sp, saved.2.1.trans kept.1, saved.1.trans kept.2.1, df⟩
  have final := save_exec save (ctx.advance before) placed ins store
  change out.regs.rax = fn entryState.regs.rdi entryState.regs.rsi entryState.regs.rdx at val
  rw [regEq] at val
  rw [pos_push, show word e.regs .arg0 = fn x y z from val] at final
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
end LeanGen.X64
