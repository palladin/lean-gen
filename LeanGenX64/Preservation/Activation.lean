import LeanGenX64.Preservation.Sound
import LeanGenX64.Preservation.Budget

/-! Composition with the actual prologue and epilogue for an arbitrary linked
program. The extra reservation remains available for calls in the body. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LeanGen.X64.Preservation
open Kraken.X64.SysV Kraken.Stack Std.ExtHashMap

structure Invocation where
  t : MachineData
  ra : Int64
  n : Nat
  x : UInt64
  y : UInt64
  final : BuildState
  bound : final.size ≤ 32768
  extra : Nat
  aligned : t.regs.rsp.toBitVec.toNat % 16 = 8
  fit : Frame.frameBytes final + extra + 40 ≤ 2^64

namespace Invocation
variable (v : Invocation)
abbrev bytes := Frame.frameBytes v.final
abbrev depth := v.bytes + v.extra + 40
abbrev initial := Frame.ready v.n v.bytes v.t v.x v.y v.t.dmem
abbrev sp := v.initial.regs.rsp.toBitVec
abbrev saved (P : DataMem → Prop) := Frame.Saved v.t v.ra (Frame.Arguments v.n v.t v.x v.y P)

theorem aligned_body : v.sp.toNat % 16 = 0 := by
  unfold sp initial
  rw [Frame.ready_sp,show Frame.base v.t = v.t.regs.rsp.toBitVec - 40 by unfold Frame.base; bv_omega,
    BitVec.sub_sub,BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),
    BitVec.toNat_add,BitVec.toNat_ofNat,show (40 : BitVec 64).toNat = 40 from rfl]
  have h := v.bound
  have ha := v.aligned
  unfold bytes Frame.frameBytes
  omega

def activation (P : DataMem → Prop) (b : Borrow := .empty) : Activation :=
  ⟨v.initial,v.final,v.bound,Reserve v.extra v.sp ⋆ v.saved P,b,v.aligned_body⟩

theorem stack (P : DataMem → Prop) :
    Reserve (v.bytes+v.extra) (Frame.base v.t) ⋆ v.saved P =
      Owned v.bytes v.sp ⋆ (v.activation P).caller := by
  have fit := v.fit
  rw [reserve_split (localSize := v.bytes) (Nat.le_add_right ..) (by unfold bytes; omega),
    Nat.add_sub_cancel_left]
  simp only [activation,sp,initial,Frame.ready_sp, Reserve]

def origin (idx offset : Nat) : Origin :=
  ⟨Frame.bodyPC idx v.n v.bytes, Frame.bodyIndex v.final offset⟩

def located (m : Image) (name : String) (idx offset : Nat) (tail : Program) :=
  m.program.drop idx = Frame.procedure name v.n v.bytes
    (segment v.final.code.toList (Frame.bodyIndex v.final offset)) ++ tail

variable {v} {m : Image} {idx offset : Nat} {tail : Program} {name : String}
theorem body (h : v.located m name idx offset tail) :
    m.program.drop (v.origin idx offset).pc =
      segment v.final.code.toList (v.origin idx offset).index ++
        (lowerStep 0 .leave ++ lowerStep 0 .ret ++ tail) := by
  simp only [located, Frame.procedure, List.cons_append, List.append_assoc] at h
  have after := Frame.next h
  simp only [origin,Frame.bodyPC,← List.drop_drop, after,List.drop_left,List.append_assoc]

theorem loaded (h : v.located m name idx offset tail) : Loaded m (v.origin idx offset) v.final :=
  ⟨_,(body h).symm⟩

theorem prologue {P : DataMem → Prop}
    (h : v.located m name idx offset tail)
    (call : Kraken.X64.SysV.Call v.depth (Frame.Arguments v.n v.t v.x v.y P) v.ra v.t) :
    Eventually m.step (At m (v.origin idx offset) {name} (v.activation P).start) (m.atPC idx v.t) := by
  simp only [located, Frame.procedure, List.cons_append, List.append_assoc] at h
  apply m.lift
  apply step_at (Frame.head h)
  have alloc := Frame.next h
  refine Frame.enter alloc v.fit call ?_
  intro data mem
  have rest := Division.after (m := m) alloc
  apply Frame.allocate rest
  change data =⋆ Reserve (v.bytes+v.extra) (Frame.base v.t) ⋆ v.saved P at mem
  rw [v.stack] at mem
  apply Eventually.done
  have cells := (v.activation P).enter mem rfl
  change At _ _ _ _ (m.atPC _ (Frame.ready v.n v.bytes v.t v.x v.y data))
  have eq : Frame.ready v.n v.bytes v.t v.x v.y data = {v.initial with dmem := data} := by
    unfold initial Frame.ready Frame.incoming
    split <;> first | rfl | split <;> rfl
  rw [eq]
  refine ⟨rfl,cells,rfl,?_⟩
  change v.initial.df = false
  unfold initial Frame.ready Frame.incoming
  split <;> first | exact call.2.1 | split <;> exact call.2.1

theorem epilogue {d : MachineData} {P : DataMem → Prop} {post : MachineState → Prop}
    (h : v.located m name idx offset tail) (bp : d.regs.rbp = v.initial.regs.rbp)
    (bx : d.regs.rbx = v.initial.regs.rbx) (clear : d.df = false)
    (mem : d.dmem =⋆ Owned v.bytes v.sp ⋆ (v.activation P).caller)
    (cont : ∀ s, Ret v.depth (Frame.Arguments v.n v.t v.x v.y P) v.ra v.t s →
      s.regs.rax = d.regs.rdi → post ⟨s,v.ra⟩) :
    Frame.Runs m.program (pos (v.origin idx offset) v.final) d post := by
  rw [← v.stack] at mem
  have out := Division.after (m := m) (body h)
  have fp : v.initial.regs.rbp = v.t.regs.rsp-8 := by
    unfold initial Frame.ready Frame.incoming
    split <;> first | rfl | split <;> rfl
  have saved : v.initial.regs.rbx = v.t.regs.rbx := by
    unfold initial Frame.ready Frame.incoming
    split <;> first | rfl | split <;> rfl
  exact Frame.finish (tail := tail) out v.fit (bp.trans fp) (bx.trans saved) clear mem cont

end Invocation
end LeanGen.X64.Preservation
