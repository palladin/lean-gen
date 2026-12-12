import LeanGenX64.Preservation.Moves
/-! The call instruction pushes the return address. The seventh and eighth
argument words (or one padding cell) belong to the caller. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation
open Kraken.X64.SysV Kraken.Stack Std.ExtHashMap

variable {g : World} {s : BuildState} {w : Words}
    {d t : MachineData} {r : Cde.Scalar} {k : Nat}
    {name : String} {args : Array Slot} {src : Except Semantics.Fault r.denote}

def outgoing (n : Nat) (sp : BitVec 64) (x y : UInt64) (P : DataMem → Prop) :=
  if n ≤ 6 then P else Frame.Cell x.toBitVec sp ⋆ (Frame.Cell y.toBitVec (sp+8) ⋆ P)

theorem outgoing_eq (n : Nat) (x y : UInt64) (P : DataMem → Prop)
    (enter : t.regs = {d.regs with rsp := d.regs.rsp - 8}) :
    callFrame n t x y P = outgoing n d.regs.rsp.toBitVec x y P := by
  unfold callFrame padding Frame.Arguments outgoing
  rw [enter]
  have sp : (d.regs.rsp-8).toBitVec = d.regs.rsp.toBitVec - 8 := rfl
  have high : d.regs.rsp.toBitVec - 8 + 16 = d.regs.rsp.toBitVec + 8 := by bv_omega
  simp only [sp,BitVec.sub_add_cancel,high]
  by_cases lo : n ≤ 6
  · simp [lo,show ¬ 7 ≤ n by omega,show ¬ 8 ≤ n by omega,show n ≠ 7 by omega]
  by_cases mid : n = 7
  · subst n; rfl
  · simp [lo,mid,show 8 ≤ n by omega]

theorem installed_at {c : Activation} {x y : UInt64}
    (enter : t.regs = {d.regs with rsp := d.regs.rsp - 8})
    (hx : 7 ≤ args.size → x = d.regs.r10)
    (hy : 8 ≤ args.size → y = d.regs.r11)
    (h : Installed c w args d.regs) : Installed c w args (given args.size t x y) := by
  intro i hi
  suffices arg (given args.size t x y) i = arg d.regs i by rw [this]; exact h i hi
  cases a : argument i with
  | error => simp [arg,a]
  | ok reg =>
    have := argument_bound a
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    unfold given Frame.incoming Frame.start
    rw [enter]
    split
    · rw [hx (by omega),hy (by omega)]
      rcases choices with h|h|h|h|h|h|h|h <;> subst i <;> rfl
    · split
      · rw [hx (by omega)]
        rcases choices with h|h|h|h|h|h|h|h <;> subst i <;> first | rfl | omega
      · rcases choices with h|h|h|h|h|h|h|h <;> subst i <;> first | rfl | omega

def Back (d : MachineData) (bytes : Nat) (P : DataMem → Prop) (ra : Int64)
    (r : Cde.Scalar) (val : r.denote) (q : MachineState) : Prop :=
  q.pc = ra ∧ q.data.regs.rsp = d.regs.rsp ∧ q.data.df = false ∧ SavedRegs d q.data ∧
  (q.data.dmem =⋆ Reserve bytes d.regs.rsp.toBitVec ⋆ P) ∧
  Admissible (.scalar r) q.data.regs.rax ∧ Runtime.decode r q.data.regs.rax = val

theorem invoke_at {bytes : Nat} {x y : UInt64}
    (ready : Prepared g s w name [] r src args)
    (hd : g.image.program[k]? = some (callOp name))
    (room : 8 ≤ bytes) (fit : bytes ≤ 2^64) (budget : bytes-8 = g.extra - callBytes args.size)
    (aligned : d.regs.rsp.toBitVec.toNat % 16 = 0) (df : d.df = false)
    (hx : 7 ≤ args.size → x = d.regs.r10) (hy : 8 ≤ args.size → y = d.regs.r11)
    (installed : Installed g.c w args d.regs)
    (mem : d.dmem =⋆ Reserve bytes d.regs.rsp.toBitVec ⋆
      outgoing args.size d.regs.rsp.toBitVec x y (g.saved w)) :
    Observes g.image src (Back d bytes (outgoing args.size d.regs.rsp.toBitVec x y (g.saved w))
      (g.image.pc (k+1)) r) (g.image.atPC k d) := by
  obtain ⟨j,hj⟩ := ready.linked
  refine Observes.before (call_entry hd hj room fit aligned df mem) ?_
  rintro ⟨t,pc⟩ ⟨rfl,enter,input⟩
  have frame := outgoing_eq (d := d) args.size x y (g.saved w) enter
  rw [budget,← frame] at input
  obtain ⟨j',hj',run⟩ := ready.finish (.refl _ _) () t _ args.size x y rfl
    (installed_at enter hx hy installed) trivial input
  have same := (Image.resolve hj').symm.trans (Image.resolve hj)
  have heq : g.image.pc j' = g.image.pc j := Option.some.inj same
  change Observes g.image src _ (g.image.atPC j' t) at run
  rw [← heq]
  refine run.weaken ?_
  rintro v q ⟨pc,ret,adm,decode⟩
  rw [← budget,frame] at ret
  obtain ⟨sp,df,saved,mem⟩ := call_return (d := d) room fit enter ret
  exact ⟨pc,sp,df,saved,mem,adm,decode⟩

end LeanGen.X64.Preservation
