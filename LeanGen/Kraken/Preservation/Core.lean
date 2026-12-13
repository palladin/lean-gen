import LeanGen.Kraken.Preservation.Produce

/-! Register execution of the arithmetic cores. The semantics of each
instruction comes from Kraken, including both division-by-zero cases. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

/-- Register-only blocks leave every byte of memory unchanged. -/
def Registers (act : Build Unit) (r r' : Reg64s) (a b : StatusFlags) : Prop :=
  ∀ {s u : BuildState} {m : Image} {o : Nat} {f : Frame} {w : Words}
    {post : MachineState → Prop},
    act.run s = .ok ((), u) → Loaded m o u →
    Reaches m.program f post (pos o u) r' b w → Reaches m.program f post (pos o s) r a w

variable {a b c : StatusFlags} {r r' r'' : Reg64s} {A B : Build Unit}

theorem Registers.bind (first : Registers A r r' a b)
    (second : Registers B r' r'' b c) (fw : Forward B) :
    Registers (A >>= fun _ => B) r r'' a c := by
  intro s u m o f w post run placed next
  obtain ⟨_, mid, left, right⟩ := Build.bind_ok run
  exact first left (placed.before (fw right)) (second right placed next)

theorem Registers.pure : Registers (pure ()) r r a a := by
  intro s u m o f w post h placed next
  have eq : s = u := (Prod.mk.inj (Except.ok.inj h)).2
  subst s
  exact next

theorem Registers.emit {op : Operation .W64}
    (proof : ∀ {m : Image} {k : Nat} {f : Frame} {w : Words} {post : MachineState → Prop},
      m.program[k]? = some (instr op) →
      Reaches m.program f post (k+1) r' b w → Reaches m.program f post k r a w) :
    Registers (Build.emit op) r r' a b := by
  intro s u m o f w post run placed next
  have eq : push s (instr op) = u := (Prod.mk.inj (Except.ok.inj run)).2
  subst u
  rw [pos_push] at next
  exact proof placed.last next

def narrow (n : Nat) (x : BitVec 64) :=
  if n < 64 then evalUBFM (w := .W64) x 0 (n-1) else x
def extend (n : Nat) (x : BitVec 64) :=
  if n < 64 then evalSBFM (w := .W64) x 0 (n-1) else x

theorem Registers.narrow (x : XReg) (n : Nat) :
    Registers (Build.narrow x n) r
      (r.setRegOrZr (reg x) (Preservation.narrow n (word r x).toBitVec)) a a := by
  unfold Build.narrow Preservation.narrow
  split
  · apply Registers.emit
    intro m k f w post h next mem hm
    apply step_at h
    simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regZr,
      MachineData.setRegOrZr, Kraken.Effects.All]
    exact next mem hm
  · rw [word_set_self]
    exact Registers.pure

theorem Registers.extend (x : XReg) (n : Nat) :
    Registers (Build.signExtend x n) r
      (r.setRegOrZr (reg x) (Preservation.extend n (word r x).toBitVec)) a a := by
  unfold Build.signExtend Preservation.extend
  split
  · apply Registers.emit
    intro m k f w post h next mem hm
    apply step_at h
    simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regZr,
      MachineData.setRegOrZr, Kraken.Effects.All]
    exact next mem hm
  · rw [word_set_self]
    exact Registers.pure

def divU (x y : BitVec 64) := if y == 0 then 0 else x / y
def divS (x y : BitVec 64) := if y == 0 then 0 else x.sdiv y

def binary (n : Nat) (op : Build.Binary) (x y : BitVec 64) : BitVec 64 :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .udiv => divU x y
  | .sdiv => divS (extend n x) (extend n y)
  | .urem => x - divU x y * y
  | .srem => extend n x - divS (extend n x) (extend n y) * extend n y
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .shl => x <<< (y.toNat % 64)
  | .shr => x.ushiftRight (y.toNat % 64)
  | .sar => x.sshiftRight (y.toNat % 64)

def workRegs (r : Reg64s) (x y z : BitVec 64) : Reg64s :=
  {r with X9 := .ofBitVec x, X10 := .ofBitVec y, X11 := .ofBitVec z}

theorem binary_registers (n : Nat) (op : Build.Binary) (r : Reg64s) (flags : StatusFlags) :
    ∃ b c, Registers (Build.binaryCore n op) r
      (workRegs r (binary n op r.X9.toBitVec r.X10.toBitVec) b c) flags flags := by
  unfold Build.binaryCore
  cases op with
  | add => exact ⟨r.X10.toBitVec, r.X11.toBitVec, Registers.emit fun h next => Reaches.plus _ _ _ h next⟩
  | mul => exact ⟨r.X10.toBitVec, r.X11.toBitVec, Registers.emit fun h next => Reaches.mul _ _ _ h next⟩
  | sub | and | or | xor =>
    refine ⟨r.X10.toBitVec, r.X11.toBitVec, Registers.emit ?_⟩
    intro m k f w post h next mem hm
    apply step_at h
    simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regZr,
      shift, ShiftRegExpr.interp, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero,
      MachineData.setRegOrZr, Kraken.Effects.All]
    exact next mem hm
  | udiv | shl | shr | sar =>
    refine ⟨r.X10.toBitVec, r.X11.toBitVec, Registers.emit ?_⟩
    intro m k f w post h next mem hm
    apply step_at h
    simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regZr,
      MachineData.setRegOrZr, Kraken.Effects.All]
    exact next mem hm
  | urem =>
    refine ⟨r.X10.toBitVec, divU r.X9.toBitVec r.X10.toBitVec,
      Registers.bind (r' := {r with X11 := .ofBitVec (divU r.X9.toBitVec r.X10.toBitVec)})
        (b := flags) (Registers.emit ?_) (Registers.emit ?_) (Forward.emit _)⟩
    all_goals
      intro m k f w post h next mem hm
      apply step_at h
      simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regZr,
        MachineData.setRegOrZr, Kraken.Effects.All]
      exact next mem hm
  | srem =>
    let x := extend n r.X9.toBitVec
    let y := extend n r.X10.toBitVec
    refine ⟨y, divS x y, Registers.bind (Registers.extend .X9 n)
      (Registers.bind (Registers.extend .X10 n)
        (Registers.bind (r' := workRegs r x y (divS x y)) (b := flags)
          (Registers.emit ?_) (Registers.emit ?_) (Forward.emit _))
        ((Forward.emit _).bind fun _ => Forward.emit _))
      ((Forward.signExtend ..).bind fun _ => (Forward.emit _).bind fun _ => Forward.emit _)⟩
    all_goals
      intro m k f w post h next mem hm
      apply step_at h
      simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regZr,
        MachineData.setRegOrZr, Kraken.Effects.All]
      exact next mem hm
  | sdiv =>
    refine ⟨extend n r.X10.toBitVec, r.X11.toBitVec,
      Registers.bind (Registers.extend .X9 n) (Registers.bind (Registers.extend .X10 n) (Registers.emit ?_) (Forward.emit _))
        ((Forward.signExtend ..).bind fun _ => Forward.emit _)⟩
    intro m k f w post h next mem hm
    apply step_at h
    simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regZr,
      MachineData.setRegOrZr, Kraken.Effects.All]
    exact next mem hm


theorem Forward.binaryCore (n : Nat) (op : Build.Binary) :
    Forward (Build.binaryCore n op) := by
  cases op with
  | sdiv => exact (Forward.signExtend ..).bind fun _ =>
      (Forward.signExtend ..).bind fun _ => Forward.emit _
  | srem => exact (Forward.signExtend ..).bind fun _ => (Forward.signExtend ..).bind fun _ =>
      (Forward.emit _).bind fun _ => Forward.emit _
  | urem => exact (Forward.emit _).bind fun _ => Forward.emit _
  | _ => exact Forward.emit _

theorem Produced.before {out : Slot} {raw : UInt64} (h : Produced g u z w out raw d)
    (e : Extends s u) : Produced g s z w out raw d := by
  obtain ⟨ins, early, safe, w', store, keep, read⟩ := h
  exact ⟨ins, early, safe, w', store, fun i h => keep i (h.imp_left (fun h => Nat.lt_of_lt_of_le h e.size)), read⟩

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

abbrev applyTwo (left right : Slot) (act : Build Unit) : Build Slot := do
  Build.load .X9 left
  Build.load .X10 right
  act
  Build.save .X9

theorem produces_two {left right : Slot} {x y : UInt64} {out : BitVec 64}
    (ctx : Scope g R s) (l : Holds g.c w left x) (h : Holds g.c w right y)
    (act : Build Unit) (fw : Forward act)
    (exec : ∀ (r : Reg64s) (a : StatusFlags), ∃ b c flags,
      Registers act {r with X9 := x, X10 := y} (workRegs r out b c) a flags) :
    Produces g s w (applyTwo left right act) (.ofBitVec out) := by
  intro v t built placed data pre
  unfold applyTwo at built
  obtain ⟨_, u, load, rest⟩ := Build.bind_ok built
  obtain ⟨_, z, load', rest'⟩ := Build.bind_ok rest
  obtain ⟨_, q, coreRun, save⟩ := Build.bind_ok rest'
  have one := Forward.load _ _ load
  have two := Forward.load _ _ load'
  have three := fw coreRun
  have before := (one.trans two).trans three
  have pq := placed.before (Forward.save _ save)
  have pz := pq.before three
  obtain ⟨b, c, flags, effect⟩ := exec data.regs data.status
  obtain ⟨⟨_, sp, saved⟩, mem, fp, lr⟩ := pre
  apply g.image.prefix
  apply load_exec (r := data.regs) (flags := data.status) load
    (pz.before two).1 sp l _ data.dmem mem
  refine load_exec load' pz.1 sp h ?_
  refine effect coreRun pq.1 ?_
  intro m hm
  apply Eventually.done
  let d : MachineData := ⟨workRegs data.regs out b c, flags, m⟩
  have held : g.c.storage w d := ⟨hm, fp, lr⟩
  have inside : g.c.inside d := ⟨⟨w, held⟩, sp, saved⟩
  have final := save_exec save (ctx.advance before) placed inside held
  refine eventually_weaken _ _ _ _ ?_ final
  exact fun q hq => ⟨hq.1, hq.2.before before⟩

def binResult (ty : NativeType) (op : Build.Binary) (x y : UInt64) : UInt64 :=
  let n := ty.bytes*8
  .ofBitVec (narrow n (binary n op x.toBitVec y.toBitVec))

theorem produces_wideBin {left right : Slot} {x y : UInt64}
    (ty : NativeType) (op : Build.Binary)
    (ctx : Scope g R s) (l : Holds g.c w left x) (h : Holds g.c w right y) :
    Produces g s w (Build.wideBin ty op left right) (binResult ty op x y) := by
  let n := ty.bytes*8
  let act : Build Unit := do Build.binaryCore n op; Build.narrow .X9 n
  have eq : Build.wideBin ty op left right = applyTwo left right act := by
    simp only [Build.wideBin, applyTwo, act, n, bind_assoc]
  rw [eq]
  intro v t built placed
  refine produces_two (out := (binResult ty op x y).toBitVec) ctx l h act
    ((Forward.binaryCore ..).bind fun _ => Forward.narrow ..) ?_ built placed
  intro r flags
  obtain ⟨b, c, effect⟩ := binary_registers n op {r with X9 := x, X10 := y} flags
  exact ⟨b,c,flags, effect.bind (Registers.narrow .X9 n) (Forward.narrow ..)⟩

end Preservation
end LeanGen.AArch64
