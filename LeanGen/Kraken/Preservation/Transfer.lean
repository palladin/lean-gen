import LeanGen.Kraken.Preservation.Access
import LeanGen.Kraken.Preservation.Iteration

/-! Execution of computed addresses, loads and stores in the generated image. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {ty : NativeType} {p i : Slot} {raw addr : UInt64} {off : Nat}
    {st : σ.denoteIn env} {w' : Words}

private theorem prepareAddress_exec {m : Image} {o : Nat} {c : Activation}
    {post : MachineState → Prop} {regs : Reg64s} {flags : StatusFlags} {disp : Option Nat}
    (choice : Build.directOffset ty p = disp)
    (built : (Build.prepareAddress p disp).run s = .ok ((), u)) (placed : Loaded m o u)
    (sp : regs.SP = c.sp) (ptr : Holds c w p addr)
    (next : ∀ tmp, resolved disp regs.SP tmp = addr →
      Reaches m.program c.frame post (pos o u) {regs with X10 := tmp} flags w) :
    Reaches m.program c.frame post (pos o s) regs flags w := by
  cases disp with
  | none => exact load_exec (x := .X10) built placed sp ptr (next addr rfl)
  | some off =>
    obtain rfl : s = u := (Prod.mk.inj (Except.ok.inj built)).2
    apply next regs.X10
    cases ptr with
    | lit | slot => contradiction
    | addr =>
      rw [Build.directOffset] at choice
      split at choice <;> try contradiction
      cases choice
      rw [sp]
      rfl

theorem read_code (width : Width ty.bytes) :
    Build.read ty p = (do
      Build.prepareAddress p (Build.directOffset ty p)
      Build.push (readOp (Build.directOffset ty p) ty.bytes)
      Build.save .X9) := by
  rcases width with h | h | h | h <;> unfold Build.read <;> rw [h] <;> rfl

theorem write_code (width : Width ty.bytes) :
    Build.store ty p i = (do
      Build.prepareAddress p (Build.directOffset ty p)
      Build.load .X9 i
      Build.push (writeOp (Build.directOffset ty p) ty.bytes)) := by
  rcases width with h | h | h | h <;> unfold Build.store <;> rw [h] <;> rfl

theorem produces_read (ctx : Scope g R s) (ptr : Holds g.c w p addr)
    (fit : Admissible ty raw) (read : Fetch g.c.frame w addr ty.bytes raw) :
    Produces g s w (Build.read ty p) raw := by
  intro out u built placed data pre
  have width := native_width (ty := ty) (by have := fit.1; omega)
  rw [read_code width] at built
  obtain ⟨_, a, load, rest⟩ := Build.bind_ok built
  obtain ⟨_, b, op, save⟩ := Build.bind_ok rest
  obtain rfl : push a (readOp (Build.directOffset ty p) ty.bytes) = b := (Prod.mk.inj (Except.ok.inj op)).2
  have e := (Forward.prepareAddress _ _ load).trans (Extends.push a (readOp (Build.directOffset ty p) ty.bytes))
  have before := placed.before (Forward.save _ save)
  obtain ⟨⟨_, sp, saved⟩, mem, fp, lr⟩ := pre
  apply g.image.prefix
  apply prepareAddress_exec (ty := ty) (regs := data.regs) (flags := data.status)
    rfl load before.1.init sp ptr _ data.dmem mem
  intro tmp eq
  refine read_step width before.1.last (sp ▸ g.c.alignment.2.2) fit.2 ?_ ?_
  · change Fetch _ _ (resolved _ data.regs.SP tmp) _ _
    rwa [eq]
  intro m hm
  apply Eventually.done
  let d : MachineData := ⟨{data.regs with X9 := raw, X10 := tmp}, data.status, m⟩
  have held : g.c.storage w d := ⟨hm, fp, lr⟩
  have inside : g.c.inside d := ⟨⟨w, held⟩, sp, saved⟩
  have final := save_exec save (ctx.advance e) placed inside held
  rw [pos_push] at final
  refine eventually_weaken _ _ _ _ ?_ final
  exact fun q hq => ⟨hq.1, hq.2.before e⟩

def writeWord (w : Words) (off n : Nat) (v : UInt64) := patch w off n (storeValue n v)

theorem write_range (ptr : Holds g.c w p (g.c.address off)) (val : Holds g.c w i raw)
    (width : Width ty.bytes) (aligned : off % ty.bytes = 0) (room : Fits g.c off ty.bytes)
    (built : (Build.store ty p i).run s = .ok ((), u)) (placed : Placed g u)
    (inside : g.c.inside d) (storage : g.c.storage w d) :
    Eventually g.image.step (At g.image g.origin u (fun data =>
      g.c.inside data ∧ g.c.storage (writeWord w off ty.bytes raw) data))
      (g.image.atPC (pos g.origin s) d) := by
  rw [write_code width] at built
  obtain ⟨_, a, load, rest⟩ := Build.bind_ok built
  obtain ⟨_, b, read, op⟩ := Build.bind_ok rest
  obtain rfl : push b (writeOp (Build.directOffset ty p) ty.bytes) = u := (Prod.mk.inj (Except.ok.inj op)).2
  apply g.image.lift
  apply prepareAddress_exec (ty := ty) (regs := d.regs) (flags := d.status) rfl load
    (placed.1.init.before (Forward.load _ _ read)) inside.2.1 ptr _ d.dmem storage.1
  intro tmp eq
  refine load_exec read placed.1.init inside.2.1 val ?_
  refine write_step width placed.1.last (inside.2.1 ▸ g.c.alignment.2.2) (width.fit aligned) room eq ?_
  intro m hm
  let w' := writeWord w off ty.bytes raw
  have disjoint : off/8 < g.c.capacity ∨ 8192 ≤ off/8 := by
    have := width.pos
    unfold Fits bufferStart at room
    omega
  have := g.c.space
  have fp : w' g.c.capacity = g.c.initial.regs.X29 := (patch_same (by omega)).trans storage.2.1
  have lr : w' (g.c.capacity+1) = g.c.initial.regs.X30 := (patch_same (by omega)).trans storage.2.2
  apply Eventually.done
  exact ⟨by rw [pos_push], ⟨⟨w',hm,fp,lr⟩,inside.2⟩,hm,fp,lr⟩

theorem write_exec (ptr : Holds g.c w p (g.c.sp + off.toUInt64)) (val : Holds g.c w i raw)
    (width : Width ty.bytes) (aligned : off % ty.bytes = 0) (room : off/8 < g.c.capacity)
    (built : (Build.store ty p i).run s = .ok ((), u)) (placed : Placed g u)
    (inside : g.c.inside d) (storage : g.c.storage w d) :
    Eventually g.image.step (At g.image g.origin u (fun data =>
      g.c.inside data ∧ g.c.storage (writeWord w off ty.bytes raw) data))
      (g.image.atPC (pos g.origin s) d) := by
  apply write_range (off := off) _ val width aligned (.inl (by have := width.fit aligned; omega))
    built placed inside storage
  rw [Activation.address, ite_eq_left (by have := g.c.space; unfold bufferStart; omega)]
  exact ptr

theorem produces_offset (ctx : Scope g R s) (ptr : Holds g.c w p addr)
    (idx : Holds g.c w i raw) (width : Width ty.bytes) :
    Produces g s w (Build.offset ty p i) (addr + (raw.toNat * ty.bytes).toUInt64) := by
  intro out u built placed
  let act := Build.emit (.ADD_s .X9 .X9 ⟨.X10, .ofNat ty.bytes.log2, .LSL⟩)
  refine produces_two (out := (addr + (raw.toNat * ty.bytes).toUInt64).toBitVec)
    ctx ptr idx act (Forward.emit _) ?_ built placed
  intro r flags
  refine ⟨raw.toBitVec, r.X11.toBitVec, flags, Registers.emit ?_⟩
  intro m k f w post hd next mem hm
  apply step_at hd
  have eq : raw.toBitVec <<< ty.bytes.log2 = (raw.toNat * ty.bytes).toUInt64.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have pow : 2^ty.bytes.log2 = ty.bytes := by rcases width with h|h|h|h <;> rw [h] <;> rfl
    rw [pow]
    rfl
  let regs := {r with X9 := addr, X10 := raw}
  have result : Eventually (step1 m.program.toExecutable) post (m.atPC (k+1)
      ⟨regs.setRegOrZr .X9 (regs.getRegOrZr .X9 + (regs.getRegOrZr .X10 <<< ty.bytes.log2)), flags, mem⟩) := by
    rw [Reaches.regZr, Reaches.regZr, show regs.getRegOrZr64 RegOrZr.X10.base = raw.toBitVec from rfl, eq]
    exact next mem hm
  rcases width with h|h|h|h <;> rw [h] at result ⊢ <;> exact result

end Preservation
end LeanGen.AArch64
