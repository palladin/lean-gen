import LeanGenX64.Preservation.Access
import LeanGenX64.Preservation.Iteration

/-! Execution of computed addresses, loads and stores in the generated image. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {ty : NativeType} {p i : Slot} {raw addr : UInt64} {off : Nat}
    {st : σ.denoteIn env} {w' : Words}

private theorem prepareAddress_exec {m : Image} {o : Origin} {c : Activation}
    {post : MachineState → Prop} {regs : Reg64s} {flags : StatusFlags} {disp : Option Nat}
    (choice : Build.directOffset p = disp)
    (built : (Build.prepareAddress p disp).run s = .ok ((), u)) (placed : Loaded m o u)
    (sp : regs.rsp = c.sp) (ptr : Holds c w p addr)
    (next : ∀ tmp, resolved disp regs.rsp tmp = addr →
      Reaches m.program c.frame post (pos o u) {regs with r12 := tmp} flags w) :
    Reaches m.program c.frame post (pos o s) regs flags w := by
  cases disp with
  | none => exact load_exec (x := .rhs) built placed sp ptr (next addr rfl)
  | some off =>
    obtain rfl : s = u := (Prod.mk.inj (Except.ok.inj built)).2
    apply next regs.r12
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
      Build.prepareAddress p (Build.directOffset p)
      Build.emit (readOp (Build.directOffset p) ty.bytes)
      Build.save .lhs) := by
  rcases width with h | h | h | h <;> unfold Build.read <;> rw [h] <;> rfl

theorem write_code (width : Width ty.bytes) :
    Build.store ty p i = (do
      Build.prepareAddress p (Build.directOffset p)
      Build.load .lhs i
      Build.emit (writeOp (Build.directOffset p) ty.bytes)) := by
  rcases width with h | h | h | h <;> unfold Build.store <;> rw [h] <;> rfl

theorem produces_read (ctx : Scope g R s) (ptr : Holds g.c w p addr)
    (fit : Admissible ty raw) (read : Fetch g.c.frame w addr ty.bytes raw) :
    Produces g s w (Build.read ty p) raw := by
  intro out u built placed data pre
  have width := native_width (ty := ty) (by have := fit.1; omega)
  rw [read_code width] at built
  obtain ⟨_, a, load, rest⟩ := Build.bind_ok built
  obtain ⟨_, b, op, save⟩ := Build.bind_ok rest
  obtain rfl : push a (readOp (Build.directOffset p) ty.bytes) = b := (Prod.mk.inj (Except.ok.inj op)).2
  have e := (Forward.prepareAddress _ _ load).trans (Extends.push a (readOp (Build.directOffset p) ty.bytes))
  have before := placed.before (Forward.save _ save)
  apply g.image.flatten
  apply Reaches.run _ pre.1 pre.2
  obtain ⟨_, sp, saved⟩ := pre.1
  apply prepareAddress_exec rfl load before.1.init sp ptr
  intro tmp eq
  refine read_step width before.1 fit.2 ?_ ?_
  · change Fetch _ _ (resolved _ data.regs.rsp tmp) _ _
    rwa [eq]
  intro zs m hm
  apply Eventually.done
  let d : MachineData := ⟨{data.regs with rax := raw, r12 := tmp},zs,data.status,false,m⟩
  have held : g.c.storage w d := hm
  have inside : g.c.inside d := ⟨⟨w, held⟩, sp, saved.1,saved.2.1,rfl⟩
  have final := save_exec save (ctx.advance e) placed inside held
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
  obtain rfl : push b (writeOp (Build.directOffset p) ty.bytes) = u := (Prod.mk.inj (Except.ok.inj op)).2
  apply Reaches.run _ inside storage
  apply prepareAddress_exec rfl load (placed.1.init.before (Forward.load _ _ read)) inside.2.1 ptr
  intro tmp eq
  refine load_exec read placed.1.init inside.2.1 val ?_
  refine write_step width placed.1 (width.fit aligned) room eq ?_
  intro zs m hm
  exact Eventually.done _ ⟨rfl,⟨⟨_,hm⟩,inside.2.1,inside.2.2.1,inside.2.2.2.1,rfl⟩,hm⟩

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
  let act := Build.emit (.index .lhs .lhs .rhs (sizeFor ty.bytes))
  have eq : Build.offset ty p i = applyTwo p i act := by
    unfold Build.offset applyTwo act
    rcases width with h|h|h|h <;> rw [h] <;> rfl
  rw [eq] at built
  refine produces_two (out := (addr + (raw.toNat * ty.bytes).toUInt64).toBitVec)
    ctx ptr idx act (Forward.emit _) ?_ built placed
  intro r
  refine ⟨raw.toBitVec, r.r13.toBitVec, Registers.emit ?_⟩
  intro m k id tail post z flags data hd next
  change m.program.drop k = Frame.op (.lea .rax ⟨some (.reg .rax), some ⟨.r12,
    (sizeFor ty.bytes).width⟩, .int64 0⟩) :: tail at hd
  apply step_at (Frame.head hd)
  have size : (sizeFor ty.bytes).width.bytes = ty.bytes := by
    rcases width with h|h|h|h <;> rw [h] <;> rfl
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setReg, Reg64s.set,
    Reg64s.set64, Reg64s.get64, AddrExpr.interp, ConstExpr.interp!, BitVec.signed,
    BitVec.toAddressSize, Width.bits, Kraken.Effects.All,size]
  have take (x : BitVec 64) : x.take 64 = x := by simp [BitVec.take, BitVec.extractLsb']
  simp only [take,BitVec.ofInt_add,BitVec.ofInt_mul,BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  rw [show BitVec.ofInt 64 (0 : Int64).toInt = 0#64 from rfl,BitVec.add_zero,BitVec.zeroExtend,BitVec.setWidth_eq]
  have mul : raw.toBitVec * BitVec.ofNat 64 ty.bytes = (raw.toNat * ty.bytes).toUInt64.toBitVec :=
    by rw [show (raw.toNat * ty.bytes).toUInt64.toBitVec = BitVec.ofNat 64 (raw.toNat * ty.bytes) from rfl,
          BitVec.ofNat_mul,show BitVec.ofNat 64 raw.toNat = raw.toBitVec from
            (BitVec.ofNat_toNat 64 raw.toBitVec).trans (BitVec.setWidth_eq _)]
  rw [mul]
  exact next flags

end Preservation
end LeanGen.X64
