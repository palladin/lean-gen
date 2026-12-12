import LeanGenX64.Preservation.Forward

/-! Local execution invariants after the System V prologue. The caller frame
contains the saved registers, return address, and disjoint external storage. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation
open Kraken (WellFormedLayout)
open Kraken.Stack Std.ExtHashMap

structure Activation where
  initial : MachineData
  final : BuildState
  bound : final.size ≤ 32768
  caller : DataMem → Prop
  borrow : Borrow
  aligned : initial.regs.rsp.toBitVec.toNat % 16 = 0

namespace Activation
def capacity (c : Activation) := Build.frameBytes c.final / 8
abbrev regs (c : Activation) := c.initial.regs
abbrev sp (c : Activation) := c.regs.rsp

def frame (c : Activation) : Storage :=
  ⟨c.sp.toBitVec, c.capacity, c.caller, c.borrow, by
    have := c.bound
    simp only [capacity, Build.frameBytes, Frame.frameBytes]
    omega⟩

def storage (c : Activation) (w : Words) (d : MachineData) := c.frame.holds w d.dmem
def inside (c : Activation) (d : MachineData) : Prop :=
  (∃ w, c.storage w d) ∧ d.regs.rsp = c.sp ∧ d.regs.rbp = c.regs.rbp ∧
    d.regs.rbx = c.regs.rbx ∧ d.df = false

def start (c : Activation) (d : MachineData) : Prop :=
  (∃ w, c.storage w d) ∧ d.regs = c.regs ∧ d.df = false

variable (c : Activation)

theorem bytes : c.capacity * 8 = Build.frameBytes c.final := by
  simp only [capacity, Build.frameBytes, Frame.frameBytes]
  omega

theorem space : c.final.size ≤ c.capacity * 8 ∧ c.capacity ≤ 4096 := by
  have := c.bound
  simp only [capacity, Build.frameBytes, Frame.frameBytes]
  omega

theorem enter {m : DataMem} (h : m =⋆ Owned (Build.frameBytes c.final) c.sp.toBitVec ⋆ c.caller)
    (plain : c.borrow = .empty) : ∃ w, c.frame.holds w m := by
  rw [← c.bytes] at h
  obtain ⟨w, hw⟩ := cells_of_owned (n := c.capacity) (by have := c.space; omega) h
  refine ⟨w, ?_⟩
  change _ =⋆ cells c.sp.toBitVec w c.capacity ⋆ c.borrow.attach w c.caller
  rw [plain]
  exact hw

theorem leave {mem : DataMem} {w : Words} (hm : c.frame.holds w mem) :
    mem =⋆ Owned (Build.frameBytes c.final) c.sp.toBitVec ⋆ c.borrow.attach w c.caller := by
  rw [← c.bytes]
  exact cells_owned (w := w) (by have := c.space; omega) hm

end Activation

def word (r : Reg64s) (x : Word) : UInt64 :=
  UInt64.ofBitVec (r.get64 x.reg)

theorem word_set_self (r : Reg64s) (x : Word) :
    r.set64 x.reg (word r x).toBitVec = r := by
  cases x <;> rfl

theorem write_read (r : Reg64s) (x : Word) (v : BitVec 64) :
    word (r.set64 x.reg v) x = UInt64.ofBitVec v := by
  cases x <;> rfl

theorem write_twice (r : Reg64s) (x : Word) (v w : BitVec 64) :
    (r.set64 x.reg v).set64 x.reg w = r.set64 x.reg w := by
  cases x <;> rfl

def Reaches (p : Program) [WellFormedLayout p] (f : Storage) (post : MachineState → Prop)
    (k : Nat) (r : Reg64s) (flags : StatusFlags) (w : Words) : Prop :=
  ∀ (z : RegZmms) m, f.holds w m →
    Frame.Runs p k ⟨r,z,flags,false,m⟩ post

theorem Loaded.prefix {m : Image} {o : Origin} {s t : BuildState}
    (h : Loaded m o t) (e : s.code.toList <+: t.code.toList) : Loaded m o s := by
  obtain ⟨suffix,eq⟩ := e
  unfold Loaded at h
  rw [← eq,segment_append] at h
  exact (List.prefix_append ..).trans h

theorem Reaches.store {m : Image} {o : Origin} {s : BuildState} {x : Word} {off i : Nat}
    {r : Reg64s} {flags : StatusFlags} {f : Storage} {w : Words} {post : MachineState → Prop}
    (placed : Loaded m o (push s (.store .double x .stack off)))
    (room : i < f.count) (addr : r.rsp.toBitVec + BitVec.ofNat 64 off = wordAddr f.start i)
    (next : Reaches m.program f post (pos o (push s (.store .double x .stack off)))
      r flags (w.set i (word r x))) :
    Reaches m.program f post (pos o s) r flags w := by
  intro z data hm
  obtain ⟨tail,hd⟩ := placed.last
  change m.program.drop _ = Frame.store x.reg .rsp (.ofNat off) :: tail at hd
  apply step_at (Frame.head hd)
  have read := (cells_load_store room hm).1
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    Reg64s.get, Reg.base, Reg.offset, Width.bits, BitVec.drop, BitVec.take,
    MachineData.set, AddrExpr.interp, ConstExpr.interp!, BitVec.signed, BitVec.toAddressSize,
    Kraken.Effects.All]
  have sp : r.get64 .rsp = r.rsp.toBitVec := rfl
  change Mem.loadInt _ _ Width.W64.bytes = _ at read
  have offEq : BitVec.ofInt 64 (Int64.ofNat off).toInt = BitVec.ofNat 64 off := BitVec.ofInt_toInt
  simp only [BitVec.ofInt_add, BitVec.ofInt_toInt, Int.add_zero, offEq, sp,
    BitVec.setWidth_eq, MachineData.store, Kraken.Effects.All_require_write_access]
  rw [pos_push] at next
  simp [BitVec.extractLsb', addr, read]
  exact next z _ (Storage.write room hm _)

end LeanGen.X64.Preservation
