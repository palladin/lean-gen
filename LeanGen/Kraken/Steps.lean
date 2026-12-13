import LeanGen.Kraken.Words
import LeanGen.Kraken.Build

/-! Continuation rules for the instructions emitted by the word backend.
Every rule discharges an instruction in the actual Kraken program with
`step_at`. Branches resolve labels using the caller's layout. -/

set_option autoImplicit false
namespace LeanGen.AArch64
open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-- The first 8192 logical words are reserved for the stack (at most
4096 slots and a saved register pair). Higher indices describe the
caller-owned bytes, independent of their actual machine address. -/
abbrev bufferStart : Nat := 65536

def Words.bytes (w : Words) (off n : Nat) : List UInt8 :=
  List.ofFn fun i : Fin n =>
    ((w ((off+i.val)/8)).toBytes)[(off+i.val)%8]'(by rw [UInt64.toBytes_length]; omega)

structure Borrow where
  ptr : UInt64
  size : Nat
  fits : size ≤ 2^64

def Borrow.empty : Borrow := ⟨0, 0, Nat.zero_le _⟩

def Borrow.part (b : Borrow) (w : Words) :=
  Eq ((Words.bytes w bufferStart b.size).At b.ptr.toBitVec)

def Borrow.attach (b : Borrow) (w : Words) (rest : DataMem → Prop) : DataMem → Prop :=
  if b.size = 0 then rest else b.part w ⋆ rest

theorem Borrow.separate (b : Borrow) (w : Words) (rest : DataMem → Prop) :
    b.attach w rest = b.part w ⋆ rest := by
  unfold attach
  split
  · rename_i h
    rw [part, h]
    have emptyPart : Eq ((Words.bytes w bufferStart 0).At b.ptr.toBitVec) = (emp : DataMem → Prop) := by
      funext m
      exact propext eq_comm
    rw [emptyPart, emp_sep]
  · rfl

theorem Borrow.kept (b : Borrow) {w v : Words} (h : ∀ i, 8192 ≤ i → v i = w i) :
    b.part v = b.part w := by
  unfold part Words.bytes
  congr 3
  funext i
  simp only [h _ (by unfold bufferStart; omega : 8192 ≤ (bufferStart + i.val) / 8)]

structure Frame where
  start : BitVec 64
  count : Nat
  caller : DataMem → Prop
  borrow : Borrow
  bounded : count ≤ 8192

def Frame.holds (f : Frame) (w : Words) (m : DataMem) :=
  m =⋆ cells f.start w f.count ⋆ f.borrow.attach w f.caller

theorem Frame.write {f : Frame} {w : Words} {m : DataMem} {i : Nat} (hi : i < f.count)
    (h : f.holds w m) (x : UInt64) :
    f.holds (w.set i x) (Mem.storeInt m (wordAddr f.start i) 8 x.toBitVec.toInt) := by
  have preserve := f.borrow.kept (w := w) (v := w.set i x)
    (fun j hj => ite_eq_right (by have := f.bounded; omega))
  unfold holds
  rw [Borrow.separate, preserve, ← Borrow.separate]
  exact (cells_load_store hi h).2 x

/-- All byte memories satisfying this stack view must reach the postcondition. -/
def Reaches (p : Program) [WellFormedLayout p] (f : Frame) (post : MachineState → Prop)
    (k : Nat) (r : Reg64s) (flags : StatusFlags) (w : Words) : Prop :=
  ∀ m, f.holds w m →
    Eventually (step1 p.toExecutable) post ⟨⟨r, flags, m⟩, p.toExecutable.addrOf k⟩

def wordAddr32 (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 (i * 4)

namespace Reaches
variable {p : Program} [WellFormedLayout p] {f : Frame} {post : MachineState → Prop}
  {k : Nat} {r : Reg64s} {flags : StatusFlags} {w : Words}

theorem regSp (a : RegOrSp .W64) :
    r.getRegOrSp a = r.getRegOrSp64 a.base := by
  simp [Reg64s.getRegOrSp, BitVec.take]

theorem regZr (a : RegOrZr .W64) :
    r.getRegOrZr a = r.getRegOrZr64 a.base := by
  simp [Reg64s.getRegOrZr, BitVec.take]

theorem label {name : String} (hd : p[k]? = some (.label name))
    (h : Reaches p f post (k+1) r flags w) : Reaches p f post k r flags w := by
  intro m hm
  exact step_at hd (h m hm)

theorem add (d a : RegOrSp .W64) (n : Nat)
    (hd : p[k]? = some (instr (.ADD_e d a (Int64.ofNat n))))
    (h : Reaches p f post (k+1) (r.setRegOrSp d (r.getRegOrSp64 a.base + BitVec.ofNat 64 n)) flags w) :
    Reaches p f post k r flags w := by
  rw [← regSp] at h
  intro m hm
  apply step_at hd
  simpa only [instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrSp,
    Int64.toInt, BitVec.ofInt_toInt, Int64.toBitVec_ofNat'] using h m hm

theorem sub (d a : RegOrSp .W64) (n : Nat)
    (hd : p[k]? = some (instr (.SUB_e d a (Int64.ofNat n))))
    (h : Reaches p f post (k+1) (r.setRegOrSp d (r.getRegOrSp64 a.base - BitVec.ofNat 64 n)) flags w) :
    Reaches p f post k r flags w := by
  rw [← regSp] at h
  intro m hm
  apply step_at hd
  simpa only [instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrSp,
    Int64.toInt, BitVec.ofInt_toInt, Int64.toBitVec_ofNat'] using h m hm

theorem zero (d : RegOrZr .W64)
    (hd : p[k]? = some (instr (.MOVZ d 0 .LSL0)))
    (h : Reaches p f post (k+1) (r.setRegOrZr d 0) flags w) :
    Reaches p f post k r flags w := by
  intro m hm
  apply step_at hd
  simp only [instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.interp!, MachineData.setRegOrZr]
  rw [show (BitVec.ofInt RegWidth.W64.bits (Int64.toInt 0) &&& 65535#RegWidth.W64.bits)
    <<< (MovShift.LSL0 (w := .W64)).toNat = 0#64 by decide]
  exact h m hm

theorem mul (d a b : RegOrZr .W64)
    (hd : p[k]? = some (instr (.MADD d a b .XZR)))
    (h : Reaches p f post (k+1) (r.setRegOrZr d (r.getRegOrZr64 a.base * r.getRegOrZr64 b.base)) flags w) :
    Reaches p f post k r flags w := by
  rw [← regZr, ← regZr] at h
  intro m hm
  apply step_at hd
  change Eventually (step1 p.toExecutable) post ⟨⟨r.setRegOrZr d (r.getRegOrZr a * r.getRegOrZr b + 0#64), flags, m⟩, p.toExecutable.addrOf (k+1)⟩
  rw [BitVec.add_zero]
  exact h m hm

theorem plus (d a b : RegOrZr .W64)
    (hd : p[k]? = some (instr (.ADD_s d a ⟨b, 0, .LSL⟩)))
    (h : Reaches p f post (k+1) (r.setRegOrZr d (r.getRegOrZr64 a.base + r.getRegOrZr64 b.base)) flags w) :
    Reaches p f post k r flags w := by
  rw [← regZr, ← regZr] at h
  intro m hm
  apply step_at hd
  change Eventually (step1 p.toExecutable) post ⟨⟨r.setRegOrZr d (r.getRegOrZr a + (r.getRegOrZr b <<< 0)), flags, m⟩, p.toExecutable.addrOf (k+1)⟩
  rw [BitVec.shiftLeft_zero]
  exact h m hm

theorem scaled (d a b : RegOrZr .W64)
    (hd : p[k]? = some (instr (.ADD_s d a ⟨b, 3, .LSL⟩)))
    (h : Reaches p f post (k+1)
      (r.setRegOrZr d (wordAddr (r.getRegOrZr64 a.base) (r.getRegOrZr64 b.base).toNat)) flags w) :
    Reaches p f post k r flags w := by
  rw [← regZr, ← regZr] at h
  intro m hm
  apply step_at hd
  change Eventually (step1 p.toExecutable) post ⟨⟨r.setRegOrZr d (r.getRegOrZr a + (r.getRegOrZr b <<< 3)), flags, m⟩, p.toExecutable.addrOf (k+1)⟩
  rw [show (r.getRegOrZr b <<< 3) = BitVec.ofNat 64 ((r.getRegOrZr b).toNat * 8) by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]]
  exact h m hm

theorem scaled32 (d a b : RegOrZr .W64)
    (hd : p[k]? = some (instr (.ADD_s d a ⟨b, 2, .LSL⟩)))
    (h : Reaches p f post (k+1)
      (r.setRegOrZr d (wordAddr32 (r.getRegOrZr64 a.base) (r.getRegOrZr64 b.base).toNat)) flags w) :
    Reaches p f post k r flags w := by
  rw [← regZr, ← regZr] at h
  intro m hm
  apply step_at hd
  change Eventually (step1 p.toExecutable) post ⟨⟨r.setRegOrZr d (r.getRegOrZr a + (r.getRegOrZr b <<< 2)), flags, m⟩, p.toExecutable.addrOf (k+1)⟩
  rw [show (r.getRegOrZr b <<< 2) = BitVec.ofNat 64 ((r.getRegOrZr b).toNat * 4) by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]]
  exact h m hm

theorem jump (name : String) (j : Nat)
    (hd : p[k]? = some (instr (.B (.label name))))
    (hj : p.findIdx? (·.isLabel name) = some j)
    (h : Reaches p f post j r flags w) : Reaches p f post k r flags w := by
  intro m hm
  apply step_at hd
  letI := p.toExecutable.labels
  change Eventually (step1 p.toExecutable) post ⟨⟨r, flags, m⟩, Kraken.label! name⟩
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf hj)]
  exact h m hm

theorem branch (name : String) (j : Nat)
    (hd : p[k]? = some (instr (.B_cond .CS (.label name))))
    (hj : p.findIdx? (·.isLabel name) = some j)
    (h : Reaches p f post (if flags.c then j else k+1) r flags w) :
    Reaches p f post k r flags w := by
  intro m hm
  apply step_at hd
  letI := p.toExecutable.labels
  have lab := Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf hj)
  cases hc : flags.c <;> simp only [instr, Directive.interp, Instr.interp, Operation.interp,
    CondCode.interp, hc, Bool.false_eq_true, ↓reduceIte, ConstExpr.evalBranchTarget, ConstExpr.interp!,
    lab, Kraken.Effects.All] at h ⊢ <;> exact h m hm

private theorem carry (x y : BitVec 64) :
    (StatusFlags.subs (x - y) x y).c = decide (y.toNat ≤ x.toNat) := by
  simp only [StatusFlags.subs, StatusFlags.from_result, BitVec.unsigned,
    BitVec.toNat_sub]
  have := x.isLt
  have := y.isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  omega

theorem compare (a b : RegOrZr .W64)
    (hd : p[k]? = some (instr (.SUBS_s .XZR a ⟨b, 0, .LSL⟩)))
    (h : ∀ t : StatusFlags, t.c = decide ((r.getRegOrZr64 b.base).toNat ≤ (r.getRegOrZr64 a.base).toNat) →
      Reaches p f post (k+1) r t w) : Reaches p f post k r flags w := by
  rw [← regZr, ← regZr] at h
  intro m hm
  apply step_at hd
  simp only [instr, Directive.interp, Instr.interp, Operation.interp,
    MachineData.setRegOrZr, ShiftRegExpr.interp, Kraken.Effects.All,
    show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero]
  exact h _ (carry _ _) m hm

theorem ret (ra : Int64)
    (hd : p[k]? = some (instr (.RET .X30))) (hr : r.X30.toBitVec = ra.toBitVec)
    (h : ∀ m, f.holds w m → post ⟨⟨r, flags, m⟩, ra⟩) :
    Reaches p f post k r flags w := by
  intro m hm
  apply step_at hd
  change Eventually (step1 p.toExecutable) post ⟨⟨r, flags, m⟩, Int64.ofInt (r.getRegOrZr .X30).toInt⟩
  rw [regZr]
  change Eventually (step1 p.toExecutable) post ⟨⟨r, flags, m⟩, Int64.ofInt r.X30.toBitVec.toInt⟩
  rw [hr, show Int64.ofInt ra.toBitVec.toInt = ra from Int64.ofInt_toInt ra]
  exact .done _ (h m hm)

def Aligned (r : Reg64s) (a : RegOrSp .W64) : Prop :=
  a = .SP → r.SP.toBitVec % 16#64 = 0#64

theorem aligned_sp (ha : r.SP.toBitVec % 16#64 = 0#64) : Aligned r .SP := fun _ => ha

theorem aligned {a : AddrExpr} {s : MachineData} {k : Unit → Effects}
    (ha : Aligned s.regs a.base) : a.checkSPAlignment s k = k () := by
  obtain ⟨⟨(_|_), _⟩, off⟩ := a
  · rfl
  · have := ha rfl
    simp [AddrExpr.checkSPAlignment, regSp, RegOrSp.SP, RegOrSp.base,
      Reg64s.getRegOrSp64, this]

theorem eval_mem [Kraken.Labels] (a : RegOrSp .W64) (off : Nat)
    (s : MachineData) (range : Std.Rco Int64) :
    (mem a off).eval s range = (s.regs.getRegOrSp64 a.base + BitVec.ofNat 64 off, s) := by
  simp only [mem, AddrExpr.eval, ConstExpr.interp!, regSp, BitVec.signed,
    BitVec.ofInt_add, BitVec.ofInt_toInt, Int64.toInt, Int64.toBitVec_ofNat']

theorem load (d : RegOrZr .W64) (a : RegOrSp .W64) (off : Nat) (v : UInt64)
    (hd : p[k]? = some (instr (.LDR d (.addr (mem a off)))))
    (ha : Aligned r a)
    (hv : ∀ m, f.holds w m →
      Mem.loadInt m (r.getRegOrSp64 a.base + BitVec.ofNat 64 off) 8 = some (Int.ofBytes v.toBytes))
    (h : Reaches p f post (k+1) (r.setRegOrZr d v.toBitVec) flags w) :
    Reaches p f post k r flags w := by
  intro m hm
  apply step_at hd
  simp only [instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrOrLit.interpLoad, AddrExpr.interpLoad]
  rw [aligned (a := mem a off) ha]
  simp only [eval_mem, MachineData.load, Kraken.Effects.All_require_read_access,
    show (RegWidth.W64 : MemWidth).bytes = 8 from rfl, hv m hm,
    MachineData.setRegOrZr, Kraken.Effects.All]
  have hvb : BitVec.ofInt 64 (Int.ofBytes v.toBytes) = v.toBitVec :=
    congrArg UInt64.toBitVec (UInt64.ofBytes_toBytes v)
  change Eventually (step1 p.toExecutable) post
    ⟨⟨r.setRegOrZr d (BitVec.ofInt 64 (Int.ofBytes v.toBytes)), flags, m⟩, p.toExecutable.addrOf (k+1)⟩
  rw [hvb]
  exact h m hm

/-- A write to W9 also clears the upper half of X9. -/
theorem mul32
    (hd : p[k]? = some (.instr ⟨.W32, .MADD .W9 .W9 .W10 .WZR⟩))
    (h : Reaches p f post (k+1)
      (r.setRegOrZr .X9 (r.X9.toUInt32 * r.X10.toUInt32).toUInt64.toBitVec) flags w) :
    Reaches p f post k r flags w := by
  intro m hm
  apply step_at hd
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    show r.getRegOrZr .WZR = 0#32 from rfl, BitVec.add_zero, MachineData.setRegOrZr]
  exact h m hm

/-- Truncate a result computed in a 64-bit register to 32 bits. -/
theorem narrow32
    (hd : p[k]? = some (instr (.UBFM .X9 .X9 0 31)))
    (h : Reaches p f post (k+1)
      (r.setRegOrZr .X9 r.X9.toUInt32.toUInt64.toBitVec) flags w) :
    Reaches p f post k r flags w := by
  intro m hm
  apply step_at hd
  have mask : evalUBFM (r.getRegOrZr .X9) 0 31 = r.X9.toUInt32.toUInt64.toBitVec := by
    rw [regZr]
    change (((r.X9.toBitVec >>> 0).take 32).zeroExtend 64) = _
    rw [BitVec.ushiftRight_zero]
    rfl
  simp only [instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, mask]
  exact h m hm

theorem load32 (v : UInt32)
    (hd : p[k]? = some (.instr ⟨.W32, .LDR .W9 (.addr (mem .X10))⟩))
    (hv : ∀ m, f.holds w m →
      Mem.loadInt m r.X10.toBitVec 4 = some (Int.ofBytes v.toBytes))
    (h : Reaches p f post (k+1) (r.setRegOrZr .X9 v.toUInt64.toBitVec) flags w) :
    Reaches p f post k r flags w := by
  intro m hm
  apply step_at hd
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrOrLit.interpLoad, AddrExpr.interpLoad]
  rw [aligned (a := mem .X10) (fun h => nomatch h)]
  simp only [eval_mem, MachineData.load, Kraken.Effects.All_require_read_access,
    show r.getRegOrSp64 RegOrSp.X10.base + BitVec.ofNat 64 0 = r.X10.toBitVec from
      BitVec.add_zero _,
    show (RegWidth.W32 : MemWidth).bytes = 4 from rfl, hv m hm,
    MachineData.setRegOrZr, Kraken.Effects.All]
  have hvb : BitVec.ofInt 32 (Int.ofBytes v.toBytes) = v.toBitVec :=
    congrArg UInt32.toBitVec (UInt32.ofBytes_toBytes v)
  change Eventually (step1 p.toExecutable) post
    ⟨⟨r.setRegOrZr .W9 (BitVec.ofInt 32 (Int.ofBytes v.toBytes)), flags, m⟩, p.toExecutable.addrOf (k+1)⟩
  rw [hvb]
  exact h m hm

/-- A store to the caller's array changes its memory predicate. -/
theorem store32 (g : Frame) (old : UInt32)
    (hd : p[k]? = some (.instr ⟨.W32, .STR .W9 (mem .X10)⟩))
    (write : ∀ m, f.holds w m →
      Mem.loadInt m r.X10.toBitVec 4 = some (Int.ofBytes old.toBytes) ∧
      g.holds w (Mem.storeInt m r.X10.toBitVec 4 r.X9.toUInt32.toBitVec.toInt))
    (h : Reaches p g post (k+1) r flags w) :
    Reaches p f post k r flags w := by
  intro m hm
  apply step_at hd
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.interpStore]
  rw [aligned (a := mem .X10) (fun h => nomatch h)]
  simp only [eval_mem, MachineData.store, Kraken.Effects.All_require_write_access,
    show r.getRegOrSp64 RegOrSp.X10.base + BitVec.ofNat 64 0 = r.X10.toBitVec from
      BitVec.add_zero _,
    show (RegWidth.W32 : MemWidth).bytes = 4 from rfl, (write m hm).1,
    Kraken.Effects.All]
  exact h _ (write m hm).2

theorem ldr (d : RegOrZr .W64) (a : RegOrSp .W64) (off i : Nat)
    (hd : p[k]? = some (instr (.LDR d (.addr (mem a off)))))
    (ha : Aligned r a) (hi : i < f.count)
    (addr : r.getRegOrSp64 a.base + BitVec.ofNat 64 off = wordAddr f.start i)
    (h : Reaches p f post (k+1) (r.setRegOrZr d (w i).toBitVec) flags w) :
    Reaches p f post k r flags w := by
  apply load d a off (w i) hd ha _ h
  intro m hm
  rw [addr]
  exact (cells_load_store hi hm).1

theorem str (d : RegOrZr .W64) (a : RegOrSp .W64) (off i : Nat)
    (hd : p[k]? = some (instr (.STR d (mem a off))))
    (ha : Aligned r a) (hi : i < f.count)
    (addr : r.getRegOrSp64 a.base + BitVec.ofNat 64 off = wordAddr f.start i)
    (h : Reaches p f post (k+1) r flags (w.set i (.ofBitVec (r.getRegOrZr64 d.base)))) :
    Reaches p f post k r flags w := by
  intro m hm
  apply step_at hd
  simp only [instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.interpStore]
  rw [aligned (a := mem a off) ha]
  have hp := cells_load_store hi hm
  simp only [eval_mem, addr, regZr, MachineData.store, Kraken.Effects.All_require_write_access,
    show (RegWidth.W64 : MemWidth).bytes = 8 from rfl, hp.1, Kraken.Effects.All]
  exact h _ (Frame.write hi hm _)

/-- The prologue's pre-indexed store saves FP and LR in two adjacent slots. -/
theorem push (i : Nat)
    (hd : p[k]? = some (instr (.STP .X29 .X30 ⟨.SP, .imm ⟨.int64 (-16), some .Pre⟩⟩)))
    (ha : Aligned r .SP) (hi : i+1 < f.count)
    (addr : r.SP.toBitVec - 16#64 = wordAddr f.start i)
    (h : Reaches p f post (k+1) {r with SP := r.SP - 16} flags
      ((w.set i r.X29).set (i+1) r.X30)) :
    Reaches p f post k r flags w := by
  intro m hm
  have hp := cells_load_store (Nat.lt_of_succ_lt hi) hm
  have hq := cells_load_store hi (hp.2 r.X29)
  have addr' : wordAddr f.start i + 8#64 = wordAddr f.start (i+1) := by
    simp [wordAddr, Nat.succ_mul, BitVec.ofNat_add, BitVec.add_assoc]
  apply step_at hd
  simp only [instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp]
  rw [aligned (a := ⟨.SP, .imm ⟨.int64 (-16), some .Pre⟩⟩) ha]
  simp only [AddrExpr.eval, ConstExpr.interp!, regSp, regZr, BitVec.signed,
    BitVec.ofInt_add, BitVec.ofInt_toInt, Int64.toInt, Int64.toBitVec_neg,
    RegOrSp.SP, RegOrSp.base, Reg64s.getRegOrSp64,
    show (Int64.toBitVec 16) = 16#64 by decide, ← BitVec.sub_eq_add_neg,
    MachineData.store, Kraken.Effects.All_require_write_access,
    show (RegWidth.W64 : MemWidth).bytes = 8 from rfl, show RegWidth.W64.bytesv (n := 64) = 8#64 from rfl,
    show r.getRegOrZr64 RegOrZr.X29.base = r.X29.toBitVec from rfl,
    show r.getRegOrZr64 RegOrZr.X30.base = r.X30.toBitVec from rfl,
    addr, addr', hp.1, hq.1, Kraken.Effects.All]
  have sp : r.setRegOrSp .SP (wordAddr f.start i) = {r with SP := r.SP - 16} := by
    rw [← addr]; rfl
  rw [sp]
  exact h _ (Frame.write hi (Frame.write (Nat.lt_of_succ_lt hi) hm _) _)

theorem pop (i : Nat)
    (hd : p[k]? = some (instr (.LDP .X29 .X30 ⟨.SP, .imm ⟨16, some .Post⟩⟩)))
    (ha : Aligned r .SP) (hi : i+1 < f.count)
    (addr : r.SP.toBitVec = wordAddr f.start i)
    (h : Reaches p f post (k+1) {r with X29 := w i, X30 := w (i+1), SP := r.SP + 16} flags w) :
    Reaches p f post k r flags w := by
  intro m hm
  have hp := (cells_load_store (Nat.lt_of_succ_lt hi) hm).1
  have hq := (cells_load_store hi hm).1
  have addr' : wordAddr f.start i + 8#64 = wordAddr f.start (i+1) := by
    simp [wordAddr, Nat.succ_mul, BitVec.ofNat_add, BitVec.add_assoc]
  have dec (v : UInt64) : BitVec.ofInt 64 (Int.ofBytes v.toBytes) = v.toBitVec :=
    congrArg UInt64.toBitVec (UInt64.ofBytes_toBytes v)
  apply step_at hd
  simp only [instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp]
  rw [aligned (a := ⟨.SP, .imm ⟨16, some .Post⟩⟩) ha]
  simp only [AddrExpr.eval, ConstExpr.interp!, regSp, BitVec.signed,
    BitVec.ofInt_add, BitVec.ofInt_toInt, Int64.toInt, RegOrSp.SP, RegOrSp.base,
    Reg64s.getRegOrSp64, show (Int64.toBitVec 16) = 16#64 by decide,
    MachineData.load, Kraken.Effects.All_require_read_access,
    show (RegWidth.W64 : MemWidth).bytes = 8 from rfl, show RegWidth.W64.bytesv (n := 64) = 8#64 from rfl,
    addr, addr', hp, hq, MachineData.setRegOrZr, Kraken.Effects.All, dec]
  rw [← addr]
  exact h m hm

end Reaches
end LeanGen.AArch64
