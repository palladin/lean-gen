import LeanGenX64.SysV
import LeanGenX64.Link

/-! The fixed part of a System V frame in Kraken's instruction semantics.
The prologue saves the incoming registers above the kernel's local slots.
Every store and load below is justified by ownership of its eight bytes. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace LeanGen.X64.Frame
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Std.ExtHashMap

abbrev Cell (v : BitVec 64) (addr : BitVec 64) : DataMem → Prop :=
  Eq ((Int.toBytes 8 v.toInt).At addr)

theorem split (d : Nat) (r : BitVec 64) (R : DataMem → Prop) (fits : d + 8 ≤ 2^64) :
    Reserve (d + 8) r ⋆ R = Owned 8 (r - 8) ⋆ (Reserve d (r - 8) ⋆ R) := by
  rw [Reserve, Owned.split d 8 _ fits, sep_assoc, sep_comm_l, Reserve]
  have sub : r - BitVec.ofNat 64 (d + 8) = r - 8 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [sub, BitVec.sub_add_cancel]

variable {p : Program} [WellFormedLayout p] {k : Nat} {tail : Program}
    {d : Nat} {R : DataMem → Prop} {post : MachineState → Prop}

abbrev Runs (p : Program) [WellFormedLayout p] (k : Nat) (t : MachineData) (post : MachineState → Prop) :=
  Eventually (step1 p.toExecutable) post ⟨t, p.toExecutable.addrOf k⟩

abbrev op (i : Operation .W64) : Directive := .instr (.regular .W64 .W64 i)

omit [WellFormedLayout p] in
theorem head {inst : Directive} (h : p.drop k = inst :: tail) : p[k]? = some inst := by
  change p[k+0]? = _
  rw [← List.getElem?_drop, h]
  rfl

omit [WellFormedLayout p] in
theorem next {inst : Directive} (h : p.drop k = inst :: tail) : p.drop (k+1) = tail := by
  rw [← List.drop_drop, h]
  rfl

theorem push {reg : Reg64} {t : MachineData}
    (placed : p.drop k = op (.push (.reg (.low reg .W64))) :: tail)
    (fits : d + 8 ≤ 2^64) (mem : t.dmem =⋆ Reserve (d + 8) t.regs.rsp.toBitVec ⋆ R)
    (cont : ∀ m : DataMem, (m =⋆ Reserve d (t.regs.rsp.toBitVec - 8) ⋆
        (Cell (t.regs.get64 reg) (t.regs.rsp.toBitVec - 8) ⋆ R)) →
        Runs p (k + 1) { t with regs.rsp := t.regs.rsp - 8, dmem := m } post) :
    Runs p k t post := by
  rw [split _ _ _ fits] at mem
  obtain ⟨bs, len, data⟩ := Owned.elim mem
  have load := Mem.loadInt_sep _ _ Width.W64.bytes _ _ data len (by decide)
  have out := Mem.storeInt_sep _ 8 bs _ _ ⟨data, len⟩ (t.regs.get64 reg).toInt
  rw [sep_comm_l] at out
  apply step_at (head placed)
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    Reg64s.get, Reg.base, Reg.offset, Width.bits, BitVec.drop, BitVec.take]
  simp [BitVec.extractLsb', MachineData.store]
  have sp : t.regs.get64 .rsp - Width.W64.bytesv = t.regs.rsp.toBitVec - 8 := rfl
  change Mem.loadInt _ _ 8 = _ at load
  simp only [sp, load, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
  exact cont _ out

private theorem pop {reg : Reg64} {t : MachineData} {v r : BitVec 64}
    (placed : p.drop k = op (.pop (.reg (.low reg .W64))) :: tail)
    (fits : d + 8 ≤ 2^64) (sp : t.regs.rsp.toBitVec = r - 8)
    (mem : t.dmem =⋆ Reserve d (r - 8) ⋆ (Cell v (r - 8) ⋆ R))
    (cont : (t.dmem =⋆ Reserve (d + 8) r ⋆ R) →
        Runs p (k + 1) { t with regs := (t.regs.set64 .rsp r).set64 reg v } post) :
    Runs p k t post := by
  rw [sep_comm_l] at mem
  have load := Mem.loadInt_sep _ _ Width.W64.bytes _ _ mem (Int.toBytes_length _ _) (by decide)
  have out := Owned.intro mem (Int.toBytes_length _ _)
  rw [← split _ _ _ fits] at out
  apply step_at (head placed)
  have rsp : t.regs.get64 .rsp = r - 8 := sp
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.load, rsp, load,
    Kraken.Effects.All, Kraken.Effects.All_require_read_access, MachineData.set, MachineData.setReg,
    Reg64s.set, Width.bits, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  rw [show r - 8 + Width.W64.bytesv = r from BitVec.sub_add_cancel _ _]
  exact cont out

/-- The six preserved words are the five saved registers and the caller's
return address. The remaining memory belongs to the caller. -/
def Saved (t : MachineData) (ra : Int64) (R : DataMem → Prop) : DataMem → Prop :=
  let r := t.regs.rsp.toBitVec
  Cell t.regs.r15.toBitVec (r - 8 - 8 - 8 - 8 - 8) ⋆
    (Cell t.regs.r14.toBitVec (r - 8 - 8 - 8 - 8) ⋆
    (Cell t.regs.r13.toBitVec (r - 8 - 8 - 8) ⋆
    (Cell t.regs.r12.toBitVec (r - 8 - 8) ⋆
    (Cell t.regs.rbp.toBitVec (r - 8) ⋆ (RetCell ra r ⋆ R)))))

abbrev base (t : MachineData) := t.regs.rsp.toBitVec - 8 - 8 - 8 - 8 - 8

abbrev start (t : MachineData) (m : DataMem) : MachineData :=
  { t with regs.rsp := UInt64.ofBitVec (base t), regs.rbp := t.regs.rsp - 8, dmem := m }

private theorem setFrame {t : MachineData}
    (placed : p.drop k = op (.mov (.reg .rbp) (.reg .rsp)) :: tail)
    (cont : Runs p (k + 1) {t with regs.rbp := t.regs.rsp} post) :
    Runs p k t post := by
  apply step_at (head placed)
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    Reg64s.get, Reg.base, Reg.offset, Width.bits, BitVec.drop, BitVec.take]
  simp [BitVec.extractLsb', Kraken.Effects.All]
  exact cont

variable {ra : Int64} {t : MachineData}

/-- The fixed prologue reserves forty bytes, preserving all six register
arguments. Stack arguments, when present, are read after this sequence. -/
theorem save (placed : p.drop k = lowerStep 0 (.enter 0) ++ tail)
    (fits : d + 40 ≤ 2^64) (call : SysV.Call (d + 40) R ra t)
    (cont : ∀ m : DataMem, (m =⋆ Reserve d (base t) ⋆ Saved t ra R) →
        Runs p (k + 6) (start t m) post) :
    Runs p k t post := by
  have mem := call.2.2
  rw [sep_comm_l] at mem
  change p.drop k =
    op (.push (.reg .rbp)) :: op (.mov (.reg .rbp) (.reg .rsp)) ::
    op (.push (.reg .r12)) :: op (.push (.reg .r13)) ::
    op (.push (.reg .r14)) :: op (.push (.reg .r15)) :: tail at placed
  refine push (d := d + 32) placed fits mem ?_
  intro m hm
  have h := next (next placed)
  refine setFrame (next placed) ?_
  refine push (d := d + 24) h (by omega) hm ?_
  intro m hm
  refine push (d := d + 16) (next h) (by omega) hm ?_
  intro m hm
  refine push (d := d + 8) (next (next h)) (by omega) hm ?_
  intro m hm
  refine push (d := d) (next (next (next h))) (by omega) hm ?_
  intro m hm
  exact cont _ hm

private theorem reset {u : MachineData}
    (placed : p.drop k =
      op (.lea .rsp ⟨some (.reg .rbp), none, .int64 (-32)⟩) :: tail)
    (fp : u.regs.rbp = t.regs.rsp - 8)
    (cont : Runs p (k + 1) {u with regs.rsp := UInt64.ofBitVec (base t)} post) :
    Runs p k u post := by
  apply step_at (head placed)
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setReg, Reg64s.set,
    Reg64s.set64, Reg64s.get64, AddrExpr.interp, ConstExpr.interp!, BitVec.signed,
    BitVec.toAddressSize, Width.bits, Kraken.Effects.All]
  simp only [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.setWidth_eq, Int.add_zero]
  have sp : u.regs.rbp.toBitVec.take 64 + BitVec.ofInt 64 (-32 : Int64).toInt = base t := by
    have take (x : BitVec 64) : x.take 64 = x := by simp [BitVec.take, BitVec.extractLsb']
    rw [take, fp]
    change t.regs.rsp.toBitVec - 8 + (-32) = base t
    simp only [base, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [sp]
  exact cont

/-- After an arbitrary computation the volatile registers and flags may have
changed. The epilogue restores the caller's saved registers and stack pointer. -/
theorem restore {u : MachineData} (placed : p.drop k = lowerStep 0 .leave ++ tail)
    (fits : d + 40 ≤ 2^64) (fp : u.regs.rbp = t.regs.rsp - 8)
    (mem : u.dmem =⋆ Reserve d (base t) ⋆ Saved t ra R)
    (cont : (u.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve (d+40) t.regs.rsp.toBitVec ⋆ R)) →
      Runs p (k+6) {u with
        regs.rsp := t.regs.rsp, regs.rbp := t.regs.rbp, regs.r12 := t.regs.r12
        regs.r13 := t.regs.r13, regs.r14 := t.regs.r14, regs.r15 := t.regs.r15} post) :
    Runs p k u post := by
  change p.drop k = op (.lea .rsp ⟨some (.reg .rbp), none, .int64 (-32)⟩) ::
    op (.pop (.reg .r15)) :: op (.pop (.reg .r14)) :: op (.pop (.reg .r13)) ::
    op (.pop (.reg .r12)) :: op (.pop (.reg .rbp)) :: tail at placed
  refine reset placed fp ?_
  have h := next placed
  unfold Saved at mem
  dsimp only at mem
  refine pop (r := t.regs.rsp.toBitVec - 8 - 8 - 8 - 8) h (by omega) rfl mem ?_
  intro hm
  dsimp only [Reg64s.set64] at hm ⊢
  refine pop (r := t.regs.rsp.toBitVec - 8 - 8 - 8) (next h) (by omega) rfl hm ?_
  intro hm
  dsimp only [Reg64s.set64] at hm ⊢
  refine pop (r := t.regs.rsp.toBitVec - 8 - 8) (next (next h)) (by omega) rfl hm ?_
  intro hm
  dsimp only [Reg64s.set64] at hm ⊢
  refine pop (r := t.regs.rsp.toBitVec - 8) (next (next (next h))) (by omega) rfl hm ?_
  intro hm
  dsimp only [Reg64s.set64] at hm ⊢
  refine pop (r := t.regs.rsp.toBitVec) (next (next (next (next h)))) fits rfl hm ?_
  intro hm
  dsimp only [Reg64s.set64] at hm ⊢
  rw [sep_comm_l] at hm
  exact cont hm

/-- The epilogue plus the return moves the kernel result into rax and resumes
the caller with ownership of every reserved byte, including the return slot. -/
theorem finish {u : MachineData}
    (placed : p.drop k = lowerStep 0 .leave ++ lowerStep 0 .ret ++ tail)
    (fits : d + 40 ≤ 2^64) (fp : u.regs.rbp = t.regs.rsp - 8)
    (saved : u.regs.rbx = t.regs.rbx) (df : u.df = false)
    (mem : u.dmem =⋆ Reserve d (base t) ⋆ Saved t ra R)
    (cont : ∀ s, SysV.Ret (d+40) R ra t s → s.regs.rax = u.regs.rdi → post ⟨s,ra⟩) :
    Runs p k u post := by
  rw [List.append_assoc] at placed
  refine restore placed fits fp mem ?_
  intro hm
  have rest : p.drop (k+6) = op (.mov (.reg .rax) (.reg .rdi)) :: op .ret :: tail := by
    rw [← List.drop_drop, placed]
    rfl
  apply step_at (head rest)
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get, Reg64s.get64,
    Reg.base, Reg.offset, Width.bits, BitVec.drop, BitVec.take, Kraken.Effects.All]
  apply step_at (head (next rest))
  have load := Mem.loadInt_sep _ _ Width.W64.bytes _ _ hm (Int.toBytes_length _ _) (by decide)
  simp only [Directive.interp, Instr.interp, Operation.interp, Reg64s.get64, MachineData.load,
    load, Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  apply Eventually.done
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  refine cont _ ⟨rfl, df, ⟨saved, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩ ?_
  · exact Owned.intro hm (Int.toBytes_length _ _)
  · simp [Reg64s.set64, BitVec.extractLsb']

abbrev load (reg fromReg : Reg64) (off : Int64) :=
  op (.mov (.reg (.low reg .W64)) (.mem ⟨some (.reg fromReg), none, .int64 off⟩))

/-- Read a saved argument or local slot without disturbing memory. -/
theorem read {u : MachineData} {reg fromReg : Reg64} {off : Int64} {addr : BitVec 64} {x : UInt64}
    (placed : p.drop k = load reg fromReg off :: tail)
    (location : (u.regs.get64 fromReg) + off.toBitVec = addr)
    (mem : u.dmem =⋆ Cell x.toBitVec addr ⋆ R)
    (cont : Runs p (k + 1) {u with regs := u.regs.set64 reg x.toBitVec} post) :
    Runs p k u post := by
  apply step_at (head placed)
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    AddrExpr.interp, ConstExpr.interp!, BitVec.signed, BitVec.toAddressSize,
    Width.bits, Kraken.Effects.All]
  have take (v : BitVec 64) : v.take 64 = v := by simp [BitVec.take, BitVec.extractLsb']
  have load := Mem.loadInt_sep _ _ Width.W64.bytes _ _ mem (Int.toBytes_length _ _) (by decide)
  simp only [BitVec.ofInt_add, BitVec.ofInt_toInt, take, Int.add_zero, location,
    show BitVec.ofInt 64 off.toInt = off.toBitVec from BitVec.ofInt_toInt, BitVec.setWidth_eq,
    MachineData.load, load, Kraken.Effects.All_require_read_access, Width.bits,
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  exact cont

abbrev store (reg dest : Reg64) (off : Int64) :=
  op (.mov (.mem ⟨some (.reg dest), none, .int64 off⟩) (.reg (.low reg .W64)))

/-- Write one owned stack slot, preserving the rest of the frame. -/
theorem write {reg dest : Reg64} {off : Int64} {addr : BitVec 64}
    (placed : p.drop k = store reg dest off :: tail)
    (location : t.regs.get64 dest + off.toBitVec = addr)
    (mem : t.dmem =⋆ Owned 8 addr ⋆ R)
    (cont : ∀ m : DataMem, (m =⋆ Cell (t.regs.get64 reg) addr ⋆ R) →
      Runs p (k+1) {t with dmem := m} post) :
    Runs p k t post := by
  obtain ⟨bs,len,data⟩ := Owned.elim mem
  have found := Mem.loadInt_sep _ _ Width.W64.bytes _ _ data len (by decide)
  have out := Mem.storeInt_sep _ 8 bs _ _ ⟨data, len⟩ (t.regs.get64 reg).toInt
  apply step_at (head placed)
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    Reg64s.get, Reg.base, Reg.offset, Width.bits, BitVec.drop, BitVec.take,
    MachineData.set, AddrExpr.interp, ConstExpr.interp!, BitVec.signed, BitVec.toAddressSize,
    Kraken.Effects.All]
  simp [BitVec.extractLsb', BitVec.ofInt_add, BitVec.ofInt_toInt, location,
    show BitVec.ofInt 64 off.toInt = off.toBitVec from BitVec.ofInt_toInt,
    MachineData.store, found, Kraken.Effects.All_require_write_access]
  exact cont _ out

/-- System V storage for argument words seven and eight. The stack slots
belong to the caller, immediately above the return address. -/
def Arguments (n : Nat) (t : MachineData) (x y : UInt64) (R : DataMem → Prop) : DataMem → Prop :=
  let r := t.regs.rsp.toBitVec
  if 8 ≤ n then Cell x.toBitVec (r + 8) ⋆ (Cell y.toBitVec (r + 16) ⋆ R)
  else if 7 ≤ n then Cell x.toBitVec (r + 8) ⋆ R
  else R

def incoming (n : Nat) (t : MachineData) (x y : UInt64) (m : DataMem) : MachineData :=
  let s := start t m
  if 8 ≤ n then {s with regs.r10 := x, regs.r11 := y}
  else if 7 ≤ n then {s with regs.r10 := x}
  else s

private theorem pull (q : DataMem → Prop) :
    Reserve d (base t) ⋆ Saved t ra (q ⋆ R) =
      q ⋆ (Reserve d (base t) ⋆ Saved t ra R) := by
  unfold Saved
  dsimp only
  simp only [← sep_assoc]
  rw [sep_assoc _ q R, sep_comm_l]
  simp only [← sep_assoc]

/-- Every generated entry exposes the arguments in their assigned registers
without consuming any of the caller's stack argument slots. -/
theorem enter {n : Nat} {x y : UInt64} {i : Nat}
    (placed : p.drop k = lowerStep i (.enter n) ++ tail)
    (fits : d + 40 ≤ 2^64) (call : SysV.Call (d+40) (Arguments n t x y R) ra t)
    (cont : ∀ m : DataMem, (m =⋆ Reserve d (base t) ⋆ Saved t ra (Arguments n t x y R)) →
      Runs p (k + (lowerStep i (.enter n)).length) (incoming n t x y m) post) :
    Runs p k t post := by
  let a := load .r10 .rbp 16
  let b := load .r11 .rbp 24
  let loads := (if 7 ≤ n then [a] else []) ++ (if 8 ≤ n then [b] else [])
  have form : lowerStep i (.enter n) = lowerStep 0 (.enter 0) ++ loads := by
    change (lowerStep 0 (.enter 0) ++ (if 7 ≤ n then [a] else [])) ++
      (if 8 ≤ n then [b] else []) = _
    rw [List.append_assoc]
  rw [form, List.append_assoc] at placed
  rw [form, List.length_append, ← Nat.add_assoc] at cont
  refine save placed fits call ?_
  intro m mem
  have rest : p.drop (k+6) = loads ++ tail := by
    rw [← List.drop_drop, placed]
    rfl
  have off7 : (t.regs.rsp - 8).toBitVec + (16 : Int64).toBitVec = t.regs.rsp.toBitVec + 8 := by
    change t.regs.rsp.toBitVec - 8 + 16 = _
    bv_omega
  have off8 : (t.regs.rsp - 8).toBitVec + (24 : Int64).toBitVec = t.regs.rsp.toBitVec + 16 := by
    change t.regs.rsp.toBitVec - 8 + 24 = _
    bv_omega
  specialize cont _ mem
  by_cases eight : 8 ≤ n
  · have seven : 7 ≤ n := by omega
    simp only [Arguments, ite_eq_left eight, pull] at mem
    simp only [loads, ite_eq_left seven, ite_eq_left eight, incoming] at cont rest
    refine read rest off7 mem ?_
    rw [sep_comm_l] at mem
    exact read (next (show p.drop (k + 6) = a :: b :: tail from rest)) off8 mem cont
  by_cases seven : 7 ≤ n
  · simp only [Arguments, ite_eq_right eight, ite_eq_left seven, pull] at mem
    simp only [loads, ite_eq_left seven, ite_eq_right eight, incoming] at cont rest
    exact read rest off7 mem cont
  · simp only [loads, ite_eq_right seven, ite_eq_right eight, incoming] at cont
    exact cont

/-- Allocation in the prologue is one LEA, independent of how many slots the
body uses. The zero-byte case emits no instruction. -/
def allocation (bytes : Nat) : Program :=
  if bytes = 0 then [] else lowerStep 0 (.offset .stack .stack (-Int.ofNat bytes))

theorem allocate {bytes : Nat} (placed : p.drop k = allocation bytes ++ tail)
    (cont : Runs p (k + (allocation bytes).length)
      {t with regs.rsp := t.regs.rsp - bytes.toUInt64} post) :
    Runs p k t post := by
  by_cases zero : bytes = 0
  · subst bytes
    simpa [allocation] using cont
  simp only [allocation, ite_eq_right zero] at placed cont
  change p.drop k = op (.lea .rsp ⟨some (.reg .rsp), none, .int64 (.ofInt (-Int.ofNat bytes))⟩) ::
    tail at placed
  apply step_at (head placed)
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setReg, Reg64s.set,
    Reg64s.set64, Reg64s.get64, AddrExpr.interp, ConstExpr.interp!, BitVec.signed,
    BitVec.toAddressSize, Width.bits, Kraken.Effects.All]
  have take (v : BitVec 64) : v.take 64 = v := by simp [BitVec.take, BitVec.extractLsb']
  have off : BitVec.ofInt 64 (Int64.ofInt (-Int.ofNat bytes)).toInt = -bytes.toUInt64.toBitVec := by
    change BitVec.ofInt 64 (BitVec.ofInt 64 (-Int.ofNat bytes)).toInt = _
    rw [BitVec.ofInt_toInt, BitVec.ofInt_neg]
    rfl
  simp only [BitVec.ofInt_add, BitVec.ofInt_toInt, take, Int.add_zero, off, BitVec.setWidth_eq,
    ← BitVec.sub_eq_add_neg]
  exact cont

end LeanGen.X64.Frame
