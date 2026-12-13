import LeanGen.Kraken.Preservation.Buffer
import LeanGen.Kraken.Preservation.Integer

/-! Kraken instruction semantics for all supported memory widths. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {m : Image} {k : Nat} {r : Reg64s} {flags : StatusFlags} {f : Frame}
    {post : MachineState → Prop} {n off : Nat} {v : UInt64}

def Width (n : Nat) := n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8

theorem Width.pos (h : Width n) : 0 < n := by unfold Width at h; omega
theorem Width.bound (h : Width n) : 8*n ≤ 64 := by unfold Width at h; omega
theorem Width.fit (h : Width n) (eq : off % n = 0) : off % 8 + n ≤ 8 := by
  rcases h with rfl | rfl | rfl | rfl <;> omega

theorem native_width {ty : NativeType} (h : 0 < ty.bytes) : Width ty.bytes := by
  cases ty with
  | scalar k =>
    cases k with
    | int i => cases i <;> unfold Width <;> decide
    | _ => unfold Width; decide
  | unit => contradiction
  | _ => unfold Width; decide

theorem storeValue_bytes (n : Nat) (v : UInt64) :
    Int.toBytes n (storeValue n v) = Int.toBytes n v.toNat := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod n (↑v.toNat : Int)]
  unfold storeValue Int.take
  rw [BitVec.toInt_setWidth, show (2 : Int)^(8*n) = ↑((2 : Nat)^(8*n)) by simp, Int.bmod_emod]
  rfl

theorem load_value (n : Nat) (v : UInt64) :
    BitVec.ofInt (8*n) (Int.ofBytes (Int.toBytes n (storeValue n v))) = v.toBitVec.setWidth (8*n) :=
  BitVec.ofInt_ofBytes_toBytes _ _ rfl _

theorem widen32 {l : Nat} (le : l ≤ 32) (fit : v.toNat < 2 ^ l) :
    ((v.toBitVec.setWidth l).setWidth 32).setWidth 64 = v.toBitVec := by
  have fit' : v.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) le)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  change ((v.toNat % 2^l) % 2^32) % 2^64 = v.toNat
  rw [Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt fit', Nat.mod_eq_of_lt v.toNat_lt_size]

/-- A direct displacement uses the stack pointer. Otherwise the address register
already contains the complete address. -/
def resolved (disp : Option Nat) (sp tmp : UInt64) : UInt64 :=
  match disp with
  | none => tmp
  | some off => sp + off.toUInt64

theorem resolved_eq (disp : Option Nat) (r : Reg64s) :
    r.getRegOrSp64 (Build.addressBase disp).base + BitVec.ofNat 64 (disp.getD 0) =
      (resolved disp r.SP r.X10).toBitVec := by
  cases disp with
  | none => exact BitVec.add_zero _
  | some off => rfl

variable {disp : Option Nat}

def readOp (disp : Option Nat) : Nat → Directive
  | 1 => .instr ⟨.W32, .LDRB .W9 (mem (Build.addressBase disp) (disp.getD 0))⟩
  | 2 => .instr ⟨.W32, .LDRH .W9 (mem (Build.addressBase disp) (disp.getD 0))⟩
  | 4 => .instr ⟨.W32, .LDR .W9 (.addr (mem (Build.addressBase disp) (disp.getD 0)))⟩
  | _ => instr (.LDR .X9 (.addr (mem (Build.addressBase disp) (disp.getD 0))))

def writeOp (disp : Option Nat) : Nat → Directive
  | 1 => .instr ⟨.W32, .STRB .W9 (mem (Build.addressBase disp) (disp.getD 0))⟩
  | 2 => .instr ⟨.W32, .STRH .W9 (mem (Build.addressBase disp) (disp.getD 0))⟩
  | 4 => .instr ⟨.W32, .STR .W9 (mem (Build.addressBase disp) (disp.getD 0))⟩
  | _ => instr (.STR .X9 (mem (Build.addressBase disp) (disp.getD 0)))

def Fetch (f : Frame) (w : Words) (addr : UInt64) (n : Nat) (v : UInt64) : Prop :=
  ∀ m, f.holds w m →
    Mem.loadInt m addr.toBitVec n = some (Int.ofBytes (Int.toBytes n (storeValue n v)))

theorem read_step (width : Width n) (hd : m.program[k]? = some (readOp disp n))
    (aligned : r.SP.toBitVec % 16#64 = 0#64)
    (fit : v.toNat < 2 ^ (n*8)) (read : Fetch f w (resolved disp r.SP r.X10) n v)
    (h : Reaches m.program f post (k+1) {r with X9 := v} flags w) :
    Reaches m.program f post k r flags w := by
  intro mem' hm
  have hv := read mem' hm
  have bits := load_value n v
  rcases width with rfl | rfl | rfl | rfl
  all_goals
    apply step_at hd
    simp only [readOp, instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      AddrOrLit.interpLoad, AddrExpr.interpLoad]
    rw [Reaches.aligned (a := mem (Build.addressBase disp) (disp.getD 0)) (fun _ => aligned)]
    simp only [Reaches.eval_mem, MachineData.load, Kraken.Effects.All_require_read_access,
      resolved_eq disp r,
      MemWidth.bytes, hv, MachineData.setRegOrZr, Kraken.Effects.All]
  · change Eventually (step1 m.program.toExecutable) post (m.atPC (k+1)
      ⟨r.setRegOrZr .X9 (((BitVec.ofInt 8 _).setWidth 32).setWidth 64), flags, mem'⟩)
    rw [bits, widen32 (by decide : 8*1 ≤ 32) fit]
    exact h mem' hm
  · change Eventually (step1 m.program.toExecutable) post (m.atPC (k+1)
      ⟨r.setRegOrZr .X9 (((BitVec.ofInt 16 _).setWidth 32).setWidth 64), flags, mem'⟩)
    rw [bits, widen32 (by decide : 8*2 ≤ 32) fit]
    exact h mem' hm
  · change Eventually (step1 m.program.toExecutable) post (m.atPC (k+1)
      ⟨r.setRegOrZr .X9 ((BitVec.ofInt 32 _).setWidth 64), flags, mem'⟩)
    rw [bits, ← BitVec.setWidth_eq (v.toBitVec.setWidth 32), widen32 (by decide : 32 ≤ 32) fit]
    exact h mem' hm
  · change Eventually (step1 m.program.toExecutable) post (m.atPC (k+1)
      ⟨r.setRegOrZr .X9 (BitVec.ofInt 64 _), flags, mem'⟩)
    rw [bits, BitVec.setWidth_eq v.toBitVec]
    exact h mem' hm



theorem take_part (x : BitVec 64) {n : Nat} (le : n ≤ 32) :
    (x.take 32).take n = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  rw [take_width, BitVec.take, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)]

theorem write_step {c : Activation} (width : Width n) (hd : m.program[k]? = some (writeOp disp n))
    (aligned : r.SP.toBitVec % 16#64 = 0#64)
    (fit : off%8+n ≤ 8) (within : Fits c off n) (addr : resolved disp r.SP r.X10 = c.address off)
    (h : Reaches m.program c.frame post (k+1) r flags (patch w off n (storeValue n r.X9))) :
    Reaches m.program c.frame post k r flags w := by
  intro mem' hm
  obtain ⟨read, write⟩ := range_access within width.pos fit hm
  rw [← addr] at read write
  have next := h _ (write (storeValue n r.X9))
  rcases width with rfl | rfl | rfl | rfl
  all_goals
    apply step_at hd
    simp only [writeOp, instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      AddrExpr.interpStore]
    rw [Reaches.aligned (a := mem (Build.addressBase disp) (disp.getD 0)) (fun _ => aligned)]
    simp only [Reaches.eval_mem, MachineData.store, Kraken.Effects.All_require_write_access,
      resolved_eq disp r,
      MemWidth.bytes, read, Kraken.Effects.All]
  · change Eventually (step1 m.program.toExecutable) post (m.atPC (k+1)
      ⟨r, flags, Mem.storeInt mem' (resolved disp r.SP r.X10).toBitVec 1 ((r.X9.toBitVec.take 32).take 8).toInt⟩)
    rw [take_part _ (by decide)]
    exact next
  · change Eventually (step1 m.program.toExecutable) post (m.atPC (k+1)
      ⟨r, flags, Mem.storeInt mem' (resolved disp r.SP r.X10).toBitVec 2 ((r.X9.toBitVec.take 32).take 16).toInt⟩)
    rw [take_part _ (by decide)]
    exact next
  · change Eventually (step1 m.program.toExecutable) post (m.atPC (k+1)
      ⟨r, flags, Mem.storeInt mem' (resolved disp r.SP r.X10).toBitVec 4 (r.X9.toBitVec.take 32).toInt⟩)
    rw [take_width]
    exact next
  · change Eventually (step1 m.program.toExecutable) post (m.atPC (k+1)
      ⟨r, flags, Mem.storeInt mem' (resolved disp r.SP r.X10).toBitVec 8 (r.X9.toBitVec.take 64).toInt⟩)
    rw [take_width]
    exact next

end Preservation
end LeanGen.AArch64
