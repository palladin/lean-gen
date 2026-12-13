import LeanGenX64.Preservation.Buffer
import LeanGenX64.Preservation.Integer

/-! Kraken instruction semantics for all supported memory widths. -/

set_option autoImplicit false
set_option maxRecDepth 4096
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {m : Image} {k : Nat} {r : Reg64s} {flags : StatusFlags} {f : Storage} {o : Origin}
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

def sizeFor : Nat → Size
  | 1 => .byte | 2 => .half | 4 => .word | _ => .double

/-- A direct displacement uses the stack pointer. Otherwise the address register
already contains the complete address. -/
def resolved (disp : Option Nat) (sp tmp : UInt64) : UInt64 :=
  match disp with
  | none => tmp
  | some off => sp + off.toUInt64

theorem resolved_eq (disp : Option Nat) (r : Reg64s) :
    r.get64 (Build.addressBase disp).reg + (Int64.ofNat (disp.getD 0)).toBitVec =
      (resolved disp r.rsp r.r12).toBitVec := by
  cases disp with
  | none => exact BitVec.add_zero _
  | some off => rfl

variable {disp : Option Nat}

def readOp (disp : Option Nat) (n : Nat) := Step.load (sizeFor n) .lhs (Build.addressBase disp) (disp.getD 0)
def writeOp (disp : Option Nat) (n : Nat) := Step.store (sizeFor n) .lhs (Build.addressBase disp) (disp.getD 0)

def Fetch (f : Storage) (w : Words) (addr : UInt64) (n : Nat) (v : UInt64) : Prop :=
  ∀ m, f.holds w m →
    Mem.loadInt m addr.toBitVec n = some (Int.ofBytes (Int.toBytes n (storeValue n v)))

theorem read_step (width : Width n) (hd : Loaded m o (push s (readOp disp n)))
    (fit : v.toNat < 2 ^ (n*8)) (read : Fetch f w (resolved disp r.rsp r.r12) n v)
    (h : Reaches m.program f post (pos o (push s (readOp disp n))) {r with rax := v} flags w) :
    Reaches m.program f post (pos o s) r flags w := by
  intro z data hm
  obtain ⟨tail,placed⟩ := hd.last
  rw [pos_push] at h
  have hv := read data hm
  have bits := load_value n v
  have value : (BitVec.ofInt (8*n) (Int.ofBytes (Int.toBytes n (storeValue n v)))).setWidth 64 = v.toBitVec := by
    rw [bits]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.mul_comm 8 n]
    change v.toNat % _ % _ = v.toNat
    rw [Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt v.toNat_lt_size]
  have take (x : BitVec 64) : x.take 64 = x := by simp [BitVec.take, BitVec.extractLsb']
  rcases width with rfl | rfl | rfl | rfl
  all_goals
    simp only [readOp,lowerStep,sizeFor,Size.width,widen,Bool.false_eq_true,↓reduceIte,
      List.cons_append,List.nil_append] at placed
    apply step_at (Frame.head placed)
    simp only [op,Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
      mem,AddrExpr.interp,ConstExpr.interp!,BitVec.signed,BitVec.toAddressSize,
      Width.bits, Kraken.Effects.All,MachineData.load]
    simp only [take, BitVec.ofInt_add, BitVec.ofInt_toInt, Int.add_zero, BitVec.setWidth_eq,
      show BitVec.ofInt 64 (Int64.ofNat (disp.getD 0)).toInt = (Int64.ofNat (disp.getD 0)).toBitVec from BitVec.ofInt_toInt,
      resolved_eq disp r, Width.bytes, hv, Kraken.Effects.All_require_read_access]
  · change Frame.Runs m.program (k := pos o s + 1)
      ⟨{r with rax := .ofBitVec ((BitVec.ofInt (8*1) (Int.ofBytes _)).setWidth 64)},z,flags,false,data⟩ post
    rw [value]
    exact h z data hm
  · change Frame.Runs m.program (k := pos o s + 1)
      ⟨{r with rax := .ofBitVec ((BitVec.ofInt (8*2) (Int.ofBytes _)).setWidth 64)},z,flags,false,data⟩ post
    rw [value]
    exact h z data hm
  · change Frame.Runs m.program (k := pos o s + 1)
      ⟨{r with rax := .ofBitVec ((BitVec.ofInt (8*4) (Int.ofBytes _)).setWidth 64)},z,flags,false,data⟩ post
    rw [value]
    exact h z data hm
  · change Frame.Runs m.program (k := pos o s + 1)
      ⟨{r with rax := .ofBitVec (BitVec.ofInt (8*8) (Int.ofBytes _))},z,flags,false,data⟩ post
    rw [bits,BitVec.setWidth_eq]
    exact h z data hm

theorem write_step {c : Activation} (width : Width n) (hd : Loaded m o (push s (writeOp disp n)))
    (fit : off%8+n ≤ 8) (within : Fits c off n) (addr : resolved disp r.rsp r.r12 = c.address off)
    (h : Reaches m.program c.frame post (pos o (push s (writeOp disp n))) r flags (patch w off n (storeValue n r.rax))) :
    Reaches m.program c.frame post (pos o s) r flags w := by
  intro z data hm
  obtain ⟨tail,placed⟩ := hd.last
  rw [pos_push] at h
  obtain ⟨read, write⟩ := range_access within width.pos fit hm
  rw [← addr] at read write
  have cont := h z _ (write (storeValue n r.rax))
  have get (b : _root_.Width) : r.get (.low .rax b) = r.rax.toBitVec.setWidth b.bits := by
    apply BitVec.eq_of_toNat_eq
    simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take, BitVec.extractLsb',Reg64s.get64]
  have take (x : BitVec 64) : x.take 64 = x := by simp [BitVec.take, BitVec.extractLsb']
  rcases width with rfl | rfl | rfl | rfl
  all_goals
    simp only [writeOp,lowerStep,sizeFor,Size.width,show Word.lhs.reg = .rax from rfl,List.cons_append,List.nil_append] at placed
    apply step_at (Frame.head placed)
    simp only [Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
      mem,AddrExpr.interp,ConstExpr.interp!,BitVec.signed,BitVec.toAddressSize,
      Width.bits, Kraken.Effects.All,MachineData.set,MachineData.store,get]
    simp only [take, BitVec.ofInt_add, BitVec.ofInt_toInt, Int.add_zero, BitVec.setWidth_eq,
      show BitVec.ofInt 64 (Int64.ofNat (disp.getD 0)).toInt = (Int64.ofNat (disp.getD 0)).toBitVec from BitVec.ofInt_toInt,
      resolved_eq disp r, Width.bytes,read,Kraken.Effects.All_require_write_access]
    unfold storeValue at cont
    exact cont

end Preservation
end LeanGen.X64
