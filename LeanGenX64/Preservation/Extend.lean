import LeanGen.Kraken.Packed
import LeanGenX64.Preservation.Stack

set_option autoImplicit false
namespace LeanGen.X64.Preservation
open Kraken (WellFormedLayout)

def narrow (n : Nat) (x : BitVec 64) := (x.setWidth n).setWidth 64
def extend (n : Nat) (x : BitVec 64) := (x.setWidth n).signExtend 64

theorem small_bytes {t : NativeType} (lt : t.bytes < 8) (pos : 0 < t.bytes*8) :
    t.bytes = 1 ∨ t.bytes = 2 ∨ t.bytes = 4 := by
  have h := Native.native_width (ty := t) (by omega)
  unfold Native.Width at h
  omega

variable {m : Image} {o : Origin} {s : BuildState} {r : Reg64s} {flags : StatusFlags}
    {f : Storage} {w : Words} {post : MachineState → Prop}

theorem extend_step {x : Word} {b : Nat} {sgn : Bool}
    (small : b = 1 ∨ b = 2 ∨ b = 4)
    (placed : Loaded m o (push s (.extend x (Build.subword b) sgn)))
    (next : Reaches m.program f post (pos o (push s (.extend x (Build.subword b) sgn)))
      (r.set64 x.reg ((if sgn then extend else narrow) (b*8) (word r x).toBitVec)) flags w) :
    Reaches m.program f post (pos o s) r flags w := by
  intro z data hm
  obtain ⟨tail,hd⟩ := placed.last
  rw [pos_push] at next
  have get (b : Width) : r.get (.low x.reg b) = (word r x).toBitVec.setWidth b.bits := by
    apply BitVec.eq_of_toNat_eq
    simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take, BitVec.extractLsb',word]
  rcases small with rfl|rfl|rfl <;> cases sgn <;>
    simp [lowerStep,Build.subword,Size.width,widen,op] at hd <;>
    apply step_at (Frame.head hd) <;>
    simp only [Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,reg,get,
      Kraken.Effects.All] <;> exact next z data hm
end LeanGen.X64.Preservation
