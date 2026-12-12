import LeanGenX64.Preservation.Compare
/-! Range checks for DIV and IDIV. Kraken signals a divide error if the quotient
does not fit, even when the divisor is nonzero. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace LeanGen.X64.Preservation.Division
open Frame (Runs head next)
variable {m : Image} {k j : Nat} {tail : Program} {t : MachineData} {post : MachineState → Prop}

theorem high (x : BitVec 64) :
    (x.sshiftRight 63).toInt * 2^64 + x.toNat = x.toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

theorem fits (x y : BitVec 64) (ne : y ≠ -1) :
    (BitVec.ofInt 64 (x.toInt.tdiv y.toInt)).toInt = x.toInt.tdiv y.toInt := by
  have n : y.toInt ≠ -1 := fun h => ne (BitVec.eq_of_toInt_eq h)
  by_cases one : y.toInt = 1
  · rw [one, Int.tdiv_one,BitVec.ofInt_toInt]
  by_cases zero : y.toInt = 0
  · simp [zero]
  have large : 1 < y.toInt.natAbs := by omega
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x := x)
  have bound : (x.toInt.tdiv y.toInt).natAbs < 2 ^ 63 := by
    rw [Int.natAbs_tdiv]
    change x.toInt.natAbs / y.toInt.natAbs < _
    by_cases h : x.toInt.natAbs = 0
    · simp [h]
    have := Nat.div_lt_self (Nat.pos_of_ne_zero h) large
    omega
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

theorem quotient (x y : BitVec 64) :
    (BitVec.ofInt 64 (x.toInt.tdiv y.toInt)) = divS x y := by
  apply BitVec.eq_of_toInt_eq
  rw [divS_eq,BitVec.toInt_sdiv,BitVec.toInt_ofInt]

theorem minus_one (x : BitVec 64) : divS x (-1) = -x := by
  rw [← quotient,show (-1 : BitVec 64).toInt = -1 from rfl, Int.tdiv_neg, Int.tdiv_one,
    BitVec.ofInt_neg,BitVec.ofInt_toInt]

def Block (p : Program) (r r' : Reg64s) : Prop :=
  ∀ {m : Image} {k : Nat} {tail : Program} {post : MachineState → Prop}
    {z : RegZmms} {a : StatusFlags} {data : DataMem},
    m.program.drop k = p ++ tail →
    (∀ flags, Runs m.program (k+p.length) ⟨r',z,flags,false,data⟩ post) →
    Runs m.program k ⟨r,z,a,false,data⟩ post

theorem after {p : Program} (h : m.program.drop k = p ++ tail) :
    m.program.drop (k+p.length) = tail := by
  rw [← List.drop_drop, h,List.drop_left]

theorem label {name : String} (h : m.program[k]? = some (.label name))
    (cont : Runs m.program (k+1) t post) : Runs m.program k t post := by
  have hc : m.program.toExecutable.program[k]? =
      some {directive := .label name, size := m.layout.size k} := by
    simp [Kraken.Layout.apply_getElem?, h]
  unfold Runs at *
  rw [m.program.toExecutable.addrOf_succ hc] at cont
  simpa [Kraken.Layout.size,h] using cont

end LeanGen.X64.Preservation.Division
