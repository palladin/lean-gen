import LeanGenX64.Preservation.Guard
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace LeanGen.X64.Preservation.Division
open Frame (Runs head next)
variable {m : Image} {k j : Nat} {tail : Program} {t : MachineData} {post : MachineState → Prop}

def scratch (r : Reg64s) (signed : Bool) :=
  if r.r12.toBitVec == 0 || (signed && r.r12.toBitVec == -1) then r.r13 else r.rdx

theorem udiv (r : Reg64s) :
    ExecutesStep .udiv r {r with
      rax := .ofBitVec (divU r.rax.toBitVec r.r12.toBitVec),
      r13 := scratch r false} := by
  intro m k i tail post z a data h cont
  apply guard (body := unsignedCode false) (fast := clear)
    (run := s!".L_lean_gen_div_{i}_nonzero") (done := s!".L_lean_gen_div_{i}_done") (test r) _ _ h cont
  · intro hz
    simp only [scratch,divU,hz,↓reduceIte,Bool.true_or]
    exact @zero r
  · intro hn
    simp only [scratch, hn, Bool.false_and, Bool.or_self, Bool.false_eq_true,↓reduceIte]
    apply endLabel
    exact @unsigned false r (beq_eq_false_iff_ne.mp hn)

theorem sdiv (r : Reg64s) :
    ExecutesStep .sdiv r {r with
      rax := .ofBitVec (divS r.rax.toBitVec r.r12.toBitVec),
      r13 := scratch r true} := by
  intro m k i tail post z a data h cont
  let done := s!".L_lean_gen_div_{i}_done"
  let run := s!".L_lean_gen_div_{i}_run"
  let body := testMinus :: op (.jcc .nz run) :: negate :: op (.jmp (rel done)) :: .label run :: signedCode false
  apply guard (body := body) (fast := clear)
    (run := s!".L_lean_gen_div_{i}_nonzero") (done := done) (test r) _ _ h cont
  · intro hz
    simp only [scratch,divS,hz,↓reduceIte,Bool.true_or]
    exact @zero r
  · intro hn
    apply guard (body := signedCode false) (fast := negate) (run := run) (done := done) (minus r)
    · intro he
      simp only [scratch, he, Bool.and_self, Bool.or_true,↓reduceIte]
      rw [beq_iff_eq.mp he,minus_one]
      exact @neg r
    · intro he
      simp only [scratch,hn,he,Bool.and_false,Bool.or_self,Bool.false_eq_true,↓reduceIte]
      apply endLabel
      exact @signed false r (beq_eq_false_iff_ne.mp hn) (beq_eq_false_iff_ne.mp he)

private theorem keep_on_zero (done : String) (body : Program) (r r' : Reg64s)
    (z : (r.r12.toBitVec == 0) = true → r' = r)
    (nz : (r.r12.toBitVec == 0) = false → Block (body ++ [.label done]) r r') :
    Block (testZero :: op (.jcc .z done) :: (body ++ [.label done])) r r' := by
  intro m k tail post vec a data h cont
  have rest := next (next h)
  apply test r (head h)
  intro status hs
  apply step_at (head (next h))
  change m.program.drop _ = (body ++ [.label done]) ++ tail at rest
  rw [List.append_assoc] at rest
  have doneAt := head (after rest)
  letI := m.program.toExecutable.labels
  have lab := Kraken.Labels.label!_of_label? (Image.resolve doneAt)
  cases eq : (r.r12.toBitVec == 0)
  · simp only [op,Directive.interp,Instr.interp,Operation.interp,CondCode.interp,hs,eq,
      Bool.false_eq_true,↓reduceIte,Kraken.Effects.All]
    rw [← List.append_assoc] at rest
    apply nz eq rest
    intro flags
    exact movePC (cont flags) (by simp only [List.length_cons]; omega)
  · simp only [op,Directive.interp,Instr.interp,Operation.interp,CondCode.interp,hs,eq,lab,
      ↓reduceIte,Kraken.Effects.All]
    rw [z eq] at cont
    apply label doneAt
    exact movePC (cont status) (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)

theorem urem (r : Reg64s) :
    ExecutesStep .urem r {r with
      rax := .ofBitVec (unsignedResult true r.rax.toBitVec r.r12.toBitVec)
      r13 := scratch r false} := by
  intro m k i tail post z a data h cont
  apply keep_on_zero s!".L_lean_gen_div_{i}_done" (unsignedCode true) r _ _ _ h cont
  · intro eq
    simp only [scratch, unsignedResult, divU, eq, Bool.true_or, ↓reduceIte]
    rw [show r.rax.toBitVec - 0 * r.r12.toBitVec = r.rax.toBitVec by bv_decide]
  · intro eq
    simp only [scratch, eq, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    apply endLabel
    exact @unsigned true r (beq_eq_false_iff_ne.mp eq)

theorem srem (r : Reg64s) :
    ExecutesStep .srem r {r with
      rax := .ofBitVec (r.rax.toBitVec.srem r.r12.toBitVec)
      r13 := scratch r true} := by
  intro m k i tail post z a data h cont
  let done := s!".L_lean_gen_div_{i}_done"
  let run := s!".L_lean_gen_div_{i}_run"
  let body := testMinus :: op (.jcc .nz run) :: clear :: op (.jmp (rel done)) :: .label run :: signedCode true
  apply keep_on_zero done body r _ _ _ h cont
  · intro eq
    simp [scratch, beq_iff_eq.mp eq]
  · intro hn
    apply guard (body := signedCode true) (fast := clear) (run := run) (done := done) (minus r)
    · intro he
      simp only [scratch, he, Bool.and_self, Bool.or_true, ↓reduceIte]
      have hzero : r.rax.toBitVec.srem r.r12.toBitVec = 0 := by
        apply BitVec.srem_zero_of_dvd
        rw [beq_iff_eq.mp he, show (-1 : BitVec 64).toInt = -1 from rfl]
        simp
      rw [hzero]
      exact @zero r
    · intro he
      simp only [scratch, hn, he, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      apply endLabel
      exact @signed true r (beq_eq_false_iff_ne.mp hn) (beq_eq_false_iff_ne.mp he)

end LeanGen.X64.Preservation.Division
