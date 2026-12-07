import LeanGen.LLVM.BranchPreservation

/-! Composition rules for computations on the target's size register and flag words. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (VarId Arg)
open Cde (Dim Region Ty)

/-- An SSA operand has the stated raw word for each supported target width. -/
abbrev WordAt (v : VarId) (x : SizeWidth → Nat) : Assertion :=
  Operand v (fun M _ raw => raw = .word (x M.width))

theorem WordAt.stable (v : VarId) (x : SizeWidth → Nat) : Stable (WordAt v x) := Operand.stable _ _

theorem WordAt.read {v : VarId} {x : SizeWidth → Nat} {M s regs m} (h : WordAt v x M s regs m) :
    Eval.lookup regs (.var v) = .ok (.word (x M.width)) := by
  obtain ⟨_,_,read,rfl⟩ := h
  exact read

theorem WordAt.of_read {v : VarId} {x : SizeWidth → Nat} {M s regs m} (issued : v.idx < s.nextVar)
    (read : Eval.lookup regs (.var v) = .ok (.word (x M.width))) : WordAt v x M s regs m := ⟨issued,_,read,rfl⟩

/-- A read-only native calculation for already-selected source values. Its words may
depend on the target width, including intermediate modular products and differences. -/
abbrev Computes (target : Build VarId) (P : Assertion) (x : SizeWidth → Nat) :=
  Reads (.ok () : Except Semantics.Fault Unit) target P (fun _ v => WordAt v x)

namespace Computes
variable {P F : Assertion} {a b : SizeWidth → Nat} {target : Build VarId}

theorem pure (v : VarId) (h : ∀ M s regs m, P M s regs m → WordAt v a M s regs m) :
    Computes (pure v) P a := Reads.pure () v h

theorem literal (ty : NativeType) (n : Nat) (P : Assertion) :
    Computes (Build.literal ty n) P (fun _ => n) :=
  (Reads.literal () ty n P).post_ok (fun _ _ _ _ _ ⟨lo,raw,read,eq,_⟩ => ⟨lo,raw,read,eq⟩)

theorem binary (op : Prim) (reg : ∀ ty n, op ≠ .alloc ty n)
    (v u : VarId) (x y z : SizeWidth → Nat)
    (lhs : ∀ M s regs m, P M s regs m → WordAt v x M s regs m)
    (rhs : ∀ M s regs m, P M s regs m → WordAt u y M s regs m)
    (run : ∀ M s regs m, P M s regs m →
      (Eval.primitive M.width op [.word (x M.width),.word (y M.width)]).run m = .ok (.word (z M.width),m)) :
    Computes (Build.primitive op #[v,u]) P z := by
  apply Reads.primitive () _ _ _ _ reg
  intro M s regs m _ h
  exact ⟨_,_,lookup_two (lhs M s regs m h).read (rhs M s regs m h).read,run M s regs m h,rfl⟩

theorem bind {tail : VarId → Build VarId} (stable : Stable P) (h : Computes target P a)
    (next : ∀ v, Computes (tail v) (fun M s regs m => P M s regs m ∧ WordAt v a M s regs m) b) :
    Computes (target >>= tail) P b :=
  Reads.bind (next := fun _ => .ok ()) stable h (fun v => (next v).state) fun _ v => next v

theorem thenReads {α β : Type} {tail : VarId → Build β} {src : Except Semantics.Fault α}
    {Q : α → β → Assertion} (stable : Stable P) (h : Computes target P a)
    (next : ∀ v, Reads src (tail v) (fun M s regs m => P M s regs m ∧ WordAt v a M s regs m) Q) :
    Reads src (target >>= tail) P Q :=
  Reads.bind (next := fun _ => src) stable h (fun v => (next v).state) fun _ v => next v

theorem weaken (h : Computes target P a) (get : ∀ M s regs m, F M s regs m → P M s regs m) :
    Computes target F a := h.consequence get (fun _ _ _ _ _ _ h => h)

/-- Use a computed word as a source result after checking its object representation. -/
theorem value {env : Dim.Env} {t : Ty} {n : Nat} {slots : Nat → Nat} (x : t.denoteIn env)
    (h : Computes target P a)
    (rep : ∀ M s regs m v, P M s regs m → WordAt v a M s regs m → ValueRep env n slots t x M m (.word (a M.width)))
    (stable : Stable P) : Reads (.ok x) target P (Holds n slots t) := by
  intro initial
  have sim := h initial
  refine ⟨sim.state,?_⟩
  intro s t v built base c M ready f m k static res pre
  obtain ⟨cost,out,bound,steps,pc,scope,ok,word,same⟩ := sim.execute built base c M ready f m k static res pre
  have hp := stable M s t f out.frame m c.state scope pre.1
  have mem := same.trans pre.2.symm
  exact ⟨cost,out,bound,steps,pc,scope,ok,⟨word.1,_,word.read,rep M t out.frame.regs out.memory v (mem ▸ hp) word⟩,same⟩

/-- Branch on a flag returned by a preceding comparison. -/
theorem choose (stable : Stable P) (ty : NativeType) (flag : VarId) (bit : Bool)
    (read : ∀ M s regs m, P M s regs m → Eval.lookup regs (.var flag) = .ok (.word (if bit then 1 else 0)))
    {yes no : Build VarId} (ls : Build.BodyAction yes) (rs : Build.BodyAction no)
    (l : bit = true → Computes yes P a) (r : bit = false → Computes no P a) :
    Computes (Build.choose ty flag yes no) P a := by
  have h := Reads.choose stable (fun _ : Unit => fun M _ raw => raw = .word (a M.width)) ty bit flag read ls rs l r
  cases bit <;> exact h

end Computes

theorem Holds.index_word {env : Dim.Env} {n : Nat} {slots : Nat → Nat} {x : Nat} {v M s regs m}
    (h : Holds (env := env) n slots .index x v M s regs m) : WordAt v (fun _ => x) M s regs m ∧ x < 2 ^ M.width.bits := by
  obtain ⟨lo,raw,read,rep⟩ := h
  obtain ⟨rfl,fit⟩ := ValueRep.index.mp rep
  exact ⟨⟨lo,_,read,rfl⟩,fit⟩

theorem Holds.fin_word {env : Dim.Env} {n : Nat} {slots : Nat → Nat} {d : Dim} {x : Fin (d.eval env)} {v M s regs m}
    (h : Holds (env := env) n slots (.fin d) x v M s regs m) : WordAt v (fun _ => x.val) M s regs m ∧ x.val < 2 ^ M.width.bits := by
  obtain ⟨lo,raw,read,rep⟩ := h
  obtain ⟨rfl,fit⟩ := ValueRep.fin.mp rep
  exact ⟨⟨lo,_,read,rfl⟩,fit⟩

end LeanGen.LLVM.Preservation
