import LeanGen.LLVM.ArrayPreservation

/-! Initializer leaves are evaluated left to right, then stored in their original row-major order. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (VarId Arg)
open Cde (Dim Region Ty)
private abbrev Src := Semantics.kernelOperations
private abbrev Dst := LLVMCde.kernelOperations

/-- Each computed initializer operand is live. Copying these operands into consecutive
cells establishes the source value's complete storage relation at any valid placement. -/
structure FlatOperands (env : Dim.Env) (level : Nat) (places : Nat → Nat) (t : Ty) (x : t.denoteIn env)
    (vs : Array VarId) (M : Machine) (s : BuildState) (regs : Eval.Registers) : Prop where
  length : vs.size = cellCount env t
  ready (i : Fin vs.size) : vs[i].idx < s.nextVar ∧ ∃ raw, Eval.lookup regs (.var vs[i]) = .ok raw
  storage (place : Nat → Nat) (same : ∀ i, i < level → place i = places i) (block : Eval.Allocation) (start : Nat)
    (copied : ∀ i : Fin vs.size, ∃ raw, Eval.lookup regs (.var vs[i]) = .ok raw ∧ block.cells[start+i.val]? = some (some raw)) :
    Stored env M.width place block t start x

theorem FlatOperands.stable {env : Dim.Env} (level : Nat) (places : Nat → Nat) (t : Ty) (x : t.denoteIn env) (vs : Array VarId) :
    Stable (fun M s regs _ => FlatOperands env level places t x vs M s regs) := by
  intro M s u f g m shape scope h
  have kept (i : Fin vs.size) : Eval.lookup g.regs (.var vs[i]) = Eval.lookup f.regs (.var vs[i]) := by
    simp only [Eval.lookup,scope.register vs[i].idx (h.ready i).1]
  refine ⟨h.length,fun i => ⟨Nat.lt_of_lt_of_le (h.ready i).1 shape.vars,by rw [kept]; exact (h.ready _).2⟩,?_⟩
  intro place same block start copied
  exact h.storage place same block start (fun i => by rw [← kept i]; exact copied i)

private theorem Reads.vector {n : Nat} {α β : Type} (src : Fin n → Except Semantics.Fault α) (actions : Fin n → Build β)
    (Q : (i : Fin n) → α → β → Assertion) (P : Assertion) (stable : Stable P)
    (keep : ∀ i x v, Stable (Q i x v)) (run : ∀ i, Reads (src i) (actions i) P (Q i)) :
    Reads (Vector.ofFnM src) (Vector.ofFnM actions) P (fun xs vs M s regs m => ∀ i : Fin n, Q i xs[i] vs[i] M s regs m) := by
  induction n with
  | zero =>
    rw [Vector.ofFnM_zero,Vector.ofFnM_zero]
    exact Reads.pure _ _ fun _ _ _ _ _ i => i.elim0
  | succ n ih =>
    rw [Vector.ofFnM_succ,Vector.ofFnM_succ]
    have before := ih (fun i => src i.castSucc) (fun i => actions i.castSucc) (fun i => Q i.castSucc)
      (fun i => keep i.castSucc) (fun i => run i.castSucc)
    refine Reads.binary stable ?_ before (run (Fin.last n)) (fun _ _ => .pure _) ?_
    · intro xs vs M s u f g m state scope h i
      exact keep _ _ _ M s u f g m state scope (h i)
    · intro xs vs x v
      apply Reads.pure (xs.push x) (vs.push v)
      rintro M s regs m ⟨⟨_,prior⟩,last⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using last
      · simpa using prior j

variable {env : Dim.Env} {σ : Region} {t : Ty} {R : BodyRelation env}

structure Initializer (R : BodyRelation env) (a : Cde.Initializer ((Src env).Exp σ) t) (b : Cde.Initializer (Dst.Exp σ) t) : Prop where
  state : Build.BodyAction (LLVMCde.initializerAction b)
  reads (n : Nat) (places : Nat → Nat) (st : σ.denoteIn env) :
    Reads (Semantics.evalInitializer st a) (LLVMCde.initializerAction b) (Environment R n places st)
      (fun x vs M s regs _ => FlatOperands env n places t x vs M s regs)

theorem Initializer.value [hv : Cde.ByValue t] {a : (Src env).Exp σ t} {b : Dst.Exp σ t} (e : Expression R a b) :
    Initializer R (.value a) (.value b) := by
  refine ⟨.bind e.state fun _ => .pure _,fun n slots st => ?_⟩
  have source : Semantics.evalInitializer st (.value a) = (a st >>= fun x => pure x) := (bind_pure _).symm
  rw [source]
  apply Reads.bind (Environment.stable R n slots st) (e.reads n slots st) (fun _ => .pure _)
  intro x v
  apply Reads.pure x #[v]
  intro M s regs m h
  obtain ⟨_,bound,raw,read,valid⟩ := h
  refine ⟨by cases hv <;> rfl,fun i => ?_,?_⟩
  · have eq : i = 0 := Fin.ext (by change i.val = 0; have lt : i.val < 1 := i.isLt; omega)
    subst i
    exact ⟨bound,raw,read⟩
  · intro place same block start copied
    obtain ⟨other,read',atCell⟩ := copied 0
    change Eval.lookup regs (.var v) = .ok other at read'
    rw [read] at read'; cases read'
    have rep := valid place same
    cases hv <;> exact ⟨raw,atCell,rep⟩

private theorem flattenRows {n rows : Nat} {places : Nat → Nat} {M s regs}
    (xs : Vector (t.denoteIn env) rows) (vs : Vector (Array VarId) rows)
    (each : ∀ i : Fin rows, FlatOperands env n places t xs[i] vs[i] M s regs) :
    FlatOperands env n places (.array (.fixed rows) t) xs vs.toArray.flatten M s regs := by
  let width := cellCount env t
  let packed : Vector (Vector VarId width) rows := Vector.ofFn (fun i => ⟨vs[i],(each i).length⟩)
  have matrix : (packed.toArray.map Vector.toArray) = vs.toArray := by
    apply Array.ext (by simp)
    intro i hi _
    simp [packed,Vector.getElem_toArray]
  have flat : packed.flatten.toArray = vs.toArray.flatten := by
    change (packed.toArray.map Vector.toArray).flatten = _
    rw [matrix]
  have total : vs.toArray.flatten.size = rows*width := flat ▸ packed.flatten.size_toArray
  have low (i : Fin rows) (j : Fin vs[i].size) : j.val < width := Nat.lt_of_lt_of_eq j.isLt (each i).length
  have within (i : Fin rows) (j : Fin vs[i].size) : i.val*width+j.val < rows*width :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (low i j) _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)
  have access (i : Fin rows) (j : Fin vs[i].size) :
      vs.toArray.flatten[i.val*width+j.val]'(total.symm ▸ within i j) = vs[i][j] := by
    have nonzero : 0 < width := Nat.lt_of_le_of_lt (Nat.zero_le _) (low i j)
    have div : (i.val*width+j.val)/width = i.val := by rw [Nat.mul_comm i.val, Nat.mul_add_div nonzero,Nat.div_eq_of_lt (low i j),Nat.add_zero]
    have mod : (i.val*width+j.val)%width = j.val := by simp [Nat.mod_eq_of_lt (low i j)]
    apply Eq.trans (getElem_congr_coll flat.symm)
    change packed.flatten[i.val*width+j.val]'(within i j) = _
    rw [Vector.getElem_flatten]
    simp [div,mod,packed]
  refine ⟨total,?_,?_⟩
  · intro index
    have bound : index.val < rows*width := total ▸ index.isLt
    have nonzero := Nat.pos_of_lt_mul_left bound
    let i : Fin rows := ⟨index.val/width,(Nat.div_lt_iff_lt_mul nonzero).mpr bound⟩
    let j : Fin vs[i].size := ⟨index.val%width,by rw [(each i).length]; exact Nat.mod_lt _ nonzero⟩
    have atIndex : i.val*width + j.val = index.val := by simp [i,j,Nat.mul_comm,Nat.div_add_mod]
    have eq : vs.toArray.flatten[index] = vs[i][j] := by
      have got := access i j
      simpa only [Fin.getElem_fin,atIndex] using got
    rw [eq]
    exact (each i).ready j
  · intro place same block start copied i
    apply (each i).storage place same
    intro j
    have bound : i.val*width+j.val < vs.toArray.flatten.size := total.symm ▸ within i j
    obtain ⟨raw,read,cell⟩ := copied ⟨_,bound⟩
    exact ⟨raw,by simpa only [Fin.getElem_fin,access i j] using read,by simpa only [Nat.add_assoc] using cell⟩

theorem Initializer.array {k : Nat}
    {a : Fin (k+1) → Cde.Initializer ((Src env).Exp σ) t} {b : Fin (k+1) → Cde.Initializer (Dst.Exp σ) t}
    (each : ∀ i, Initializer R (a i) (b i)) : Initializer R (.array a) (.array b) := by
  refine ⟨.bind (.vector (fun i => (each i).state)) (fun _ => .pure _),fun n slots st => ?_⟩
  let src (i) := Semantics.evalInitializer st (a i)
  let emit (i) := LLVMCde.initializerAction (b i)
  change Reads (Vector.ofFnM src) (do return (←Vector.ofFnM emit).toArray.flatten) _ _
  rw [← bind_pure (Vector.ofFnM src)]
  apply Reads.bind (Environment.stable R n slots st)
    (Reads.vector src emit (fun _ x vs M s regs _ => FlatOperands env n slots t x vs M s regs) _
      (Environment.stable R n slots st) (fun _ => FlatOperands.stable n slots t) (fun i => (each i).reads n slots st))
    (fun _ => .pure _)
  intro xs vs
  exact Reads.pure xs vs.toArray.flatten (fun _ _ _ _ h => flattenRows xs vs h.2)

end LeanGen.LLVM.Preservation
