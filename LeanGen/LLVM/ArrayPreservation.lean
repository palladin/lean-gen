import LeanGen.LLVM.WordExecution
import LeanGen.LLVM.LocalPreservation

/-! Row-major indexing of caller buffers and mutable local arrays. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (VarId)
open Cde (Region Dim Ty)
private abbrev Src := Semantics.kernelOperations
private abbrev Dst := LLVMCde.kernelOperations

theorem dimensionWord (env : Dim.Env) (d : Dim) (P : Assertion)
    (dims : ∀ M s regs m, P M s regs m → Dimensions env M s regs m) :
    Computes (LLVMCde.dimension d) P (fun _ => d.eval env) := by
  cases d with
  | fixed n => exact Computes.literal .size n P
  | param n =>
    have same {s t : BuildState} {v : VarId} (h : (LLVMCde.dimension (.param n)).run s = .ok (v,t)) :
        s.dimensions[n]? = some v ∧ t = s := by
      change (LLVMCde.expressionAction (Dst.dim (σ := .closed) (.param n))).run s = _ at h
      rw [LLVMCde.dim_param_run] at h
      cases eq : s.dimensions[n]? <;> rw [eq] at h <;> cases h
      exact ⟨rfl,rfl⟩
    apply Reads.existing () _ (fun _ _ _ h => (same h).2)
    intro M s v regs m compiled pre
    obtain ⟨lo,read,_⟩ := dims M s regs m pre n v (same compiled).1
    exact ⟨lo,_,read,rfl⟩

private def stride (ds : List Dim) (v : VarId) := ds.foldlM (fun acc d => do
  let factor ← LLVMCde.dimension d
  Build.primitive (.binary .mul .size) #[acc,factor]) v

private theorem strideWord (env : Dim.Env) (ds : List Dim) (v : VarId) (x : Nat) (P : Assertion) (stable : Stable P)
    (dims : ∀ M s regs m, P M s regs m → Dimensions env M s regs m)
    (index : ∀ M s regs m, P M s regs m → WordAt v (fun w => x % 2^w.bits) M s regs m) :
    Computes (stride ds v) P (fun w => ds.foldl (fun acc d => acc * d.eval env) x % 2^w.bits) := by
  induction ds generalizing v x P with
  | nil => exact Computes.pure v index
  | cons d ds ih =>
    let factor := LLVMCde.dimension d
    let multiply := fun u => Build.primitive (.binary .mul .size) #[v,u]
    change Computes ((factor >>= multiply) >>= stride ds) P _
    have times : Computes (factor >>= multiply) P (fun w => (x*d.eval env) % 2^w.bits) := by
      apply Computes.bind stable (dimensionWord env d P dims)
      intro u
      apply Computes.binary (.binary .mul .size) (by intros _ _ h; cases h) v u
        (fun w => x % 2^w.bits) (fun _ => d.eval env) _ (fun M s r m h => index M s r m h.1) (fun _ _ _ _ h => h.2)
      intro M s regs m _
      change Except.ok (Eval.Value.word (((x % 2^M.width.bits) * d.eval env) % 2^M.width.bits),m) = _
      rw [Nat.mod_mul_mod]
    apply Computes.bind stable times
    intro u
    exact ih u (x*d.eval env) _ (stable.and (Operand.stable _ _)) (fun M s r m h => dims M s r m h.1) (fun _ _ _ _ h => h.2)

private theorem Covers.stride_lt {env : Dim.Env} {w : SizeWidth} {m : Eval.Memory} {a : CellAddress} {n : Dim} {t : Ty}
    (cover : Covers env w m a (.array n t)) (i : Fin (n.eval env)) : i.val * cellCount env t < 2 ^ w.bits := by
  obtain ⟨bytes,fit⟩ := (cover.element i).byte_bounds
  have bound := Nat.le_mul_of_pos_right (a.index+i.val*cellCount env t+cellCount env t) bytes
  change (a.index+i.val*cellCount env t+cellCount env t) * _ < 2^w.bits at fit
  exact Nat.lt_of_le_of_lt (by omega) (Nat.lt_of_le_of_lt bound fit)

private theorem same_address {w : SizeWidth} {t : Ty} {a b : CellAddress} (bytes : 0 < (leafType t).width w / 8)
    (same : a.pointer w t = b.pointer w t) : a = b := by
  cases a; cases b
  simp only [CellAddress.pointer,Eval.Value.ptr.injEq] at same
  obtain ⟨rfl,offset⟩ := same
  cases Nat.eq_of_mul_eq_mul_right bytes offset
  rfl

private theorem elementShape (t : Ty) (p v : VarId) : Build.BodyAction (LLVMCde.element t p v) := by
  change Build.BodyAction (stride (arrayDimensions t) v >>= _)
  apply Build.BodyAction.bind _ fun _ => .primitive _ _
  generalize arrayDimensions t = ds
  induction ds generalizing v with
  | nil => exact .pure _
  | cons d ds ih =>
    change Build.BodyAction ((_ >>= _) >>= _)
    apply Build.BodyAction.bind _ ih
    apply Build.BodyAction.bind _ fun _ => .primitive _ _
    exact (dimensionWord (fun _ => 0) d (Dimensions (fun _ => 0)) (fun _ _ _ _ h => h)).state

/-- The last GEP follows the product of all remaining dimensions. Its address computation
fits because the selected element belongs to the represented allocation. -/
private theorem elementAddress {α : Type} {env : Dim.Env} {d : Dim} (t : Ty) (x : α) (i : Fin (d.eval env))
    (p v : VarId) (P : Assertion) (stable : Stable P) (G : Machine → Eval.Memory → Eval.Value → Prop)
    (dims : ∀ M s regs m, P M s regs m → Dimensions env M s regs m)
    (idx : ∀ M s regs m, P M s regs m → WordAt v (fun _ => i.val) M s regs m ∧ i.val < 2^M.width.bits)
    (address : ∀ M s regs m, P M s regs m →
      ∃ (a : CellAddress), Eval.lookup regs (.var p) = .ok (a.pointer M.width (.array d t)) ∧ Covers env M.width m a (.array d t) ∧
        G M m (({a with index := a.index+i.val*cellCount env t} : CellAddress).pointer M.width t)) :
    Reads (.ok x) (LLVMCde.element t p v) P (fun _ id => Operand id G) := by
  have count := strideWord env (arrayDimensions t) v i.val P stable dims (fun M s r m h => by
    obtain ⟨val,lt⟩ := idx M s r m h
    obtain ⟨lo,raw,read,eq⟩ := val
    exact ⟨lo,raw,read,by simpa only [Nat.mod_eq_of_lt lt] using eq⟩)
  simp only [fold_arrayDimensions] at count
  apply Computes.thenReads stable count
  intro u
  apply Reads.primitive _ (.offset (leafType t)) #[p,u] _ _ (by intros _ _ h; cases h)
  intro M s regs m _ h
  obtain ⟨a,atBase,cover,val⟩ := address M s regs m h.1
  have off := WordAt.read (x := fun w => i.val * cellCount env t % 2^w.bits) h.2
  rw [Nat.mod_eq_of_lt (cover.stride_lt i)] at off
  exact ⟨_,_,lookup_two atBase off,cover.offset_element i,val⟩

variable {env : Dim.Env} {R : BodyRelation env} {σ r : Region} {t : Ty} {d : Dim}

theorem Expression.arrayGet {a : (Src env).Exp σ (.array d t)} {b : Dst.Exp σ (.array d t)}
    {ix : (Src env).Exp σ (.fin d)} {iy : Dst.Exp σ (.fin d)}
    (array : Expression R a b) (index : Expression R ix iy) : Expression R ((Src env).arrayGet' a ix) (Dst.arrayGet' b iy) := by
  have readShape (p : VarId) : Build.BodyAction (LLVMCde.read t p) := by cases t <;> first | exact .pure _ | exact .primitive _ _
  have finish (p v : VarId) := Build.BodyAction.bind (elementShape t p v) readShape
  refine ⟨.bind array.state (fun p => .bind index.state (finish p)),fun n slots st => ?_⟩
  apply Reads.binary (Environment.stable R n slots st) (fun _ v => Operand.stable v _) (array.reads n slots st) (index.reads n slots st) finish
  intro xs p i v
  let P : Assertion := fun M s r m => (Environment R n slots st M s r m ∧ Holds n slots (.array d t) xs p M s r m) ∧ Holds n slots (.fin d) i v M s r m
  have stable : Stable P := ((Environment.stable R n slots st).and (Operand.stable _ _)).and (Operand.stable _ _)
  have addr := elementAddress t xs[i] i p v P stable (ObjectValue env n slots t xs[i]) (fun _ _ _ _ h => h.1.1.dims)
    (fun _ _ _ _ h => Holds.fin_word h.2) (fun M s regs m h => by
      obtain ⟨_,ptr,read,obj⟩ := h.1.2
      obtain ⟨base,eq,cover,stored⟩ := obj slots fun _ _ => rfl
      refine ⟨base,eq ▸ read,cover,?_⟩
      intro place same
      obtain ⟨other,eq',rep⟩ := obj place same
      have agree := eq.symm.trans eq'
      have identical := same_address cover.byte_bounds.1 agree
      cases identical
      exact ⟨_,rfl,rep.element i⟩)
  apply Reads.bind (next := fun _ => .ok xs[i]) stable addr readShape
  intro _ id
  exact read_object t xs[i] id _ (fun _ _ _ _ h => h.2)

theorem Expression.elementAddr {a : (Src env).Exp σ (.ptr (.array d t) r)} {b : Dst.Exp σ (.ptr (.array d t) r)}
    {ix : (Src env).Exp σ (.fin d)} {iy : Dst.Exp σ (.fin d)}
    (home : Cde.Suffix r σ) (pointer : Expression R a b) (index : Expression R ix iy) :
    Expression R ((Src env).elementAddr a ix) (Dst.elementAddr b iy) := by
  refine ⟨.bind pointer.state (fun p => .bind index.state (elementShape t p)),fun n slots st => ?_⟩
  apply Reads.binary (Environment.stable R n slots st) (fun _ v => Operand.stable v _)
    (pointer.reads n slots st) (index.reads n slots st) (elementShape t)
  intro loc p i v
  let P : Assertion := fun M s r' m => (Environment R n slots st M s r' m ∧ Holds n slots (.ptr (.array d t) r) loc p M s r' m) ∧
    Holds n slots (.fin d) i v M s r' m
  have stable : Stable P := ((Environment.stable R n slots st).and (Operand.stable _ _)).and (Operand.stable _ _)
  apply Reads.post_ok (Q := fun _ id => Operand id (ValueRep env n slots (.ptr t r) (Semantics.elementLocation loc i))) _
    (fun _ _ _ _ _ h => h)
  apply elementAddress t (Semantics.elementLocation loc i) i p v P stable _ (fun _ _ _ _ h => h.1.1.dims)
    (fun _ _ _ _ h => Holds.fin_word h.2)
  intro M s regs m h
  obtain ⟨⟨ctx,_,ptr,read,obj⟩,_⟩ := h
  obtain ⟨path,_,eq⟩ := obj slots fun _ _ => rfl
  have entire := (path.lift home).object st ctx.represented
  rw [path.lift_address] at entire
  refine ⟨path.address slots,eq ▸ read,entire.1,?_⟩
  intro place same
  obtain ⟨other,which,atAddr⟩ := obj place same
  have addr := same_address entire.1.byte_bounds.1 (eq.symm.trans atAddr)
  exact ⟨other.element i,by rw [which]; rfl,by rw [LocationPath.address,← addr]⟩

end LeanGen.LLVM.Preservation
