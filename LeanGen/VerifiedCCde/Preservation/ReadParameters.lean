import LeanGen.VerifiedCCde.Preservation.PassList
import LeanGen.VerifiedCCde.Preservation.ObjectRead

/-! Look up the declarations in the actual C body and recover scalar and pointer values from the new parameter cells. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Argument (params)
variable {w : World} {f g : Store} {a : Argument} {as : List Argument}
    {b i n base : Nat} {m : Mem} {k : Cde.Scalar}

def Knows (f : Store) (i : Nat) (as : List Argument) :=
  ∀ p ∈ params i as, f.act.localVar p.var.name = some p.var

theorem Knows.tail (h : Knows f i (a :: as)) : Knows f (i+1) as :=
  fun p mem => h p (List.mem_cons_of_mem _ mem)

theorem Argument.names {p : Param} (h : p ∈ params i as) :
    ∃ j : Nat, i ≤ j ∧ p.var.name = s!"a{j}" := by
  induction as generalizing i with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | rest
    · exact ⟨i,Nat.le_refl _,rfl⟩
    · obtain ⟨j,le,eq⟩ := ih rest
      exact ⟨j,Nat.le_of_succ_le le,eq⟩

theorem Argument.lookup {p : Param} (locals : List LocalVar) (mem : p ∈ params i as) :
    (((params i as).map (·.var) ++ locals).find? (·.name == p.var.name)) = some p.var := by
  induction as generalizing i with
  | nil => cases mem
  | cons a as ih =>
    simp only [params,List.map_cons,List.cons_append,List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | rest
    · simp
    · obtain ⟨j,le,eq⟩ := names rest
      have ne : (a.formalAt i).var.name ≠ p.var.name := by
        rw [eq]
        exact fun e => Nat.ne_of_lt le (param_eq.mp e)
      rw [beq_eq_false_iff_ne.mpr ne]
      exact ih rest

theorem Knows.of_params (eq : f.act.body.params.toList = params i as) : Knows f i as := by
  intro p mem
  unfold Act.localVar
  rw [eq]
  exact Argument.lookup _ mem

theorem Argument.typed (lp : LP64 w) (a : Argument) :
    DataType w a.type a.chunk a.size := by
  cases a with
  | num k => exact .scalar lp k
  | address k =>
    apply DataType.pointer lp
    obtain ⟨_,eq,_⟩ := intTy_ty (scalar_int k)
    rw [eq]
    intro _ h; cases h

theorem Stored.read (lp : LP64 w) (h : Stored f i (a :: as))
    (known : Knows f i (a :: as)) (keep : Keeps base n f g) :
    Settles ⟨w.program,g.act⟩ g.mem (isValue a.value)
      (.src (VerifiedCCde.read (varExpr (a.formalAt i).var))) := by
  let v := (a.formalAt i).var
  let X : Ctx := ⟨w.program,g.act⟩
  have decl : g.act.localVar v.name = some v := by
    unfold Act.localVar
    rw [keep.body]
    exact known _ (List.mem_cons_self ..)
  cases h with
  | @cons _ b _ _ bound enc =>
    have old : PriorName n v.name := .inl ⟨i,rfl⟩
    have dt := a.typed lp
    have access : Readable X (varExpr v) a.chunk a.size :=
      ⟨dt.kind,dt.plain,(PlainName.localVar (X := X) decl dt.plain).named,dt.access⟩
    have same := keep.blocks b (.inr ⟨v.name,old,bound⟩)
    obtain ⟨blk,hb,rest⟩ := enc
    have val := Settles.localVar (X := X) (m := g.mem) (v := v) ((keep.names _ old).trans bound)
    exact Settles.read access ⟨blk,same.trans hb,rest⟩
      (val.mono (by rintro _ rfl; exact ⟨_,rfl⟩)) (.named v)

theorem Stored.tail (h : Stored f i (a :: as)) : Stored f (i+1) as := by
  cases h; assumption

theorem SliceCells.move {xs : Array k.denote} {off : Nat} (el : SliceCells m b off k xs)
    (same : ∀ b blk, m.blocks b = some blk → g.mem.blocks b = some blk) :
    SliceCells g.mem b off k xs := by
  obtain ⟨⟨blk,hb,alive⟩,cells⟩ := el
  refine ⟨⟨blk,same _ _ hb,alive⟩,fun i => ?_⟩
  obtain ⟨z,rep,blk,hb,rest⟩ := cells i
  exact ⟨z,rep,blk,same _ _ hb,rest⟩

theorem SliceCells.slice {xs : Array k.denote} {off : Nat} {e : Expr}
    (el : SliceCells f.mem b off k xs)
    (ptr : PointerValue w f e k b off) (size : xs.size = n) :
    Slice w k n f e (xs.toVector.cast size) := by
  subst n
  exact ⟨_,_,ptr,el⟩

end LeanGen.VerifiedCCde.Preservation
