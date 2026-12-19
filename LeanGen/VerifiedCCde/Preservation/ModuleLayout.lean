import LeanGen.VerifiedCCde.Preservation.Callee

/-! Locations of the compiled definitions in a shared translation unit. Later definitions may extend the layout table and reuse earlier imports. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open CdeTop (ProcArgs)

def PreservesLayouts (fn : Function) :=
  ∀ cs c, fn.run { composites := cs } = .ok ((),c) →
    List.IsPrefix cs.toList c.composites.toList

def initArgs : (ps : List CdeTop.Param) → ProcArgs ps
  | [] => ()
  | .base k :: ps => ProcArgs.cons (.base k) ps (k.ofBits 0) (initArgs ps)
  | .array k :: ps => ProcArgs.cons (.array k) ps #[] (initArgs ps)

variable {u : Checked} {p q : LeanCFrontend.Ast.Program} {fs : Array Function} {fn : Function}
    {env : Cde.Dim.Env} {s t : Context} {R S : Relation env} {args : List Native.Actual}

theorem Formals.layouts (h : Formals env R s args S t) : s.composites = t.composites := by
  induction h with
  | nil => rfl
  | scalar _ ih | array _ _ ih => exact ih

theorem Entry.layouts {r : Cde.Scalar} {v : Except Semantics.Fault r.denote}
    (entry : Entry env r R s args v t) (none : NoVariables R) (defined : Defined R) :
    List.IsPrefix s.composites.toList t.composites.toList := by
  obtain ⟨_,_,_,_,formals,code,_,built⟩ := entry.opened
  rw [formals.layouts]
  exact (static code (formals.fixed ⟨defined,fun h => False.elim (none h)⟩) built).layouts

structure EmittedFunction (p : LeanCFrontend.Ast.Program) (fn : Function) (cs : Array Composite) (c : Context) : Prop where
  build : fn.run { composites := cs } = .ok ((),c)
  member : entry fn.name (scalar fn.result) c ∈ p.functions
  imports : ∀ name, Uses c name → Uses { imports := p.functions } name
  layouts : List.IsPrefix c.composites.toList p.composites.toList

def Rendered (u : Checked) (fs : Array Function) :=
  ∀ fn ∈ fs, ∃ cs c, EmittedFunction u.ast fn cs c

theorem EmittedFunction.advance {cs : Array Composite} {name : String} {ty : QualType}
    (loc : EmittedFunction p fn cs s) (more : List.IsPrefix p.composites.toList t.composites.toList) :
    EmittedFunction (linked p name ty t) fn cs s := by
  refine ⟨loc.build,?_,?_,loc.layouts.trans more⟩
  · exact Array.mem_push.mpr (.inl (Array.mem_append.mpr (.inl loc.member)))
  · intro key use
    obtain ⟨prev,mem,same⟩ := loc.imports key use
    exact ⟨prev,Array.mem_push.mpr (.inl (Array.mem_append.mpr (.inl mem))),same⟩

theorem EmittedFunction.last (p : LeanCFrontend.Ast.Program)
    (build : fn.run {composites := p.composites} = .ok ((),t)) :
    EmittedFunction (linked p fn.name (scalar fn.result) t) fn p.composites t := by
  refine ⟨build,Array.mem_push.mpr (.inr rfl),?_,List.prefix_refl _⟩
  rintro key ⟨d,mem,rfl⟩
  cases h : p.functions.any (fun prev => prev.name == d.name && prev.body.isNone && prev.type.same d.type) with
  | false =>
    refine ⟨d,Array.mem_push.mpr (.inl (Array.mem_append.mpr (.inr ?_))),rfl⟩
    exact Array.mem_filter.mpr ⟨mem,by simp [h]⟩
  | true =>
    obtain ⟨prev,old,test⟩ := Array.any_eq_true'.mp h
    exact ⟨prev,Array.mem_push.mpr (.inl (Array.mem_append.mpr (.inl old))),
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1⟩

theorem rendered (compiled : compile fs = .ok u)
    (grow : ∀ f ∈ fs, PreservesLayouts f) : Rendered u fs := by
  suffices ∀ (xs : Array Function) (p : LeanCFrontend.Ast.Program), translate xs = .ok p →
      (∀ f ∈ xs, PreservesLayouts f) → ∀ f ∈ xs, ∃ cs c, EmittedFunction p f cs c from
    this fs u.ast (compiled_ast compiled) grow
  intro xs
  rw [show xs = xs.toList.toArray by simp, ← List.reverse_reverse xs.toList]
  generalize xs.toList.reverse = ys
  induction ys with
  | nil => simp
  | cons last ys ih =>
    rw [List.reverse_cons, show (ys.reverse ++ [last]).toArray = ys.reverse.toArray.push last by
      apply Array.toList_inj.mp; simp]
    let initial := ys.reverse.toArray
    intro p ok all f mem
    rw [translate,Array.foldlM_push] at ok
    cases hx : translate initial with
    | error err =>
      unfold translate at hx
      rw [hx] at ok
      contradiction
    | ok prev =>
      have add : addFunction prev last = .ok p := by
        unfold translate at hx
        rw [hx] at ok
        exact ok
      obtain ⟨d,build,rfl⟩ := addEntry_ok (build := last.run) add
      rcases Array.mem_push.mp mem with old | rfl
      · obtain ⟨cs,c,loc⟩ := ih prev hx (fun f mem => all f (Array.mem_push.mpr (.inl mem))) _ old
        exact ⟨cs,c,loc.advance (all last (Array.mem_push.mpr (.inr rfl)) _ _ build)⟩
      · exact ⟨_,_,EmittedFunction.last prev build⟩

end LeanGen.VerifiedCCde.Preservation
