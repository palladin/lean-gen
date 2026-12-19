import LeanGen.VerifiedCCde.KernelCorrectness

/-! Writable procedures may consume any list of read-only inputs before
binding the caller's result buffer. This includes codecs and SDR kernels. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open VerifiedCC.C Preservation
open Native (actuals)
open CdeTop (Param ProcArgs BuiltWritable)

variable {name : String} {ps : List Param} {k r : Cde.Scalar} {u : Checked}
    {p : (C : CdeTop) → C.Proc ps r (some k)}

def WritableAgrees (u : Checked) (name : String) (ps : List Param) (k r : Cde.Scalar)
    (eval : ProcArgs ps → Array k.denote → Except Semantics.Fault (r.denote × Array k.denote)) :=
  ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
    ∀ (xs : ProcArgs ps) (ys : Array k.denote) (E : EnvSpec) (f : Store) data,
      f.act.body = functionBody c → ReadOnly f.mem.next data f 0 (actuals ps xs) →
      Mutable f (afterInputs 0 (actuals ps xs)) k ys data → Ready u ⟨u.source,E⟩ f →
      BodyRuns ⟨u.source,E⟩ (functionBody c) f (eval xs ys) r Prod.fst
        (fun x d => Inputs d 0 (actuals ps xs) ∧ Mutable d (afterInputs 0 (actuals ps xs)) k x.2 data)

/-- Successful C compilation also implies that the same procedure passes
the Lean interpreter's linker. Its result includes the updated buffer. -/
theorem compileWritable_correct (built : BuiltWritable p)
    (compiled : compileWritable name p = .ok u) :
    ∃ fn, Semantics.runProc name p = .ok fn ∧
      WritableAgrees u name ps k r (Semantics.applyWritable ps fn) := by
  unfold compileWritable procedure at compiled
  obtain ⟨fn,proc,ok⟩ := CdeTop.exists_of_bind_eq_ok compiled
  obtain ⟨⟨⟩,valid,eq⟩ := CdeTop.exists_of_bind_eq_ok proc
  cases eq
  obtain ⟨c,code,tree⟩ := compile_single ok
  change ((p top).lower {}).run {} = .ok ((),c) at code
  unfold top at valid code
  rw [CdeTop.Link.lower_writable built] at code
  obtain ⟨fn,linked,derives⟩ := Semantics.runProc_writable built valid
  refine ⟨fn,linked,c,tree,?_⟩
  intro xs ys E f data body inputs output pre
  let M : Session := ⟨⟨u.source,E⟩,rfl,f.mem.next,f,c,pre.session tree⟩
  obtain ⟨a,derivation,eval⟩ := derives xs ys (empty _)
  rw [eval]
  have entry := openWritable ps xs ys #[] (s := {}) rfl (fun _ => rfl) derivation code
  have table := pre.layouts tree
  refine entry.runs (M := M) (cs := #[]) inputs output pre.activation rfl body
    (by change c.composites.toList <+: (u.source.comps f.act.unit).toList
        rw [table]; exact List.prefix_refl _) ?_
  change ∀ v ∈ c.locals, localFits (u.source.comps f.act.unit) v
  rw [table]
  exact entry_fits ok tree

theorem compileWritable_iff (built : BuiltWritable p)
    (compiled : compileWritable name p = .ok u) :
    ∃ fn, Semantics.runProc name p = .ok fn ∧
      ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
        ∀ (xs : ProcArgs ps) (ys : Array k.denote) (E : EnvSpec) (f : Store) data,
          f.act.body = functionBody c → ReadOnly f.mem.next data f 0 (actuals ps xs) →
          Mutable f (afterInputs 0 (actuals ps xs)) k ys data → Ready u ⟨u.source,E⟩ f → ∀ out,
          Semantics.applyWritable ps fn xs ys = out ↔
            BodyRuns ⟨u.source,E⟩ (functionBody c) f out r Prod.fst
              (fun x d => Inputs d 0 (actuals ps xs) ∧
                Mutable d (afterInputs 0 (actuals ps xs)) k x.2 data) := by
  obtain ⟨fn,linked,c,tree,run⟩ := compileWritable_correct built compiled
  refine ⟨fn,linked,c,tree,?_⟩
  intro xs ys E f data body inputs output pre out
  have proof := run xs ys E f data body inputs output pre
  exact ⟨fun eq => eq ▸ proof, fun h =>
    proof.unique h (fun _ _ _ eq a b => Prod.ext eq (a.2.unique b.2))⟩

/-- Transfer a specification of the semantic procedure to the C result,
including any unchanged tail of the caller's buffer. -/
theorem compileWritable_spec (built : BuiltWritable p)
    (compiled : compileWritable name p = .ok u)
    (spec : ProcArgs ps → Array k.denote → r.denote × Array k.denote)
    (correct : ∀ fn, Semantics.runProc name p = .ok fn →
      ∀ xs ys, Semantics.applyWritable ps fn xs ys = .ok (spec xs ys)) :
    WritableAgrees u name ps k r (fun xs ys => .ok (spec xs ys)) := by
  obtain ⟨fn,linked,proof⟩ := compileWritable_correct built compiled
  rw [show (fun xs ys => Except.ok (ε := Semantics.Fault) (spec xs ys)) =
      Semantics.applyWritable ps fn from
    funext fun xs => funext fun ys => (correct fn linked xs ys).symm]
  exact proof

end LeanGen.VerifiedCCde
