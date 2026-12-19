import LeanGen.VerifiedCCde.Preservation.BufferBody
import LeanGen.VerifiedCCde.Preservation.Outcome

/-! Cde semantics and the open C semantics of the checked translation unit. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open LeanCFrontend.Ast VerifiedCC.C Preservation

/-- At the body boundary the caller has bound the arguments, the activation
belongs to the compiled unit, and the host provides the imported services.
A stand-alone translation unit contains its imports followed by the entry. -/
structure Ready (u : Checked) (w : World) (f : Store) : Prop where
  unit : f.act.unit = 0
  activation : Activation f.mem.next f
  host : Runtime w f.mem.next f { imports := u.ast.functions.pop }

variable {u : Checked} {E : EnvSpec} {f : Store} {c : Context} {name : String} {ty : QualType}

theorem Ready.session (h : Ready u ⟨u.source,E⟩ f)
    (tree : u.ast = program (c.imports.push (entry name ty c)) c.composites) :
    Runtime ⟨u.source,E⟩ f.mem.next f c := by
  have host := h.host
  rw [tree] at host
  simp only [program,Array.pop_push] at host
  exact ⟨host.abort,host.service⟩

theorem Ready.layouts (h : Ready u ⟨u.source,E⟩ f)
    (tree : u.ast = program (c.imports.push (entry name ty c)) c.composites) :
    u.source.comps f.act.unit = c.composites := by
  rw [h.unit]
  change u.ast.composites = _
  rw [tree]
  rfl

/-- No runtime contract is needed when the translation unit has no imports. -/
theorem Ready.noImports (single : u.ast.functions.size = 1) (unit : f.act.unit = 0)
    (act : Activation f.mem.next f) : Ready u ⟨u.source,E⟩ f :=
  ⟨unit,act,Runtime.empty (by
    change u.ast.functions.pop = #[]
    apply Array.eq_empty_of_size_eq_zero
    simp [single])⟩

/-- For every standalone Cde kernel, successful compilation gives agreement
with VerifiedCC's C semantics on every input. Successful execution preserves
read-only arguments. Bounds faults abort and divergence gives an infinite
execution. No kernel-specific proof is required. -/
theorem compileKernel_correct {ps : List CdeTop.Param} {r : Cde.Scalar} {p : CdeTop.Kernel ps r}
    (compiled : compileKernel name p = .ok u) : Agrees name p u (Ready u) := by
  obtain ⟨c,tree,all⟩ := kernel_entry compiled
  refine ⟨c,tree,?_⟩
  intro xs E f body args pre
  let M : Session := ⟨⟨u.source,E⟩,rfl,f.mem.next,f,c,pre.session tree⟩
  have table := pre.layouts tree
  have fit : LayoutsFit M.root M.world M.final := by
    change ∀ v ∈ c.locals, localFits (u.source.comps f.act.unit) v
    rw [table]
    exact entry_fits (fs := #[kernel name p]) compiled tree
  refine (all xs).runs (M := M) (args.supplied ?_) pre.activation body table fit
  intro b blk present
  exact Nat.lt_of_not_ge fun le => by
    rw [pre.activation.memory.bounded b le] at present
    cases present

/-- Exact agreement for each outcome of the C body, including a bounds
fault or divergence. The result is decoded at its Cde scalar type. -/
theorem compileKernel_iff {ps : List CdeTop.Param} {r : Cde.Scalar} {p : CdeTop.Kernel ps r}
    (compiled : compileKernel name p = .ok u) :
    ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      ∀ (xs : CdeTop.ProcArgs ps) (E : EnvSpec) (f : Store), f.act.body = functionBody c →
        Inputs f 0 (Native.actuals ps xs) → Ready u ⟨u.source,E⟩ f → ∀ out,
        Semantics.evalKernel p xs = out ↔ BodyRuns ⟨u.source,E⟩ (functionBody c) f out r id
          (fun _ d => Inputs d 0 (Native.actuals ps xs)) := by
  obtain ⟨c,tree,run⟩ := compileKernel_correct compiled
  exact ⟨c,tree,fun xs E f body args pre => (run xs E f body args pre).scalar_iff⟩

/-- A proof about the Lean evaluator transfers to the checked C function. -/
theorem compileKernel_spec {ps : List CdeTop.Param} {r : Cde.Scalar} {p : CdeTop.Kernel ps r}
    (compiled : compileKernel name p = .ok u)
    (spec : CdeTop.ProcArgs ps → r.denote)
    (correct : ∀ xs, Semantics.evalKernel p xs = .ok (spec xs)) :
    ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      ∀ (xs : CdeTop.ProcArgs ps) (E : EnvSpec) (f : Store), f.act.body = functionBody c →
        Inputs f 0 (Native.actuals ps xs) → Ready u ⟨u.source,E⟩ f →
        BodyRuns ⟨u.source,E⟩ (functionBody c) f (.ok (spec xs)) r id
          (fun _ d => Inputs d 0 (Native.actuals ps xs)) := by
  obtain ⟨c,tree,run⟩ := compileKernel_iff compiled
  exact ⟨c,tree,fun xs E f body args pre => (run xs E f body args pre _).mp (correct xs)⟩

/-- The mutable entry point also preserves the identity of the caller's
buffer and relates its final contents to the array returned by runMutArray. -/
theorem compileMutArray_correct {k r : Cde.Scalar} {p : CdeTop.MutArrayKernel k r}
    (compiled : compileMutArray name p = .ok u) : AgreesMutable name p u (Ready u) := by
  obtain ⟨c,tree,code,all⟩ := mutable_entry compiled
  refine ⟨c,tree,?_⟩
  intro xs E f data body _ arg pre
  let M : Session := ⟨⟨u.source,E⟩,rfl,f.mem.next,f,c,pre.session tree⟩
  have table := pre.layouts tree
  refine bufferRuns (M := M) (p := p) code all arg pre.activation rfl body table ?_
  change ∀ v ∈ c.locals, localFits (u.source.comps f.act.unit) v
  rw [table]
  unfold compileMutArray compileWritable at compiled
  simp only [bind,Except.bind] at compiled
  split at compiled
  · contradiction
  · exact entry_fits compiled tree

/-- Exact agreement for the returned scalar and the contents of the
original mutable buffer. -/
theorem compileMutArray_iff {k r : Cde.Scalar} {p : CdeTop.MutArrayKernel k r}
    (compiled : compileMutArray name p = .ok u) :
    ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      ∀ (xs : Array k.denote) (E : EnvSpec) (f : Store) data, f.act.body = functionBody c →
        Mutable f 0 k xs data → Ready u ⟨u.source,E⟩ f → ∀ out,
        Semantics.runMutArray p xs = out ↔ BodyRuns ⟨u.source,E⟩ (functionBody c) f out r
          Prod.fst (fun x d => Mutable d 0 k x.2 data) := by
  obtain ⟨c,tree,run⟩ := compileMutArray_correct compiled
  refine ⟨c,tree,?_⟩
  intro xs E f data body arg pre
  exact (run xs E f data body pre.activation.memory arg pre).mutable_iff

/-- A functional specification of an in-place kernel determines the C
return value and every element written back to the caller. -/
theorem compileMutArray_spec {k r : Cde.Scalar} {p : CdeTop.MutArrayKernel k r}
    (compiled : compileMutArray name p = .ok u)
    (spec : Array k.denote → r.denote × Array k.denote)
    (correct : ∀ xs, Semantics.runMutArray p xs = .ok (spec xs)) :
    ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      ∀ (xs : Array k.denote) (E : EnvSpec) (f : Store) data, f.act.body = functionBody c →
        Mutable f 0 k xs data → Ready u ⟨u.source,E⟩ f →
        BodyRuns ⟨u.source,E⟩ (functionBody c) f (.ok (spec xs)) r
          Prod.fst (fun x d => Mutable d 0 k x.2 data) := by
  obtain ⟨c,tree,run⟩ := compileMutArray_iff compiled
  exact ⟨c,tree,fun xs E f b body arg pre => (run xs E f b body arg pre _).mp (correct xs)⟩

end LeanGen.VerifiedCCde
