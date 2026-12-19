import LeanGen.VerifiedCCde.Effects.Counted
import LeanGen.VerifiedCCde.Effects.Local
import LeanGen.VerifiedCCde.Effects.Progress
import LeanGen.VerifiedCCde.Effects.Request
import LeanGen.VerifiedCCde.Effects.While
import LeanGen.VerifiedCCde.KernelCorrectness

/-! Agreement of an effectful kernel with the body in a checked C translation unit. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation VerifiedCC.C VerifiedCC.Logic
open CdeTop (Param ProcArgs)
open Native (actuals dimensions)

variable {E : Family} {S H : Type} {src : Handler E S} {host : Host E H} {rel : S → H → Prop}
    {env : Cde.Dim.Env} {ps : List Param} {r : Cde.Scalar}
    {name : String} {p : Kernel E ps r} {u : Checked}

/-- Construction evidence suffices to prove preservation by induction on Cde operations. -/
theorem Built.correct {R : Relation env} {ρ : Cde.Region} {t : Cde.Ty}
    {a : LeanGen.Effects.Stmt E S env ρ t} {b : Stm ρ t}
    (agree : HandlersAgree src host.handle rel) (d : Built src host.sig R a b) :
    Valid host rel R a b := by
  induction d with
  | core proof => exact .core proof
  | seq _ _ l r => exact .seq l r
  | branch p _ _ l r => exact .branch p l r
  | letL arg _ body => exact .letL arg body
  | newRef arg _ body => exact .newRef arg body
  | newStorage arg _ body => exact .newStorage arg body
  | while_ p _ step => exact .whileLoop p step
  | for_ l r _ body => exact .for_ l r body
  | forFin _ body => exact .forFin body
  | call op args _ body => exact .call agree op args body
  | emit op args => exact .emit agree op args

private theorem specialize_args {sig : Signature E} (ps : List Param) (xs : ProcArgs ps)
    (initial : Array Nat) {s : Context} (dims : s.dimensions.size = initial.size)
    (sizes : ∀ i, env i = (ProcArgs.sizes ps xs initial)[i]?.getD 0)
    {R : Relation env} {a : Body (evaluator E S env) r ps} {b : Body backend r ps}
    (d : Constructed src sig env r ps R a b)
    {final : Context} (built : (bindArgs r ps b).run s = .ok ((),final)) :
    ∃ (T : Relation env) (t : Context) (code : Stm .empty (.scalar r)), Formals env R s (actuals ps xs) T t ∧
      Built src sig T (supply env r ps a xs s.dimensions.size) code ∧
      code.run t = .ok ((),final) := by
  induction ps generalizing s initial R with
  | nil => exact ⟨_,_,b,.nil,d,built⟩
  | cons p ps ih =>
    let pair := ProcArgs.uncons p ps xs
    unfold ProcArgs.sizes at sizes
    rw [ProcArgs.foldl_cons] at sizes
    cases p with
    | base k =>
      let v := formal s (scalar k) (k.width / 8)
      change (parameter (scalar k) s >>= fun x =>
        (bindArgs r ps (b ⟨pure x.1⟩)).run x.2) = _ at built
      rw [scalar_parameter] at built
      rw [Constructed] at d
      obtain ⟨T,t,code,steps,proof,run⟩ := ih pair.2 initial (s := pushParam s v) dims sizes
        (d (fun _ => .ok pair.1) (paramExpr v)) built
      exact ⟨T,t,code,.scalar steps,proof,run⟩
    | array k =>
      let arr := pair.1
      have len : arr.size = env s.dimensions.size := by
        rw [sizes,dims]
        change arr.size = (ProcArgs.sizes ps pair.2 (initial.push arr.size))[initial.size]?.getD 0
        rw [Native.sizes_preserved ps pair.2 (initial.push arr.size) (Array.getElem?_push_size ..)]
        rfl
      let v := formal (pushParam s (formal s word 8)) (ptr (scalar k)) 8
      have inc : (pushArray s k).dimensions.size = s.dimensions.size + 1 := by simp [pushArray]
      have dim' : (pushArray s k).dimensions.size = (initial.push arr.size).size := by
        rw [inc,dims,Array.size_push]
      rw [Constructed] at d
      obtain ⟨T,t,code,steps,proof,run⟩ := ih pair.2 (initial.push arr.size) dim' sizes
        (d (.param s.dimensions.size) (fun _ => .ok (arr.toVector.cast len)) (paramExpr v)) built
      refine ⟨T,t,code,.array len steps,?_,run⟩
      rw [supply,dite_eq_left len,← inc]
      exact proof

/-- Preconditions at entry are the ordinary ABI and storage contract plus
the availability and permission for a single reply at each imported call. -/
def Matches (p : Kernel E ps r) (src : Handler E S) (host : Host E H)
    (rel : S → H → Prop) (u : Checked) (c : Context) (fuel : Nat) : Prop :=
    ∀ (xs : ProcArgs ps) (environment : EnvSpec) (f : Store), f.act.body = functionBody c →
      Inputs f 0 (actuals ps xs) → Ready u ⟨u.source,environment⟩ f →
      Services ⟨u.source,environment⟩ f.mem.next f c host →
      ∀ s i, rel s i → ∀ k stk,
      Observes ⟨u.source,environment⟩ host i fuel (eval src p xs s fuel)
        (fun x j cfg => rel x.2 j ∧
          finished r (fun _ d => Inputs d 0 (actuals ps xs)) Prod.fst k stk x cfg)
        (f.atStmt (functionBody c).body k stk)

def Agrees (fuel : Nat) (name : String) (p : Kernel E ps r) (src : Handler E S)
    (host : Host E H) (rel : S → H → Prop) (u : Checked) : Prop :=
  ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
    Matches p src host rel u c fuel

/-- A single compiled body works for every fuel bound. -/
theorem compile_all (agree : HandlersAgree src host.handle rel)
    (compiled : compile name host.sig p = .ok u) :
    ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      ∀ fuel, Matches p src host rel u c fuel := by
  obtain ⟨c,run,tree⟩ := compile_single (f := function name host.sig p) compiled
  refine ⟨c,tree,?_⟩
  intro fuel xs environment f body args pre svc h i hi k stk
  let M : Session := ⟨⟨u.source,environment⟩,rfl,f.mem.next,f,c,pre.session tree⟩
  have fit : LayoutsFit M.root M.world M.final := by
    change ∀ v ∈ c.locals, localFits (u.source.comps f.act.unit) v
    rw [pre.layouts tree]
    exact entry_fits (fs := #[function name host.sig p]) compiled tree
  have given : Supplied M.base M.root 0 (actuals ps xs) := by
    apply args.supplied
    intro b blk present
    exact Nat.lt_of_not_ge fun le => by
      rw [pre.activation.memory.bounded b le] at present
      cases present
  obtain ⟨R,s,b,formals,proof,built⟩ := specialize_args ps xs #[] (s := {}) rfl (fun _ => rfl)
    (p.construction S src host.sig (dimensions ps xs)) run
  have valid := proof.correct agree
  have dom := formals.domain (M := M) given
  obtain ⟨params,none,eq⟩ := formals.initial
  have start := formals.block
  have grow := valid.growth dom.fixed built
  have area : Span M [] s (restored s M.final) := by
    refine ⟨⟨by simp [Older,start],grow.table none params body,fun _ h => h,?_⟩,fit,?_⟩
    · simp [restored,start]
    · rw [show M.layouts = c.composites from pre.layouts tree]
      exact List.prefix_refl _
  have inside : Growth (inner s) M.final := by rw [eq]; exact grow
  obtain ⟨act,mem,ids,alloc,entry⟩ := dom.enter (st := ()) (f := M.root) inside area
    ⟨⟨.start pre.activation,.refl ..⟩,trivial⟩
  have step := valid.runs svc (dom.withScope M.final ids).captured
    (by rw [eq]; exact built) area.nested (.scalar r) () h i hi _ entry [] (.endBlock ids k) stk
  rw [show emitted (inner s) c = c.block.statements.toList by simp [emitted,inner],
    List.append_nil] at step
  suffices all : Checks M.world host i (evaluate src p xs h)
      (fun x j cfg => rel x.2 j ∧
        finished r (fun _ d => Inputs d 0 (actuals ps xs)) Prod.fst k stk x cfg)
      (f.atStmt (functionBody c).body k stk) from all fuel
  apply Checks.of_exec
  refine exec_block alloc (.done ?_)
  refine Checks.bind (f := fun x => pure (x.1,x.2.2)) step ?_
  rintro x j _ ⟨related,g,n,rep,post,rfl⟩
  exact Checks.ok ⟨related,g,n,ids,rep,(post.1.1.2.supplied given).inputs,rfl⟩

/-- Every supported construction preserves its ordered requests and replies.
Success preserves the result, related handler states and read-only inputs.
Exhausting fuel witnesses a C prefix up to the next enabled loop body. -/
theorem compile_correct (agree : HandlersAgree src host.handle rel)
    (compiled : compile name host.sig p = .ok u) :
    ∀ fuel, Agrees fuel name p src host rel u := by
  obtain ⟨c,tree,all⟩ := compile_all agree compiled
  exact fun fuel => ⟨c,tree,all fuel⟩

/-- If every fuel bound is exhausted, the same compiled body admits an
infinite execution obeying the handler. No termination hypothesis is needed. -/
theorem compile_infinite (agree : HandlersAgree src host.handle rel)
    (compiled : compile name host.sig p = .ok u)
    {xs : ProcArgs ps} {s : S} {i : H} (hi : rel s i)
    (timeouts : ∀ fuel, (eval src p xs s fuel).out = .error .timeout) :
    ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      ∀ (environment : EnvSpec) (f : Store), f.act.body = functionBody c →
        Inputs f 0 (actuals ps xs) → Ready u ⟨u.source,environment⟩ f →
        Services ⟨u.source,environment⟩ f.mem.next f c host →
        ∀ k stk, Infinite ⟨u.source,environment⟩ host i (f.atStmt (functionBody c).body k stk) := by
  obtain ⟨c,tree,all⟩ := compile_all agree compiled
  refine ⟨c,tree,?_⟩
  intro env f body args pre svc k stk
  exact Checks.infinite (a := evaluate src p xs s)
    (fun n => all n xs env f body args pre svc s i hi k stk) timeouts

end LeanGen.VerifiedCCde.Effects
