import LeanGen.CdeTop.Writable
import LeanGen.CdeTop.Link
import LeanGen.CdeTop.KernelModule

/-! Projecting a recorded kernel onto its underlying tagless-final interpreter. -/

set_option autoImplicit false

namespace LeanGen.CdeTop.Link

/-- Validation depends only on the recorded definitions. The source and native
symbols can carry different values for those definitions. -/
theorem contains_eq {S T : List Param → Cde.Scalar → Type} {scope : List Prototype}
    (source : Symbols (Symbol S) scope) (native : Symbols (Symbol T) scope)
    (same : ∀ {p} (i : Declared scope p), (source i).definition = (native i).definition) :
    contains (Symbols.entries scope source) = contains (Symbols.entries scope native) := by
  funext key
  induction scope with
  | nil => simp [Symbols.entries,contains_empty]
  | cons p tail ih =>
    have prior := ih (fun {_} i => source (.there i)) (fun {_} i => native (.there i))
      (fun i => same (.there i))
    simpa only [contains,Symbols.entries,Array.any_push,same (.here (p := p))] using
      congrArg (· || (p.name == key.name && (native .here).definition == key)) prior

private def Projects {α : Type} (a : Recorded α) (b : α) : Prop := ∀ s, a.lower s = b
private def projections (C : Cde) (vars : Variables C) : Cde.Relation (backend C vars) C where
  exp _ _ := Projects
  stm _ _ := Projects

private theorem project1 {α β : Type} (f : α → β) {a : Recorded α} {x} (h : Projects a x) (s : Scope) :
    f (a.lower s) = f x := congrArg f (h s)
private theorem project2 {α β γ : Type} (f : α → β → γ) {a : Recorded α} {b : Recorded β} {x y}
    (h : Projects a x) (j : Projects b y) (s : Scope) : f (a.lower s) (b.lower s) = f x y := by rw [h s, j s]
private theorem project3 {α β γ δ : Type} (f : α → β → γ → δ) {a : Recorded α} {b : Recorded β}
    {c : Recorded γ} {x y z} (h : Projects a x) (j : Projects b y) (k : Projects c z) (s : Scope) :
    f (a.lower s) (b.lower s) (c.lower s) = f x y z := by rw [h s, j s, k s]

private theorem project_init {C : Cde} {vars : Variables C} {σ : Cde.Region} {t : Cde.Ty} {a b}
    (h : Cde.Relation.Initializers (projections C vars) σ (t := t) a b) : Projects (initializer a) b := by
  induction h with
  | value hx => exact project1 _ hx
  | last _ ih => exact project1 _ ih
  | cons _ _ ih jh => exact project2 _ ih jh
  | array h ih =>
    intro s
    apply congrArg Cde.Initializer.array
    funext i
    simpa [Vector.getElem_ofFn] using ih i s

local macro "project_op" : tactic => `(tactic| (
  repeat' intro _
  first | rfl | (apply project1 <;> assumption) | (apply project2 <;> assumption) | (apply project3 <;> assumption)))

private theorem projection_laws (C : Cde) (vars : Variables C) : (projections C vars).Laws where
  num := by intro σ k; constructor <;> project_op
  sizeOps := by
    intro σ
    constructor <;> first
      | project_op
      | (intro policy a b h x y j u v l s
         exact project3 (fun a b c => C.sizeOps.add a b c policy) h j l s)
      | (intro policy a b h x y j u v l s
         exact project3 (fun a b c => C.sizeOps.mul a b c policy) h j l s)
  convert := by project_op
  mod := by project_op
  math := by project_op
  bitwise := by project_op
  and := by project_op
  or := by project_op
  cond := by project_op
  check := by project_op
  dim := by project_op
  fin := by project_op
  checkFin := by project_op
  forFin := by
    intro σ n a b h s
    apply congrArg (C.forFin n)
    funext x
    exact h (fun _ => rfl) s.next
  arrayGet' := by project_op
  borrow := by project_op
  load := by project_op
  store := by project_op
  fieldAddr := by
    intro σ s t r f a b h
    exact project1 (fun p => C.fieldAddr p f) h
  elementAddr := by project_op
  unit := by project_op
  seq := by project_op
  if_ := by project_op
  letL := by
    intro σ t u hv a b h f g j s
    change C.letL (a.lower s) _ = _
    rw [h s]
    exact congrArg (C.letL b) (funext fun _ => j (fun _ => rfl) s.next)
  newRef := by
    intro σ t u hv lt lu
    dsimp only
    intro a b h f g j s
    change C.newRef (a.lower s) _ = _
    rw [h s]
    exact congrArg (C.newRef b) (funext fun _ => j (fun _ => rfl) s.next)
  newStorage := by
    intro σ t u base lt lu
    dsimp only
    intro a b h f g j s
    change C.newStorage ((initializer a).lower s) _ = _
    rw [project_init h s]
    exact congrArg (C.newStorage b) (funext fun _ => j (fun _ => rfl) s.next)
  weaken := by project_op
  for_ := by
    intro σ a b h x y j f g l s
    change C.for_ (a.lower s) (x.lower s) _ = _
    rw [h s, j s]
    exact congrArg (C.for_ b y) (funext fun _ => l (fun _ => rfl) s.next)
  while_ := by project_op
  ret := by project_op

private def procedureProjection (C : CdeTop) (vars : Variables C.toCde) (link : Bind C) :
    Operations.Relation (top C vars @link).toOperations C.toOperations where
  toRelation := projections C.toCde vars
  proc _ _ := Projects
  symbol _ _ a b := a.value = b

private theorem project_call {C : CdeTop} {vars : Variables C.toCde} {link : Bind C}
    {σ : Cde.Region} {r : Cde.Scalar} (ps : List Param) {a : Recorded (Call (C.Exp σ) r ps)} {b}
    (h : Projects a b) :
    (procedureProjection C vars @link).calls σ r ps (call ps a) b := by
  induction ps with
  | nil => exact h
  | cons p rest ih =>
    cases p with
    | base k => intro x y j; exact ih (fun s => congr (h s) (j s))
    | array k => intro n x y j; exact ih (fun s => congr (congrFun (h s) n) (j s))

private theorem procedureProjection_laws (C : CdeTop) (vars : Variables C.toCde) (link : Bind C) :
    (procedureProjection C vars @link).Laws where
  toLaws := projection_laws C.toCde vars
  procBody := by intro r a b h; exact project1 _ h
  argBase := by
    intro k r ps hint a b h s
    apply congrArg (C.argBase hint)
    funext x
    exact h (fun _ => rfl) s.next
  argArray := by
    intro k r ps hint a b h s
    apply congrArg (fun f => C.argArray .read hint @f)
    funext n x
    exact h n (fun _ => rfl) ⟨s.level+1,s.arrays+1⟩
  call := by
    intro σ ps r a b h
    apply project_call
    exact fun _ => congrArg (fun s => @C.call _ _ σ s) h

/-- Lowering a checked kernel through the recording linker at any scope gives its direct
interpretation on the underlying backend, for every object operation and binder. -/
theorem lower_kernel {ps : List Param} {r : Cde.Scalar} (p : Kernel ps r)
    (C : CdeTop) (vars : Variables C.toCde) (link : Bind C) (scope : Scope) :
    (p (top C vars @link)).lower scope = p C :=
  (p.construction _ _ (procedureProjection C vars @link)).preserves (procedureProjection_laws C vars @link) scope

/-- Opening a writable binder commutes with projecting its checked body. -/
theorem lower_mutArrayBody {k r : Cde.Scalar} (p : MutArrayKernel k r)
    (C : CdeTop) (vars : Variables C.toCde) (link : Bind C) (scope : Scope) (level : Nat)
    {n : Cde.Dim} {σ : Cde.Region} (x : C.Exp σ (.ptr (.array n (.scalar k)) σ)) :
    (p.body (top C vars @link) (.here (bound level x))).lower scope = p.body C (.here x) := by
  let R := procedureProjection C vars @link
  have d := p.construction _ _ R n σ (bound level x) x
  exact d.interpret (procedureProjection_laws C vars @link)
    (Operations.Relation.Assumptions.bind (R := R) ⟨id, id⟩ (fun _ => rfl)) scope

/-- Projection also commutes with a body that calls any of the earlier definitions. -/
theorem lower_open {scope : List Prototype} {ps : List Param} {r : Cde.Scalar} (p : OpenKernel scope ps r)
    {C : CdeTop} {vars : Variables C.toCde} {link : Bind C}
    (symbols : Symbols (Symbol C.Symbol) scope) (atScope : Scope) :
    (p.build (top C vars @link) symbols).lower atScope =
      p.build C (fun {_} i => (symbols i).value) := by
  let R := procedureProjection C vars @link
  have d := p.construction _ _ R @symbols (fun {_} i => (symbols i).value) (fun _ => rfl)
  exact d.preserves (procedureProjection_laws C vars @link) atScope
private theorem writes_lower {C : CdeTop} {vars : Variables C.toCde} {link : Bind C}
    {R : Operations.Relation (top C vars @link) C} {ps : List Param} {k r : Cde.Scalar}
    {a : Recorded (C.Proc ps r (some k))} {b : C.Proc ps r (some k)}
    (d : Operations.Writes R ps a b) :
    R.Assumptions (procedureProjection C vars @link) → Projects a b := by
  induction d with
  | scalar hint _ ih =>
    intro h s
    apply congrArg (C.argBase hint)
    funext x
    exact ih (h.bind (fun _ => rfl)) s.next
  | array hint _ ih =>
    intro h s
    apply congrArg (fun f => C.argArray .read hint @f)
    funext n x
    exact ih n (h.bind (fun _ => rfl)) ⟨s.level+1,s.arrays+1⟩
  | output hint body =>
    intro h s
    apply congrArg (fun f => C.argArray .write hint @f)
    funext n x
    exact (body n x.home x.path).interpret (procedureProjection_laws C vars @link)
      (h.bind (fun _ => rfl)) ⟨s.level+1,s.arrays+1⟩

/-- Recording a writable procedure for validation leaves its interpretation unchanged. -/
theorem lower_writable {ps : List Param} {k r : Cde.Scalar}
    {p : (C : CdeTop) → C.Proc ps r (some k)} (built : BuiltWritable p)
    (C : CdeTop) (vars : Variables C.toCde) (link : Bind C) (scope : Scope) :
    (p (top C vars @link)).lower scope = p C :=
  writes_lower (built _ _ (procedureProjection C vars @link)) ⟨id,id⟩ scope

end LeanGen.CdeTop.Link
