import LeanGen.VerifiedCCde.Preservation.RecordStores

/-! Compositional initializer evaluation. Pending stores use only values that remain available after the last operand has run. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim ByValue FieldType)
open CdeTop.Operations (Derives)
open Storage

abbrev SourceInit (env : Dim.Env) (ρ : Region) (t : Ty) := Cde.Initializer ((Source env).Exp ρ) t
abbrev TargetInit (ρ : Region) (t : Ty) := Cde.Initializer (Exp ρ) t

abbrev initial {env : Dim.Env} {ρ : Region} {t : Ty} (a : SourceInit env ρ t)
    (st : ρ.denoteIn env) := Semantics.evalInitializer (env := env) (memory := Unit) st a

abbrev object {ρ : Region} {t : Ty} (b : TargetInit ρ t) : Build ObjectInit :=
  initializers b >>= Init.finish

inductive InitResult (env : Dim.Env) (M : Session) (Γ : Atlas) (cut : Nat) (f : Store) :
    (t : Ty) → t.denoteIn env → Init → Prop where
  | object {t : Ty} {x : t.denoteIn env} {a : ObjectInit}
      (ready : Prepared (env := env) M Γ cut f t x a) :
    InitResult env M Γ cut f t x (.object a)
  | fields {name : String} {t rest : Ty} {x : (Ty.member name t rest).denoteIn env}
      {xs : List ObjectInit} (members : Members env M Γ cut f (.member name t rest) x xs) :
    InitResult env M Γ cut f (.member name t rest) x (.fields xs)

def Initial {env : Dim.Env} (R : Relation env) {ρ : Region} {t : Ty}
    (a : SourceInit env ρ t) (b : TargetInit ρ t) : Prop :=
  ∀ ⦃M Γ s u names P j cut⦄, Domain M Γ ρ R s names P →
    initializers b s = .ok (j,u) → Span M names s u → u.locals.size ≤ cut → ∀ st,
    Evaluation M.world M.base (HoldsState env M Γ ρ P st) s u (initial a st)
      (fun f x => InitResult env M Γ cut f t x j)

variable {env : Dim.Env} {M : Session} {Γ : Atlas} {R : Relation env}
    {ρ : Region} {t : Ty} {s d u : Context} {names : List String} {P : Assertion}
    {a : SourceInit env ρ t} {b : TargetInit ρ t} {j : Init} {obj : ObjectInit} {cut : Nat}

theorem Evaluation.adjust {α : Type} {w : World} {base : Nat}
    {x : Except Semantics.Fault α} {V W : Meaning α}
    (h : Evaluation w base P s d x V) (size : d.locals.size = u.locals.size)
    (same : d.block.statements = u.block.statements)
    (fn : ∀ f y, Durable base d V f y → W f y) :
    Evaluation w base P s u x W := by
  obtain ⟨le,code,app,run⟩ := h
  refine ⟨size ▸ le,code,by unfold Appends; rw [← same]; exact app,?_⟩
  intro f pre tail k stk
  refine (run f pre tail k stk).mono ?_
  rintro y _ ⟨g,eq,post,keep,val⟩
  exact ⟨_,eq,post,keep,fun h keeps => fn h y (val.advance (by rw [size]; exact keeps) (Nat.le_refl _))⟩

theorem finish_static (ok : j.finish d = .ok (obj,u)) :
    d.locals.size = u.locals.size ∧ d.block.statements = u.block.statements := by
  cases j with
  | object => cases ok; exact ⟨rfl,rfl⟩
  | fields =>
    obtain ⟨_,_,_,rfl⟩ := recordInit_ok ok
    exact ⟨rfl,rfl⟩

theorem InitResult.finish {f : Store} {x : t.denoteIn env}
    (h : InitResult env M Γ cut f t x j) (ok : j.finish d = .ok (obj,u))
    (le : List.IsPrefix u.composites.toList Γ.layouts.toList) :
    Prepared (env := env) M Γ cut f t x obj := by
  cases h with
  | object ready => cases ok; exact ready
  | fields data => exact Prepared.record data ok le

theorem Initial.finish (h : Initial R a b) (dom : Domain M Γ ρ R s names P)
    (built : object b s = .ok (obj,u)) (space : Span M names s u)
    (le : u.locals.size ≤ cut) (st : ρ.denoteIn env) :
    Evaluation M.world M.base (HoldsState env M Γ ρ P st) s u (initial a st)
      (fun f x => Prepared (env := env) M Γ cut f t x obj) := by
  obtain ⟨j,d,first,last⟩ := bind_ok built
  have grow := Builds.finish j last
  obtain ⟨size,eq⟩ := finish_static last
  exact (h dom first (space.left grow) (Nat.le_trans grow.size le) st).adjust size eq
    fun _ _ val => val.now.finish last (by rw [← dom.unit]; exact space.layouts)

theorem Initial.value [plain : ByValue t] {x y} (arg : Derives R (.exp ρ t) x y) :
    Initial R (ρ := ρ) (.value x) (.value y) := by
  intro M Γ s u names P j cut dom built space le st
  rw [initializers] at built
  obtain ⟨e,_,first,last⟩ := bind_ok built
  cases last
  rw [initial,Semantics.evalInitializer]
  exact (dom.expression arg first space st).adjust rfl rfl
    (fun _ _ val => .object (Prepared.atom plain (fun g keep => val g (keep.restrict le))))

theorem Initial.last {name : String} [field : FieldType t] (h : Initial R a b) :
    Initial R (.last (name := name) a) (.last b) := by
  intro M Γ s u names P j cut dom built space le st
  rw [initializers] at built
  obtain ⟨x,d,first,tail⟩ := bind_ok built
  obtain ⟨obj,endCtx,last,eq⟩ := bind_ok tail
  cases eq
  have code : object b s = .ok (obj,u) := by
    change (initializers b s >>= fun x => x.1.finish x.2) = _
    rw [first]; exact last
  rw [initial,Semantics.evalInitializer]
  exact (h.finish dom code space le st).map (fun x => (x,()))
    fun _ _ value => .fields (.cons field value .nil)

theorem Initial.cons {name next : String} {head rest : Ty} [field : FieldType t]
    {x : SourceInit env ρ (.member next head rest)} {y : TargetInit ρ (.member next head rest)}
    (arg : Derives R (.init ρ t) a b)
    (tail : Derives R (.init ρ (.member next head rest)) x y)
    (l : Initial R a b) (r : Initial R x y) :
    Initial R (.cons (name := name) a x) (.cons b y) := by
  intro M Γ s u names P j cut dom built space le st
  rw [initializers] at built
  obtain ⟨obj,d,first,more⟩ := bind_ok built
  obtain ⟨a',o,finish,more⟩ := bind_ok more
  obtain ⟨result,z,last,eq⟩ := bind_ok more
  cases result with
  | object => cases eq
  | fields fields =>
    cases eq
    have grow : Growth s d := static arg dom.fixed first
    have left := grow.trans (Builds.finish obj finish)
    have right : Growth o u := static tail dom.fixed last
    have code : object b s = .ok (a',o) := by
      change (initializers b s >>= fun x => x.1.finish x.2) = _
      rw [first]; exact finish
    have lh := l.finish dom code (space.left right) (Nat.le_trans right.size le) st
    have rh := r (dom.advance left) last (space.right left) le st
    rw [initial,Semantics.evalInitializer]
    refine lh.pair rh Prod.mk ?_
    intro _ _ _ val uniform
    cases uniform with
    | fields data => exact .fields (.cons field val data)

theorem object_shape (d : Derives R (.init ρ t) a b) (fixed : Fixed R) : Builds (object b) :=
  Builds.bind (static d fixed) Builds.finish

def Elements (env : Dim.Env) (M : Session) (Γ : Atlas) (cut : Nat) (t : Ty) {n : Nat}
    (cells : Vector ObjectInit n) : Meaning (Vector (t.denoteIn env) n) :=
  fun f xs => ∀ i : Fin n, Prepared (env := env) M Γ cut f t xs[i] cells[i]

theorem Elements.push {n : Nat} {cells : Vector ObjectInit n} {xs : Vector (t.denoteIn env) n}
    {f : Store} {x : t.denoteIn env}
    (l : Elements env M Γ cut t cells f xs)
    (r : Prepared (env := env) M Γ cut f t x obj) :
    Elements env M Γ cut t (cells.push obj) f (xs.push x) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using r
  | cast j => simpa using l j

theorem Initial.vector {n : Nat} {a : Fin n → SourceInit env ρ t} {b : Fin n → TargetInit ρ t}
    (all : ∀ i, Derives R (.init ρ t) (a i) (b i)) (each : ∀ i, Initial R (a i) (b i))
    {cells : Vector ObjectInit n} (dom : Domain M Γ ρ R s names P)
    (built : Vector.ofFnM (fun i => object (b i)) s = .ok (cells,u))
    (space : Span M names s u) (le : u.locals.size ≤ cut) (st : ρ.denoteIn env) :
    Evaluation M.world M.base (HoldsState env M Γ ρ P st) s u
      (Vector.ofFnM (fun i => initial (a i) st)) (Elements env M Γ cut t cells) := by
  induction n generalizing u with
  | zero =>
    rw [Vector.ofFnM_zero] at built ⊢
    cases built
    exact .immediate (fun _ _ _ _ i => Fin.elim0 i)
  | succ n ih =>
    rw [Vector.ofFnM_succ] at built ⊢
    obtain ⟨front,d,first,tail⟩ := bind_ok built
    obtain ⟨last,o,final,eq⟩ := bind_ok tail
    cases eq
    have left : Growth s d := Builds.ofFn (f := fun i : Fin n => object (b i.castSucc))
      (fun i => object_shape (all _) dom.fixed) first
    have right := object_shape (all _) dom.fixed final
    have l := ih (a := fun i => a i.castSucc) (b := fun i => b i.castSucc)
      (fun i => all _) (fun i => each _) first (space.left right) (Nat.le_trans right.size le)
    have r := (each _).finish (dom.advance left) final (space.right left) le st
    exact l.pair r Vector.push (fun _ _ _ p q => Elements.push p q)

theorem Initial.array {n : Nat}
    {a : Fin (n+1) → SourceInit env ρ t} {b : Fin (n+1) → TargetInit ρ t}
    (all : ∀ i, Derives R (.init ρ t) (a i) (b i)) (each : ∀ i, Initial R (a i) (b i)) :
    Initial R (.array a) (.array b) := by
  intro M Γ s u names P j cut dom built space le st
  rw [initializers] at built
  obtain ⟨cells,d,first,tail⟩ := bind_ok built
  obtain ⟨obj,o,finish,eq⟩ := bind_ok tail
  obtain ⟨rfl,ok⟩ := ofExcept_ok finish
  cases eq
  rw [initial,Semantics.evalInitializer]
  exact (Initial.vector all each dom first space le st).adjust rfl rfl
    (fun _ _ val => .object (Prepared.array ok val.now))

end LeanGen.VerifiedCCde.Preservation
