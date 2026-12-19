import LeanGen.VerifiedCCde.Preservation.Address

/-! Read a named variable or the object selected through a pointer. The
intermediate designator is an ordinary lvalue throughout evaluation. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {X : Ctx} {m m' : Mem} {a : Expr} {b off al : Nat} {ty : QualType}
    {r t : RExpr} {fp : Footprint} {c : Chunk} {v : Val}

inductive Designator : RExpr → Prop where
  | named (x : LocalVar) : Designator (.src (varExpr x))
  | pointer (ty : QualType) (e : Expr) : Designator (.src (lval ty (.deref e false)))
  | indirect (ty : QualType) (e : Expr) (r : RExpr) : Designator (.op (.deref e false) ty [r])
  | member (ty : QualType) (e : Expr) (c i : Nat) :
      Designator (.src (lval ty (.member e c i)))
  | projecting (ty : QualType) (e : Expr) (c i : Nat) (r : RExpr) :
      Designator (.op (.member e c i) ty [r])
  | location (p : Ptr) (g : Footprint) : Designator (.loc p g)

theorem Designator.after {p : Ptr} (h : Designator r) (step : Move X m r t m) (q : Settles X m (isLocation p) t) :
    Designator t := by
  cases h with
  | named x =>
    obtain ⟨_, _, plug, red⟩ := step
    cases plug
    unfold varExpr lval at red
    cases red with
    | localVar => exact .location ..
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids
  | pointer ty a =>
    obtain ⟨_, _, plug, red⟩ := step
    cases plug
    unfold lval at red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact .indirect ..
  | indirect ty a s =>
    rcases Move.unlayer (l := .unary (.deref a false) ty) (e := s) step with root | ⟨_, _, rfl⟩
    · change Red _ (.op (.deref a false) ty [s]) _ _ _ at root
      cases root with
      | deref => exact .location ..
      | defer lhs => simp [storeLhs] at lhs
      | pendLift => exact (q.quiet.noStore _ _ rfl).elim
    · exact .indirect ..
  | member ty a c i =>
    obtain ⟨_,_,plug,red⟩ := step
    cases plug
    unfold lval at red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact .projecting ..
  | projecting ty a c i s =>
    rcases Move.unlayer (l := .unary (.member a c i) ty) (e := s) step with root | ⟨_,_,rfl⟩
    · change Red _ (.op (.member a c i) ty [s]) _ _ _ at root
      suffices ∀ m', Red X (.op (.member a c i) ty [s]) m t m' → Designator t from this _ root
      intro m' root'
      cases root' with
      | member => exact .location ..
      | memberVal | memberValAgg =>
        obtain ⟨_,eq⟩ := q.result rfl
        cases eq
      | defer lhs => simp [storeLhs] at lhs
      | pendLift => exact (q.quiet.noStore _ _ rfl).elim
    · exact .projecting ..
  | location => exact (step.impossible rfl).elim

def Nonvolatile (X : Ctx) (a : Expr) : Prop :=
  ∀ t v p loc, namedObj X a = some (t, v, p, loc) → v = false

structure Readable (X : Ctx) (a : Expr) (c : Chunk) (al : Nat) : Prop where
  kind : (∃ i, a.ty.ty = .int i) ∨ ∃ t, a.ty.ty = .pointer t
  plain : a.ty.quals.volatile = false
  named : Nonvolatile X a
  access : accessOf X.L.target a.ty = some (c, al)

private theorem read_inert (h : Readable X a c al)
    (form : Designator r)
    (ready : ∀ p fp, r = .loc p fp → ∃ b off v, p = .blk b off ∧ Encoded m b off c al v)
    (step : ∀ mem, Mem.RevealMore m mem → r.done.isSome →
      ∃ q m', Red X (.op (.conv .lvalue a false false) a.ty [r]) mem q m') :
    Inert X.L X.act m (.op (.conv .lvalue a false false) a.ty [r]) := by
  have plain := h.plain
  refine {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv <;> simp_all
    notVolRedex := by cases form <;> simp [VolRedex, plain]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ eq
      cases eq
      rcases h.kind with ⟨_, ty⟩ | ⟨_, ty⟩ <;> simp [AggNodeIn, ty]
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := ?_
    slice := fun hs => step _ .refl (hs.1 _ (by simp)) }
  intro ub
  cases ub with
  | placed more hs stuck => exact stuck (step _ more (hs.1 _ (by simp)))
  | picked more hr pick =>
    obtain ⟨_, _, _, _, target, access, resolve⟩ := hr
    cases form <;> simp [readTarget] at target
    obtain ⟨rfl, rfl⟩ := target
    obtain ⟨_, _, _, rfl, cell⟩ := ready _ _ rfl
    rw [h.access] at access; cases access
    obtain ⟨rfl, rfl⟩ := resolve_block resolve
    exact (cell.revealMore more).noPick pick
  | volObj ha _ _ _ resolved block touch =>
    cases form <;> simp [accessed] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    obtain ⟨_, _, _, rfl, _, hb, ok, _⟩ := ready _ _ rfl
    obtain ⟨rfl, rfl⟩ := resolve_block resolved
    rw [hb] at block; cases block
    exact not_volTouch (X := X) (e := some a) h.named ok.2.2.2.2.2.2 touch
  | volAgg ha _ _ comp =>
    cases form <;> simp [accessed] at ha
    obtain ⟨_, rfl, _⟩ := ha
    rcases h.kind with ⟨_, ty⟩ | ⟨_, ty⟩ <;> simp [ty] at comp
  | volCplxLoad hv => simp [plain] at hv
  | nullptrAccess hn =>
    cases form <;> simp [NullptrRedex] at hn
    rcases h.kind with ⟨_, ty⟩ | ⟨_, ty⟩ <;> simp [ty] at hn
  | bitField _ hb => cases hb; cases form
  | volBitField ha => cases form <;> simp [bfAccessed] at ha
  | enumFlt hk => simp at hk
  | volVa ha => simp [vaAccessed] at ha

private theorem read_wait (shape : Designator r) (q : Quiet X m r)
    (red : Red X (.op (.conv .lvalue a false false) a.ty [r]) m t m') : r.done.isSome := by
  cases red <;> try rfl
  case pendLift _ hp => exact (q.noStore _ _ (getElem_singleton_pend hp)).elim
  all_goals first | (cases shape; done) | simp_all [storeLhs]

private theorem read_ready (h : Readable X a c al) (data : Encoded m b off c al v)
    (q : Quiet X m (.loc (.blk b off) fp)) :
    Settles X m (isValue v) (.op (.conv .lvalue a false false) a.ty [.loc (.blk b off) fp]) := by
  let node := ExprNode.conv .lvalue a false false
  have read : Reads fp := by simpa [RExpr.touched] using q.reads
  have step (mem : Mem) (more : Mem.RevealMore m mem) :
      ∃ t m', Red X (.op node a.ty [.loc (.blk b off) fp]) mem t m' :=
    ⟨_, _, .load h.plain h.access (data.revealMore more).load (not_writeClash_reads read _)⟩
  have safe := read_inert h (.location (.blk b off) fp)
    (by intro p g eq; cases eq; exact ⟨b, off, v, rfl, data⟩) (fun mem more _ => step mem more)
  refine Settles.applyLayer (l := .unary node a.ty) q rfl trivial safe
    (.load h.plain h.access data.load (not_writeClash_reads read _)) ?_
  intro t m' red
  change Red _ (.op (.conv .lvalue a false false) a.ty [.loc (.blk b off) fp]) _ _ _ at red
  cases red
  case load =>
    have acc := ‹accessOf X.L.target a.ty = some _›
    rw [h.access] at acc; cases acc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := data.unique ‹_›
    refine ⟨rfl, .val (reads_append read ?_)⟩
    intro x hx; simp at hx; subst x; rfl
  case pendLift _ hp => cases getElem_singleton_pend hp
  all_goals rcases h.kind with ⟨_, ty⟩ | ⟨_, ty⟩ <;> simp_all [storeLhs, h.plain]

private theorem read_steps (h : Readable X a c al) (data : Encoded m b off c al v)
    (place : Settles X m (isLocation (.blk b off)) r) (shape : Designator r) :
    Settles X m (isValue v) (.op (.conv .lvalue a false false) a.ty [r]) := by
  induction place with
  | done quiet _ atLoc =>
    obtain ⟨_, rfl⟩ := atLoc
    exact read_ready h data quiet
  | step quiet active progress stable follow ih =>
    let l := Layer.unary (.conv .lvalue a false false) a.ty
    have inert := read_inert (m := m) h shape
      (by intro p g eq; subst eq; contradiction)
      (fun _ _ done => by simp [active] at done)
    obtain ⟨_, move⟩ := progress
    refine Settles.advance (Layer.quiet (l := l) trivial inert quiet) rfl ⟨_, move.layer l⟩ ?_
    intro t m' step
    rcases Move.unlayer (l := l) step with root | ⟨r, inner, rfl⟩
    · have := read_wait shape quiet root
      simp [active] at this
    · obtain rfl := stable _ _ inner
      exact ⟨rfl, ih r inner (shape.after inner (follow r inner))⟩

theorem Settles.read (h : Readable X a c al) (data : Encoded m b off c al v)
    (place : Settles X m (isLocation (.blk b off)) (.src a)) (shape : Designator (.src a)) :
    Settles X m (isValue v) (.src (VerifiedCCde.read a)) := by
  refine source (inert_src (by intros; simp [VerifiedCCde.read, value])) (Red.unfold (es := [a]) rfl)
    ?_ (read_steps h data place shape)
  intro t m' red
  unfold VerifiedCCde.read value at red
  cases red with
  | vmUnfold kids => simp [vmKids] at kids
  | unfold kids => simp [kidsOf] at kids; subst_vars; exact ⟨rfl, rfl⟩

end LeanGen.VerifiedCCde.Preservation
