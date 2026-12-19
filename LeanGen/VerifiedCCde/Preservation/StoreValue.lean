import LeanGen.VerifiedCCde.Preservation.Pending
import LeanGen.VerifiedCCde.Preservation.Designator

/-! Assignment after both operands have settled. The left operand can be
a named object or a computed designator, including an array element. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

variable {X : Ctx} {m m' : Mem} {a e : Expr} {b off al : Nat} {ty : QualType}
    {r t q : RExpr} {fl fr : Footprint} {c : Chunk} {v : Val} {bs : List AByte}

theorem Readable.assign_inert (h : Readable X a c al) (form : Designator r)
    (ready : ∀ p fp, r = .loc p fp → ∃ b off, p = .blk b off ∧ Writable m b off c al)
    (step : ∀ mem, Mem.RevealMore m mem → r.done.isSome → t.done.isSome →
      ∃ q m', Red X (.op (.assign a e) ty [r,t]) mem q m') :
    Inert X.L X.act m (.op (.assign a e) ty [r,t]) := by
  have plain := h.plain
  refine {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv with | store hv => simp [plain] at hv
    notVolRedex := by cases form <;> cases t <;> simp [VolRedex, plain]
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
    slice := fun hs => step _ .refl (hs.1 _ (by simp)) (hs.1 _ (by simp)) }
  intro ub
  cases ub with
  | placed more hs stuck => exact stuck (step _ more (hs.1 _ (by simp)) (hs.1 _ (by simp)))
  | picked _ hr => simp [RedReadsChar, readTarget] at hr
  | volObj ha _ _ _ resolved block touch =>
    cases form <;> cases t <;> simp [accessed] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    obtain ⟨_, _, rfl, _, hb, ok, _⟩ := ready _ _ rfl
    obtain ⟨rfl, rfl⟩ := resolve_block resolved
    rw [hb] at block; cases block
    exact not_volTouch (X := X) (e := some a) h.named ok.2.2.2.2.2.2 touch
  | volAgg ha _ _ comp =>
    cases form <;> cases t <;> simp [accessed] at ha
    obtain ⟨_, rfl, _⟩ := ha
    rcases h.kind with ⟨_, ty⟩ | ⟨_, ty⟩ <;> simp [ty] at comp
  | volCplxStore hv => simp [plain] at hv
  | nullptrAccess hn =>
    cases form <;> cases t <;> simp [NullptrRedex] at hn
    all_goals rcases h.kind with ⟨_, ty⟩ | ⟨_, ty⟩ <;> simp [ty] at hn
  | bitField _ bf => cases bf; cases form
  | volBitField ha => cases form <;> cases t <;> simp [bfAccessed] at ha
  | earlyRead h | earlyVolObj h => simp [compoundLhs] at h
  | volVa ha => simp [vaAccessed] at ha

theorem assignment_done (form : Designator r) (qr : Quiet X m r) (qt : Quiet X m t)
    (red : Red X (.op (.assign a e) ty [r,t]) m q m') :
    r.done.isSome ∧ t.done.isSome := by
  cases red <;> try exact ⟨rfl,rfl⟩
  case pendLift _ hp => exact (qr.notPending qt hp).elim
  case defer _ _ inner =>
    cases inner <;> try exact ⟨rfl, rfl⟩
  all_goals first | (cases form; done) | simp_all [compoundLhs]

private def writeTouch (a : Expr) (c : Chunk) (b off : Nat) : Touch :=
  ⟨true, b, off, c.size, false, false, lvRepr a, touchKind c a⟩

private theorem assigned_value {z : Val} {fp : Footprint}
    (h : Readable X a c al) (enc : Encoding c v bs)
    (red : Red X (.op (.assign a e) ty [.loc (.blk b off) fl,.val v fr]) m (.val z fp) m') :
    z = v ∧ fp.getLast? = some (writeTouch a c b off) ∧ m' = writeBytes m b off bs := by
  cases red with
  | assign _ access _ store =>
    rw [h.access] at access; cases access
    obtain ⟨rfl,rfl,rfl⟩ := enc.store_inv store
    exact ⟨rfl, by simp [writeTouch], rfl⟩
  | assignNullptr _ bad | assignAgg _ _ bad =>
    rcases h.kind with ⟨_,ty⟩ | ⟨_,ty⟩ <;> simp [ty] at bad

theorem Readable.assigned (h : Readable X a c al) (enc : Encoding c v bs)
    (red : Red X (.op (.assign a e) ty [.loc (.blk b off) fl,.val v fr]) m q m') :
    (∃ fp, q = .val v fp ∧ m' = writeBytes m b off bs) ∨
    (∃ fp, q = .pend ⟨b,off,bs,false⟩ (.val v fp) ∧ m' = m) := by
  cases red with
  | assign _ access _ store =>
    rw [h.access] at access; cases access
    obtain ⟨rfl,rfl,rfl⟩ := enc.store_inv store
    exact .inl ⟨_, rfl, rfl⟩
  | assignNullptr _ bad | assignAgg _ _ bad =>
    rcases h.kind with ⟨_,ty⟩ | ⟨_,ty⟩ <;> simp [ty] at bad
  | pendLift _ hp => have := List.mem_of_getElem? hp; simp at this
  | @defer _ _ _ _ _ _ _ fp _ _ _ blk _ _ _ inner last _ prev after _ =>
    obtain ⟨rfl,eq,rfl⟩ := assigned_value h enc inner
    rw [eq] at last; cases last
    simp only [writeTouch] at prev after ⊢
    simp [writeBytes,prev,Mem.update] at after
    subst_vars
    have read := read_after_write blk off bs
    rw [enc.length] at read
    exact .inr ⟨fp, by simp [rmwNode, read], restore_memory prev enc.length⟩
  | _ => simp_all [compoundLhs]

variable {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}

private theorem assignment_ready (h : Readable X a c al) (cell : Writable m b off c al)
    (enc : Encoding c v bs) (l : Quiet X m (.loc (.blk b off) fl)) (r : Quiet X m (.val v fr))
    (after : Exec X.L E log Q (.stmt .null k X.act stk (writeBytes m b off bs))) :
    Exec X.L E log Q (.expr (.op (.assign a e) a.ty [.loc (.blk b off) fl, .val v fr])
      .discard k X.act stk m) := by
  have left : Reads fl := by simpa [RExpr.touched] using l.reads
  have right : Reads fr := by simpa [RExpr.touched] using r.reads
  have write (mem : Mem) (more : Mem.RevealMore m mem) :
      ∃ q m', Red X (.op (.assign a e) a.ty [.loc (.blk b off) fl, .val v fr]) mem q m' :=
    ⟨_, _, .assign h.plain h.access
      (noConflict_reads (by simp [left, right])) ((cell.revealMore more).store enc)
      (not_writeClash_reads (reads_append left right) _)⟩
  have safe := h.assign_inert (.location (.blk b off) fl)
    (by intro _ _ eq; cases eq; exact ⟨_,_,rfl,cell⟩) (fun mem more _ _ => write mem more)
  obtain ⟨_, _, step⟩ := write m .refl
  refine (l.pair r safe).execStep rfl notAsm_discard ⟨_, _, _, _, .here, step⟩ ?_
  intro t m' move
  rcases move.unpair with root | ⟨_, mv, _⟩ | ⟨_, mv, _⟩
  · rcases h.assigned enc root with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact only_discardV.exec after
    · exact cell.pending (X := X) after
  · exact (mv.impossible rfl).elim
  · exact (mv.impossible rfl).elim

theorem Settles.follow {P : RExpr → Prop} (h : Settles X m P r) (move : Move X m r t m) :
    Settles X m P t := by
  cases h with
  | done _ done => exact (move.impossible done).elim
  | step _ _ _ _ next => exact next _ move

theorem Readable.assign (h : Readable X a c al) (cell : Writable m b off c al)
    (enc : Encoding c v bs) (place : Settles X m (isLocation (.blk b off)) (.src a))
    (shape : Designator (.src a)) (value : Settles X m (isValue v) (.src e))
    (after : Exec X.L E log Q (.stmt .null k X.act stk (writeBytes m b off bs))) :
    Exec X.L E log Q (.stmt (VerifiedCCde.assign a e) k X.act stk m) := by
  let W := fun r t => Designator r → Settles X m (isLocation (.blk b off)) r →
    Exec X.L E log Q (.expr (.op (.assign a e) a.ty [r,t]) .discard k X.act stk m)
  apply exec_assignment (X := X) (lhs := a) (rhs := e)
  refine Settles.bothInduction W place value ?_ ?_ shape place
  · rintro _ _ ql qr _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ _ _
    exact assignment_ready h cell enc ql qr after
  intro r t qr qt active progress nextL nextR form left
  have safe : Inert X.L X.act m (.op (.assign a e) a.ty [r,t]) := by
    refine h.assign_inert form ?_ ?_
    · rintro p fp rfl
      obtain ⟨_, eq⟩ := left.result rfl
      cases eq
      exact ⟨_,_,rfl,cell⟩
    · intro mem more dr dt
      rcases active with eq | eq <;> simp [eq] at *
  refine (qr.pair qt safe).execStep rfl notAsm_discard ?_ ?_
  · rcases progress with ⟨_, mv⟩ | ⟨_, mv⟩
    · exact ⟨_, _, mv.first⟩
    · exact ⟨_, _, mv.second⟩
  · intro y mem mv
    rcases mv.unpair with root | ⟨_, inner, rfl⟩ | ⟨_, inner, rfl⟩
    · obtain ⟨dr, dt⟩ := assignment_done form qr qt root
      rcases active with eq | eq <;> simp [eq] at *
    · obtain ⟨rfl, next⟩ := nextL _ _ inner
      have loc := left.follow inner
      exact next (form.after inner loc) loc
    · obtain ⟨rfl, next⟩ := nextR _ _ inner
      exact next form left

end LeanGen.VerifiedCCde.Preservation
