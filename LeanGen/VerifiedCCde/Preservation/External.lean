import LeanGen.VerifiedCCde.Preservation.Floating

/-! Steps in which the external runtime has control. The contract must permit
the selected response. Both the return and abort are actual C steps, including
the extension of the invocation's event history. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C

variable {w : World} {m : Mem} {log : List Event} {rt : QualType}
    {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {name : String} {args : List AbiVal} {ev : Event} {next : State}

def Allowed (w : World) (a : Act) (m : Mem) (log : List Event) (name : String)
    (args : List AbiVal) (ev : Event) : Prop :=
  (w.environment.contract name).allowed (w.program.profile a.unit).std log args [] m.sharedView ev

def waiting (name : String) (args : List AbiVal) (rt : QualType) (e : RExpr)
    (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) : State :=
  .wait (.pending name args [] rt e c k a :: stk) m

private theorem respond {Q : Config → Prop}
    (select : response name args = some ev) (inside : Internal (some ev))
    (ok : Step w.program w.environment log (waiting name args rt e c k a stk m) (some ev) next)
    (unique : ∀ s, Step w.program w.environment log (waiting name args rt e c k a stk m)
      (some ev) s → s = next)
    (post : Q (next, log ++ [ev])) :
    Reaches w Q (waiting name args rt e c k a stk m, log) := by
  refine .step ⟨some ev, (next, log ++ [ev]), ⟨ok, rfl⟩, rfl, select.symm⟩ ?_ ?_
  · intro l d h
    obtain ⟨_, eq⟩ := h.2
    exact (eq.trans select).symm ▸ inside
  · rintro l ⟨s, trace⟩ ⟨⟨step, hist⟩, _, eq⟩
    obtain rfl := eq.trans select
    obtain rfl := unique s step
    change trace = log ++ [ev] at hist
    subst trace
    exact .done post

theorem abort_response
    (allow : Allowed w a m (log ++ [.extCall "abort" []]) "abort" [] (.abort [])) :
    Reaches w Aborted
      (waiting "abort" [] rt e c k a stk m, log ++ [.extCall "abort" []]) := by
  refine respond (ev := .abort []) (next := .halted) rfl trivial (.abort allow .nil) ?_ ?_
  · intro s hs
    unfold waiting at hs
    cases hs with
    | abort => rfl
    | envBad bad =>
      change m.EnvBadOps _ [] ∨ ∃ m₁, m.EnvOps _ [] m₁ ∧ ¬ _ at bad
      rcases bad with bad | ⟨_, _, denied⟩
      · cases bad
      · exact absurd allow denied
    | envPlaceUB ops _ _ _ fail =>
      cases ops
      exact False.elim (fail ⟨_, .nil⟩)
    | asmBad bad => simp [AsmViolation] at bad
  · exact ⟨rfl, log, by simp⟩

private theorem ofWord {v : UInt64} (lp : LP64 w) :
    OfAbiRet w.program (w.program.comps a.unit) (w.program.enums a.unit)
      m (.int .ulong) (some (abi v)) m (.int v.toNat) := by
  apply OfAbiRet.val
  rw [show w.program.target = .x86_64_linux from lp]
  exact OfAbi.int (n := 8) (v := v.toBitVec) (by decide) rfl rfl

private theorem ofWord_only {v : UInt64} {m' : Mem} {result : Val} (lp : LP64 w)
    (h : OfAbiRet w.program (w.program.comps a.unit) (w.program.enums a.unit)
      m (.int .ulong) (some (abi v)) m' result) :
    m' = m ∧ result = .int v.toNat := by
  cases h with
  | val h =>
    rw [show w.program.target = .x86_64_linux from lp] at h
    generalize hb : abi v = b at h
    cases h with
    | int _ _ size =>
      have size' : some 8 = _ := size
      cases size'
      cases hb
      exact ⟨rfl, rfl⟩

def MayReturn (w : World) (name : String) : Prop :=
  ¬ ∃ d ∈ w.program.funDecls ⟨none, name⟩, d.2.noreturn = true

/-- A permitted reply with a unique ABI decoding determines the next C state.
The reply may depend on preceding interactions and may carry no value. -/
theorem return_step {fp : Footprint} {v : Val} {ret : Option AbiVal}
    (decode : OfAbiRet w.program (w.program.comps a.unit) (w.program.enums a.unit)
      m rt.ty.nonAtomic ret m v)
    (unique : ∀ {mem result}, OfAbiRet w.program (w.program.comps a.unit)
      (w.program.enums a.unit) m rt.ty.nonAtomic ret mem result → mem = m ∧ result = v)
    (allow : Allowed w a m log name args (.extRet ret []))
    (returns : MayReturn w name) :
    let before := waiting name args rt (.hole fp) c k a stk m
    let after := State.expr (.val v fp.settleCall) c k a stk m
    let move := Step w.program w.environment log before (some (.extRet ret []))
    move after ∧ ∀ s, move s → s = after := by
  dsimp only
  refine ⟨.extRet allow .nil decode .here, ?_⟩
  intro s hs
  unfold waiting at hs
  cases hs with
  | extRet _ ops val plug =>
    cases ops
    obtain ⟨rfl, rfl⟩ := unique val
    cases plug
    rfl
  | extRetNoreturnUB _ _ _ noreturn => exact absurd noreturn returns
  | envBad bad =>
    rw [EnvViolation] at bad
    rcases bad.2 with bad | ⟨_, ops, bad⟩
    · cases bad
    cases ops
    rcases bad with missing | denied | ⟨_, _, _, _, _, _, _, _, _, eq, noValue⟩
    · exact False.elim (missing _ _ _ _ _ _ _ _ _ rfl)
    · exact absurd allow denied
    · cases eq
      exact False.elim (noValue ⟨_, _, decode⟩)
  | envPlaceUB ops _ _ _ fail =>
    cases ops
    exact False.elim (fail ⟨_, .nil⟩)
  | asmBad bad => simp [AsmViolation] at bad

theorem word_step {fp : Footprint} {v : UInt64} (lp : LP64 w)
    (allow : Allowed w a m log name args (.extRet (some (abi v)) []))
    (returns : MayReturn w name) :
    let before := waiting name args word (.hole fp) c k a stk m
    let after := State.expr (.val (.int v.toNat) fp.settleCall) c k a stk m
    let move := Step w.program w.environment log before (some (.extRet (some (abi v)) []))
    move after ∧ ∀ s, move s → s = after :=
  return_step (rt := word) (ofWord lp) (fun h => ofWord_only lp h) allow returns

/-- Returning a single integer word through the helper call's pending hole.
The runtime does not perform memory operations or call back into the program. -/
theorem word_response {fp : Footprint} {v : UInt64} {Q : Config → Prop}
    (lp : LP64 w) (select : response name args = some (.extRet (some (abi v)) []))
    (allow : Allowed w a m log name args (.extRet (some (abi v)) []))
    (returns : MayReturn w name)
    (post : Q (.expr (.val (.int v.toNat) fp.settleCall) c k a stk m,
      log ++ [.extRet (some (abi v)) []])) :
    Reaches w Q (waiting name args word (.hole fp) c k a stk m, log) := by
  obtain ⟨move, unique⟩ := word_step (c := c) (k := k) (stk := stk) (fp := fp) lp allow returns
  exact respond select trivial move unique post

end LeanGen.VerifiedCCde.Preservation
