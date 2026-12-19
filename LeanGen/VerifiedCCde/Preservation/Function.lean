import LeanGen.VerifiedCCde.Preservation.CallStep

/-! Function designators and the integer-only runtime calling convention. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {X : Ctx} {m m' : Mem} {a : Expr} {b : Nat} {ty : QualType}
    {r : RExpr} {w : World} {f : Store} {name : String} {sig : FunType}

def functionRef (name : String) (sig : FunType) :=
  let t := qual (.function sig)
  value (ptr t) (.conv .functionDecay (lval t (.var (.global name))) false false)

private theorem decay_inert
    (step : ∀ mem, r.done.isSome → ∃ q m', Red X (.op (.conv .functionDecay a false false) ty [r]) mem q m') :
    Inert X.L X.act m (.op (.conv .functionDecay a false false) ty [r]) := by
  scalar_inert
  · intro ub
    cases ub with
    | nullptrAccess hn => simp [NullptrRedex] at hn
    | bitField _ hb _ => cases hb
    | volObj ha | volAgg ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | picked _ hr => simp [RedReadsChar, readTarget] at hr
    | enumFlt hk => simp at hk
    | placed _ slice stuck => exact stuck (step _ (slice.1 _ (by simp)))
  · exact fun ready => step _ (ready.1 r (by simp))

theorem Settles.function (resolves : X.L.resolve X.act.unit name = some b) :
    Settles X m (isValue (.ptr (.blk b 0))) (.src (functionRef name sig)) := by
  let t := qual (.function sig)
  let e := lval t (.var (.global name))
  have ref : refBlock X (.global name) = some b := resolves
  have place : Settles X m (fun r => r = .loc (.blk b 0) []) (.src e) := by
    refine ofPE (a := e) (.src (.inr ⟨_, _, _, rfl, by simp [ref]⟩)) ?_
    intro r pe done
    obtain ⟨_, eq, rfl⟩ := pe.var_done done
    rw [ref] at eq
    cases eq
    rfl
  change Settles _ _ _ (.src (.mk (.conv .functionDecay e false false) (ptr t) .rvalue VerifiedCCde.loc))
  refine source (inert_src (by intros; simp)) (Red.unfold (es := [e]) rfl) ?_ ?_
  · intro y m' red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact ⟨rfl, rfl⟩
  let layer := Layer.unary (.conv .functionDecay e false false) (ptr t)
  refine Settles.layer (l := layer) place trivial ?_ ?_ ?_
  · intro r active
    exact decay_inert (fun _ ready => by simp [active] at ready)
  · intro r y m' q red
    change Red _ (.op (.conv .functionDecay e false false) _ [r]) _ _ _ at red
    cases red with
    | funDecay => rfl
    | conv hv => cases hv <;> simp_all
    | convEnumFlt hk => simp at hk
    | defer lhs => simp [storeLhs] at lhs
    | pendLift _ inside => exact (q.noStore _ _ (getElem_singleton_pend inside)).elim
  · rintro _ q done rfl
    refine applyLayer (l := layer) q done trivial
      (decay_inert (fun _ _ => ⟨_, _, .funDecay⟩)) .funDecay ?_
    intro y m' red
    change Red _ (.op (.conv .functionDecay e false false) _ [.loc (.blk b 0) []]) _ _ _ at red
    cases red with
    | funDecay => exact ⟨rfl, .val reads_nil⟩
    | defer lhs => simp [storeLhs] at lhs
    | pendLift _ inside => cases getElem_singleton_pend inside

def wordVal (x : UInt64) := Val.int x.toNat

def abiArgs (xs : List UInt64) := xs.map abi
def values (xs : List UInt64) := xs.map wordVal
def argTypes (xs : List UInt64) : List CType := xs.map fun _ => .int .ulong

structure RuntimeArgs (w : World) (f : Store) (args : Array Expr) (xs : List UInt64) : Prop where
  types : args.toList.map (·.ty.ty) = argTypes xs
  eval : Arguments w f (args.toList.map RExpr.src) (values xs)

theorem RuntimeArgs.empty : RuntimeArgs w f #[] [] := ⟨rfl, .nil⟩

theorem RuntimeArgs.triple {x y z : UInt64} {a b c : Expr} (l : Word w f a x.toBitVec)
    (mid : Word w f b y.toBitVec) (right : Word w f c z.toBitVec) :
    RuntimeArgs w f #[a,b,c] [x,y,z] := by
  refine ⟨?_, .cons l.val (.cons mid.val (.cons right.val .nil))⟩
  simp [l.type, mid.type, right.type, argTypes]; rfl

theorem toAbiWord (lp : LP64 w) (xs : List UInt64) :
    ToAbiList w.program.target (w.program.comps f.act.unit) (w.program.enums f.act.unit)
      f.mem ((argTypes xs).zip (values xs)) f.mem (abiArgs xs) := by
  rw [show w.program.target = .x86_64_linux from lp]
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    refine .cons ?_ ih
    have eq : BitVec.ofInt (8 * 8) x.toNat = x.toBitVec := by
      rw [BitVec.ofInt_natCast]
      exact BitVec.ofNat_toNat 64 x.toBitVec |>.trans (BitVec.setWidth_eq _)
    change ToAbi _ _ _ _ (.int .ulong) (.int x.toNat) _ (.mk (8 * 8) x.toBitVec)
    rw [← eq]
    exact .int rfl

theorem toAbiWord_unique {xs : List UInt64} {abis : List AbiVal} (lp : LP64 w)
    (args : ToAbiList w.program.target (w.program.comps f.act.unit) (w.program.enums f.act.unit)
      f.mem ((argTypes xs).zip (values xs)) m' abis) :
    m' = f.mem ∧ abis = abiArgs xs := by
  rw [show w.program.target = .x86_64_linux from lp] at args
  induction xs generalizing abis with
  | nil => cases args; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases args with
    | cons word tail =>
      cases word with
      | int size =>
        have eq : some 8 = _ := size
        cases eq
        obtain ⟨rfl, rfl⟩ := ih tail
        refine ⟨rfl, ?_⟩
        change AbiVal.mk (8 * 8) (BitVec.ofInt (8 * 8) x.toNat) :: _ = _
        rw [BitVec.ofInt_natCast, show BitVec.ofNat 64 x.toNat = x.toBitVec from
          (BitVec.ofNat_toNat 64 x.toBitVec).trans (BitVec.setWidth_eq _)]
        rfl

end LeanGen.VerifiedCCde.Preservation
