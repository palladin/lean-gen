import LeanGen.VerifiedCCde.Effects.Execution
import LeanGen.VerifiedCCde.Preservation.Domain

/-! A user operation is one imported call, even if its continuation ignores
or duplicates the result. The host supplies only linking and permission for
its single response. The C transitions and result store are proved here. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {E H α : Type} {host : Host E H} {w : World} {f : Store}

def Permitted (w : World) (f : Store) (home : Nat) (name : String)
    (xs : List UInt64) (reply : UInt64) : Prop :=
  Allowed w f.act (bindImport w f name helperType home)
    (f.log ++ [.extCall name (abiArgs xs)]) name (abiArgs xs) (.extRet (some (abi reply)) [])

/-- Only imports used by the compiled function need to be available.
Every reply selected by the host must be allowed by the C environment. -/
def Services (w : World) (base : Nat) (root : Store) (final : Context) (host : Host E H) : Prop :=
  ∀ op, Uses final (host.sig.name op) → ∀ f, Working w base root f →
    ∀ args h, ∃ home,
      Available w f (host.sig.name op) (words args) home ∧
      Permitted w f home (host.sig.name op) (words args) (host.handle op args h).1

theorem invoke {op : E} {args : Args} {h : H} {v : LocalVar} {b home : Nat}
    {es : Array Expr} {k : Cont} {stk : List Frame} {a : Computation E α}
    {Q : α → H → Config → Prop} {reply : UInt64}
    (link : Available w f (host.sig.name op) (words args) home)
    (actual : RuntimeArgs w f es (words args))
    (eq : (host.handle op args h).1 = reply)
    (allow : Permitted w f home (host.sig.name op) (words args) (host.handle op args h).1)
    (slot : Slot w f v b 8 8)
    (next : Checks w host (host.handle op args h).2 a Q
      ((f.snapshotResult w (host.sig.name op) home (words args) b reply).atStmt .null k stk)) :
    Checks w host h (a.record ⟨op,args,reply⟩) Q
      (f.atStmt (.init v.name #[.store #[] (callExpr (host.sig.name op) helperType es)]) k stk) := by
  subst reply
  obtain ⟨addr, imp⟩ := link.linked
  intro fuel
  refine ⟨(next fuel).bound,(next fuel).exhausted,?_⟩
  simp only [Computation.record, Result.prepend, List.singleton_append, Walk]
  apply slot.initPrefix (out := .ok ()) (post := fun _ => _)
  apply imp.call actual notAsm_init
  intro fp
  apply Reaches.done
  let r := host.handle op args h
  let g := f.responded w (host.sig.name op) home (words args) r.1
  let q := (State.expr (.val (.int r.1.toNat) fp.settleCall) (.init b 0 v.type)
    (.initRest b v.type [] k) f.act stk g.mem, g.log)
  obtain ⟨move, unique⟩ := word_step (c := .init b 0 v.type) (k := .initRest b v.type [] k)
    (stk := stk) (fp := fp) imp.target allow link.returns
  refine ⟨trivial,q,⟨⟨f.log,fp,_,_,_,_,_,rfl⟩,⟨move,rfl⟩,?_⟩,?_⟩
  · rintro ⟨s,tr⟩ ⟨step,hist⟩
    exact Prod.ext (unique s step) hist
  · have cell := slot.afterResponse (name := host.sig.name op) (home := home)
      (xs := words args) (result := r.1)
    exact (Checks.pre (fun _ => cell.initFinish (fp := fp.settleCall) (x := r.1.toNat)
      (k := k) (stk := stk)) next fuel).walk

end LeanGen.VerifiedCCde.Effects
