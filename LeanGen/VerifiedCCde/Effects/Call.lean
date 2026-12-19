import LeanGen.VerifiedCCde.Effects.Execution
import LeanGen.VerifiedCCde.Preservation.Domain

/-! A user operation is one imported call, even if its continuation ignores
or duplicates the result. The host supplies only linking and permission for
its single response. The C transitions and result store are proved here. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {E : Family} {H α : Type} {host : Host E H} {w : World} {f : Store}

variable {ps : List Cde.Scalar} {r : Option Cde.Scalar} {home : Nat}

structure Linked (w : World) (f : Store) (home : Nat) (name : String)
    (p : Packed ps) (r : Option Cde.Scalar) (reply : (output r).denote) : Prop where
  linked : ∃ addr, ImportLink w f name (prototype ps r) (cTypes ps) (rawValues p) addr home
  returns : MayReturn w name
  allowed : Allowed w f.act (bindImport w f name (prototype ps r) home)
    (f.log ++ [.extCall name (encoded p)]) name (encoded p) (.extRet (replyAbi r reply) [])

/-- Only imports used by the compiled function need to be available.
Every reply selected by the host must be allowed by the C environment. -/
def Services (w : World) (base : Nat) (root : Store) (final : Context) (host : Host E H) : Prop :=
  ∀ {ps} (r : Option Cde.Scalar) (op : E ps (output r)), Uses final (host.sig.name op) →
    ∀ f, Working w base root f → ∀ (p : Packed ps) h, ∃ home,
      Linked w f home (host.sig.name op) p r (host.handle op (decode p) h).1

def received (w : World) (f : Store) (home : Nat) (name : String) (p : Packed ps)
    (r : Option Cde.Scalar) (reply : (output r).denote) : Store :=
  { f with mem := bindImport w f name (prototype ps r) home
           log := f.log ++ [.extCall name (encoded p)] ++ [.extRet (replyAbi r reply) []] }

theorem Linked.restores {name : String} {p : Packed ps} {reply : (output r).denote}
    (link : Linked w f home name p r reply) (ready : ReadyMemory f.mem) :
    Restores w f (received w f home name p r reply) := by
  obtain ⟨_,imp⟩ := link.linked
  refine ⟨rfl,⟨⟨ready.bounded,ready.died,?_⟩,ready.prior⟩,.respond imp,fun _ _ => rfl⟩
  obtain ⟨pl,ok⟩ := ready.consistent
  exact ⟨pl,ok⟩

theorem invoke {op : E ps (output r)} {p : Packed ps} {h : H} {ec : ExprCont}
    {es : Array Expr} {k : Cont} {stk : List Frame} {a : Computation E α}
    {Q : α → H → Config → Prop} {reply : (output r).denote}
    (link : Linked w f home (host.sig.name op) p r reply)
    (actual : CallArgs w f es (cTypes ps) (rawValues p) (encoded p))
    (eq : (host.handle op (decode p) h).1 = reply) (hc : NotAsm ec)
    (next : ∀ fp : Footprint, Checks w host (host.handle op (decode p) h).2 a Q
      (let g := received w f home (host.sig.name op) p r reply
       (State.expr (.val (replyVal r reply) fp.settleCall) ec k f.act stk g.mem, g.log))) :
    Checks w host h (a.record (Event.mk (result := r) op (decode p) reply)) Q
      (.expr (.src (callExpr (host.sig.name op) (prototype ps r) es)) ec k f.act stk f.mem, f.log) := by
  obtain ⟨addr, imp⟩ := link.linked
  intro fuel
  refine ⟨(next [] fuel).bound,(next [] fuel).exhausted,?_⟩
  simp only [Computation.record, Result.prepend, List.singleton_append, Walk]
  apply imp.call actual hc
  intro fp
  apply Reaches.done
  let g := received w f home (host.sig.name op) p r reply
  let q := (State.expr (.val (replyVal r reply) fp.settleCall) ec k f.act stk g.mem, g.log)
  obtain ⟨value,only⟩ := reply_conversion (f := g) r reply imp.target
  obtain ⟨move,unique⟩ := return_step (a := f.act) (c := ec) (k := k) (stk := stk) (fp := fp)
    (rt := retType r) value only link.allowed link.returns
  refine ⟨eq,q,⟨⟨p,rfl,f.log,fp,_,_,_,_,_,rfl⟩,⟨move,rfl⟩,?_⟩,(next fp fuel).walk⟩
  rintro ⟨s,tr⟩ ⟨step,hist⟩
  exact Prod.ext (unique s step) hist

end LeanGen.VerifiedCCde.Effects
