import LeanGen.VerifiedCCde.Preservation.Invocation

/-! A partially applied semantic procedure and a prefix of generated operands. Each application appends its argument after evaluating the preceding ones. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open CdeTop (ProcArgs)
open Semantics (Proc Fault)
open Native (actuals)

def Remaining (w : World) (P : Assertion) (name : String) (r : Cde.Scalar)
    (ps : List CdeTop.Param) (args : Array Expr) : Meaning (Proc r ps) :=
  fun f callee => P f → ∀ xs es, Passed w f (actuals ps xs) es →
    Invokes w f name r (args.toList ++ es) (Semantics.applyBody ps callee xs)

def PartialCall (w : World) (base : Nat) (P : Assertion) (o : Context)
    (name : String) (r : Cde.Scalar) (ps : List CdeTop.Param)
    (x : Except Fault (Proc r ps)) (gen : Build (Array Expr)) :=
  ∀ {s t args}, Visible o s → gen s = .ok (args,t) →
    Extends s t ∧ (Supply w base P s t → Evaluation w base P s t x (Remaining w P name r ps args))

variable {w : World} {P : Assertion} {base : Nat} {s o : Context}
    {r k : Cde.Scalar} {ps : List CdeTop.Param} {name : String}
    {gen : Build (Array Expr)} {env : Cde.Dim.Env}

theorem PartialCall.start {a : Semantics.Function ps r}
    (calls : ∀ f, P f → ∀ xs es, Passed w f (actuals ps xs) es →
      Invokes w f name r es (Semantics.applyInputs ps a xs)) :
    PartialCall w base P o name r ps (.ok (Semantics.enter ps a)) (pure #[]) := by
  intro s t args _ ok
  obtain ⟨rfl,rfl⟩ := pure_ok ok
  refine ⟨.refl _,fun _ => .immediate ?_⟩
  intro _ _ f _ pre xs es passed
  rw [Semantics.applyBody_enter]
  exact calls f pre xs es passed

theorem PartialCall.baseArg {x : Except Fault (Proc r (.base k :: ps))}
    {y : Except Fault k.denote} {e : Build Expr}
    (l : PartialCall w base P o name r (.base k :: ps) x gen)
    (arg : Rule w base P o y e (scalarMeaning w k)) :
    PartialCall w base P o name r ps (do return (← x) (← y)) (do return (← gen).push (← e)) := by
  intro s t args vis built
  obtain ⟨as,d,code,rest⟩ := bind_ok built
  obtain ⟨a,_,right,last⟩ := bind_ok rest
  obtain ⟨rfl,rfl⟩ := pure_ok last
  obtain ⟨first,left⟩ := l vis code
  obtain ⟨more,next⟩ := arg (vis.advance first) right
  refine ⟨first.trans more,fun supply => (left (supply.left more)).pair (next (supply.right first))
    (fun f v => f v) ?_⟩
  intro g fn v call value pre xs es passed
  have work := call pre (ProcArgs.cons (.base k) ps v xs) (a :: es)
    (by simpa only [actuals,ProcArgs.uncons_cons] using Passed.scalar value passed)
  rw [Semantics.applyBody_cons,ProcArgs.uncons_cons] at work
  simpa only [Array.toList_push,List.append_assoc,List.cons_append,List.nil_append] using work

theorem PartialCall.arrayArg {n : Cde.Dim} {x : Except Fault (Proc r (.array k :: ps))}
    {y : Except Fault (Vector k.denote (n.eval env))} {e : Build Expr}
    (l : PartialCall w base P o name r (.array k :: ps) x gen)
    (dims : Dimensions w base P o env)
    (arg : Rule w base P o y e (Slice w k (n.eval env))) :
    PartialCall w base P o name r ps (do return (← x) (← y).toArray)
      (do return ((← gen).push (← dimension n)).push (← e)) := by
  intro s t args vis built
  obtain ⟨as,d,code,rest⟩ := bind_ok built
  obtain ⟨len,_,size,last⟩ := bind_ok rest
  obtain ⟨first,left⟩ := l vis code
  obtain ⟨rfl,dim⟩ := dimension_ok dims (vis.advance first) size
  obtain ⟨a,_,right,last⟩ := bind_ok last
  obtain ⟨rfl,rfl⟩ := pure_ok last
  obtain ⟨more,next⟩ := arg (vis.advance first) right
  refine ⟨first.trans more,fun supply => ?_⟩
  have op := left (supply.left more)
  let V : Meaning (Proc r (.array k :: ps)) :=
    fun f fn => Remaining w P name r (.array k :: ps) as f fn ∧ SizeValue w f len (n.eval env)
  have both : Evaluation w base P s d x V := by
    obtain ⟨le,code,app,exec⟩ := op
    refine ⟨le,code,app,fun f pre tail c stk => (exec f pre tail c stk).mono ?_⟩
    rintro fn _ ⟨g,rfl,post,keep,val⟩
    exact ⟨_,rfl,post,keep,fun f h => ⟨val f h,dim g post f h⟩⟩
  refine both.pair (next (supply.right first)) (fun f v => f v.toArray) ?_
  rintro g fn v ⟨call,lenVal⟩ value pre xs es passed
  have work := call pre (ProcArgs.cons (.array k) ps v.toArray xs) (len :: a :: es)
    (by simpa only [actuals,ProcArgs.uncons_cons] using Passed.array lenVal value passed)
  rw [Semantics.applyBody_cons,ProcArgs.uncons_cons] at work
  simpa only [Array.toList_push,List.append_assoc,List.cons_append,List.nil_append] using work

theorem PartialCall.finish {x : Except Fault (Proc r [])}
    (lp : LP64 w) (l : PartialCall w base P o name r [] x gen) :
    Rule w base P o (do (← x))
      (do let values ← gen; snapshot (callExpr name
        (.mk (scalar r) (values.toList.map (·.ty)) false true) values)) (scalarMeaning w r) := by
  intro s t e vis ok
  obtain ⟨args,d,code,snap⟩ := bind_ok ok
  obtain ⟨first,left⟩ := l vis code
  have snapshot' : snapshot (callNode name r args.toList) d = .ok (e,t) := by
    unfold callNode
    rw [Array.toArray_toList]
    exact snap
  let I := fun out f => Durable base d (Remaining w P name r [] args) f out
  obtain ⟨more,run⟩ := Invokes.evaluate (P := P) (I := I) (base := base) lp snapshot'
    (fun out f pre inv => by
      have call := Durable.now inv pre () [] .nil
      rw [List.append_nil] at call
      exact call) (fun _ _ _ inv keep => Durable.advance inv keep (Nat.le_refl _))
  exact ⟨first.trans more,fun supply =>
    (left (supply.left more)).chain (.error .outOfBounds) (run (supply.right first))⟩

end LeanGen.VerifiedCCde.Preservation
