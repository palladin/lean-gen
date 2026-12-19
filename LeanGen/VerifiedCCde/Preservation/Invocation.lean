import LeanGen.VerifiedCCde.Preservation.Bindings

/-! Calling convention for linked definitions. Argument expressions retain their values while the remaining argument prefixes run. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open CdeTop (ProcArgs)
open Semantics (Fault)
open Native (Actual actuals)

/-- The operands in the call node, in C parameter order. -/
inductive Passed (w : World) (f : Store) : List Actual → List Expr → Prop where
  | nil : Passed w f [] []
  | scalar {k : Cde.Scalar} {x : k.denote} {e xs es} :
    ScalarValue w f e k x → Passed w f xs es → Passed w f (.scalar k x :: xs) (e :: es)
  | array {k : Cde.Scalar} {n : Nat} {x : Vector k.denote n} {a b xs es} :
    SizeValue w f a n → Slice w k n f b x → Passed w f xs es →
    Passed w f (.array k x.toArray :: xs) (a :: b :: es)

def callNode (name : String) (r : Cde.Scalar) (es : List Expr) :=
  callExpr name (.mk (scalar r) (es.map (·.ty)) false true) es.toArray

def Invokes (w : World) (f : Store) (name : String) (r : Cde.Scalar)
    (es : List Expr) (out : Except Fault r.denote) : Prop :=
  ∀ c k stk, NotAsm c → Runs w out
    (fun x state => ∃ g n fp, Restores w f g ∧ Represents r x n ∧
      state = (.expr (.val (.int n) fp) c k g.act stk g.mem, g.log))
    (.expr (.src (callNode name r es)) c k f.act stk f.mem, f.log)

def Defined {env : Cde.Dim.Env} (R : Relation env) :=
  ∀ {ps r a b}, R.symbol ps r a b → ∃ fn, b = Symbol.defined fn

def Calls {env : Cde.Dim.Env} (w : World) (P : Assertion) (R : Relation env) : Prop :=
  ∀ {ps r a b}, R.symbol ps r a b → ∃ fn, b = Symbol.defined fn ∧
    ∀ f, P f → ∀ xs es, Passed w f (actuals ps xs) es →
      Invokes w f fn.name r es (Semantics.applyInputs ps a xs)

variable {env : Cde.Dim.Env} {R : Relation env} {w : World} {P Q : Assertion}
    {s t : Context} {base b : Nat} {r : Cde.Scalar} {v : LocalVar} {f : Store}

theorem Calls.defined (h : Calls w P R) : Defined R := by
  intro _ _ _ _ rel
  obtain ⟨fn,eq,_⟩ := h rel
  exact ⟨fn,eq⟩

theorem Calls.mono (h : Calls w P R) (sub : ∀ f, Q f → P f) : Calls w Q R := by
  intro _ _ _ _ rel
  obtain ⟨fn,eq,call⟩ := h rel
  exact ⟨fn,eq,fun f pre => call f (sub f pre)⟩

theorem Automatic.scalarSlot (lp : LP64 w) (a : Automatic w f v b) (ty : v.type = scalar r) :
    Slot w f v b (bytes r) (bytes r) := by
  have dt : DataType w v.type (.int (bytes r) false) (bytes r) := by
    rw [ty]
    refine ⟨.inl ?_,(scalar_plain r).2,scalar_access lp r⟩
    obtain ⟨i,hi,_⟩ := intTy_ty (scalar_int r)
    exact ⟨i,hi⟩
  obtain ⟨blk,hb,ok,_⟩ := a.cell dt
  refine ⟨a.bound,a.declared,by rw [ty]; exact scalar_int r,dt.plain,dt.access,blk,hb,?_⟩
  simpa only [Chunk.size,Nat.zero_add] using ok

theorem Invokes.evaluate {name : String} {es : List Expr} {I : Except Fault r.denote → Assertion}
    {e : Expr} (lp : LP64 w)
    (snap : snapshot (callNode name r es) s = .ok (e,t))
    (invoke : ∀ out f, P f → I out f → Invokes w f name r es out)
    (retain : ∀ out f g, I out f → Keeps base s.locals.size f g → I out g) :
    Extends s t ∧ (Supply w base P s t → ∀ out, Evaluation w base (fun f => P f ∧ I out f) s t out
      (fun f => ScalarValue w f e r)) := by
  obtain ⟨al,align,rfl,rfl⟩ := snapshot_ok snap
  let node := callNode name r es
  let v := localVar s (scalar r) al false
  have plain : PlainLocal v := PlainLocal.of_alignment (ty := scalar r) (by
    cases r with
    | int i => cases i <;> apply decide_eq_true <;> rfl
    | _ => apply decide_eq_true; rfl) align
  have grow := Extends.declare s v #[.store #[] node] rfl plain
  refine ⟨grow,fun supply out => ⟨grow.size,_,Appends.init _ _ _,?_⟩⟩
  rintro f ⟨pre,inv⟩ tail k stk
  have res := supply.stock.result v rfl plain (Array.mem_push.mpr (.inr rfl))
    (Array.mem_push.mpr (.inr rfl))
  obtain ⟨b,slot,_,_⟩ := res.ready f pre
  apply Runs.of_exec
  refine exec_nullSeq (.done ((slot.scalarSlot (r := r) lp rfl).initPrefix ?_))
  refine (invoke out f pre inv _ _ _ notAsm_init).after ?_
  rintro x _ ⟨g,n,fp,frame,rep,rfl⟩
  obtain ⟨post,keep⟩ := supply.stock.resume f g pre frame
  obtain ⟨d,current,fresh,write⟩ := res.ready g post
  have dep := current.bound
  rw [frame.act,slot.bound] at dep
  cases dep
  have now := current.scalarSlot (r := r) lp rfl
  apply Slot.initFinish (out := Except.ok ()) (post := fun _ => _) now
  refine Runs.ok ⟨_,rfl,⟨?_,retain _ _ _ inv (keep.trans (Keeps.write fresh))⟩,keep.trans (Keeps.write fresh),?_⟩
  · have fit : n < 2 ^ (8 * bytes r) := by rw [bytes_width]; exact rep.1
    have eq : g.write b (bytes r) n =
        g.replace b ((bytesOfInt (bytes r) n).map VerifiedCC.Spike.AByte.int) :=
      congrArg (fun m => {g with mem := m}) Store.write_mem
    rw [eq]
    exact write _ (.inr ⟨_,_,_,⟨.inl (by obtain ⟨i,h,_⟩ := intTy_ty now.kind; exact ⟨i,h⟩),
      now.plain,now.access⟩,.integer fit⟩)
  · intro j kept
    obtain ⟨ty,z,h,cell⟩ := now.writeScalar rfl rep
    apply Contains.value (b := b)
    exact ⟨ty,z,h,kept.cell (.inr ⟨s.locals.size,by simp [declared],rfl⟩) cell⟩

end LeanGen.VerifiedCCde.Preservation
