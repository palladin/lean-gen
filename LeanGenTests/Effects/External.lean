import LeanGenTests.Effects.Correctness
import LeanGen.VerifiedCCde.Effects.Correctness

/-! The same draw-and-print kernel with real external calls. -/

set_option autoImplicit false

namespace LeanGenTests.Effects.External
open LeanGen LeanGen.Effects LeanGen.VerifiedCCde.Effects

inductive Op where
  | draw
  | print
  deriving BEq, Repr

def sig : Signature Op where
  name
    | .draw => "lean_gen_draw"
    | .print => "lean_gen_print"
  distinct := by intro a b; cases a <;> cases b <;> simp
  fresh := by intro op args; cases op <;> rfl

def context (C : Cde) (send : Perform Op C) {σ : Cde.Region} : Kernel.Ctx C σ where
  random := ⟨fun use => send .draw (C.lit 0) (C.lit 0) (C.lit 0) fun x => use (C.cast .u32 x)⟩
  out := ⟨fun x => send .print (C.cast .u64 x) (C.lit 0) (C.lit 0) fun _ => C.unit⟩

def kernel : VerifiedCCde.Effects.Kernel Op [] .u64 where
  build C send := Kernel.drawAndSum C (context C send)
  construction := by
    intros
    simp only [Kernel.drawAndSum, context]
    effect_derivation

def handler {S : Type} (ctx : Spec.Ctx (StateM S)) : Handler Op S
  | .draw, _, s =>
    let (x,s') := ctx.random.nextUInt32.run s
    (x.toUInt64,s')
  | .print, args, s => (0,((ctx.out.printInt args.x.toUInt32).run s).2)

def checked := compile "draw_print_sum" sig kernel

theorem eval_eq_spec {S : Type} (ctx : Spec.Ctx (StateM S)) (s : S) (fuel : Nat) :
    (eval (handler ctx) kernel () s fuel).out = .ok ((Spec.drawAndSum ctx).run s) := by
  let draw := fun s =>
    let (x,s') := ctx.random.nextUInt32.run s
    (x.toUInt64.toUInt32,s')
  let print := fun (x : UInt32) s => ((ctx.out.printInt x.toUInt64.toUInt32).run s).2
  change Except.ok (ε := Semantics.Fault) (let (x,s') := draw s
    let (y,s'') := draw (print x s')
    (x.toUInt64 + y.toUInt64,print y s'')) = _
  simp [draw,print]
  <;> rfl

-- The Lean specification appends to an array. A host may keep the same
-- observations as a reversed list, with one marker for each draw.
def drawMarker : UInt64 := 0x100000000

def replay (second : UInt32) : Spec.Ctx (StateM (UInt32 × Array UInt64)) where
  random := ⟨do
    let (x, log) ← get
    set (second, log.push drawMarker)
    return x⟩
  out := ⟨fun x => modify fun (next, log) => (next, log.push x.toUInt64)⟩

private def recorder (second : UInt32) : Host Op (UInt32 × List UInt64) where
  sig := sig
  handle
    | .draw, _, (x, log) => (x.toUInt64, second, drawMarker :: log)
    | .print, args, (x, log) => (0, x, args.x.toUInt32.toUInt64 :: log)

private def records (s : UInt32 × Array UInt64) (h : UInt32 × List UInt64) :=
  s.1 = h.1 ∧ s.2.toList.reverse = h.2

private theorem replay_agrees (second : UInt32) :
    HandlersAgree (handler (replay second)) (recorder second).handle records := by
  rintro op args ⟨x,log⟩ ⟨y,hist⟩ ⟨rfl,rfl⟩
  have push (v : UInt64) : (log.push v).toList.reverse = v :: log.toList.reverse := by simp
  cases op with
  | draw => exact ⟨rfl,rfl,push drawMarker⟩
  | print => exact ⟨rfl,rfl,push args.x.toUInt32.toUInt64⟩

theorem correct {S : Type} (ctx : Spec.Ctx (StateM S)) {u : VerifiedCCde.Checked}
    (ok : checked = .ok u) :
    ∀ fuel, Agrees fuel "draw_print_sum" kernel (handler ctx) ⟨sig, handler ctx⟩ Eq u :=
  compile_correct (.refl _) ok

example (second : UInt32) {u : VerifiedCCde.Checked} (ok : checked = .ok u) :
    ∀ fuel, Agrees fuel "draw_print_sum" kernel (handler (replay second)) (recorder second) records u :=
  compile_correct (replay_agrees second) ok

#guard checked.isOk
#guard (eval (handler Spec.seededCtx) kernel () {seed := 42} 0).out.toOption ==
  some (1462308461, {seed := 378494188, printed := #[1083814273,378494188]})

#guard
  let r := eval (handler Spec.seededCtx) kernel () {seed := 42} 0
  r.events.map (fun x => (x.op,x.args.x,x.reply)) ==
    [(.draw,0,1083814273),(.print,1083814273,0),(.draw,0,378494188),(.print,378494188,0)]

end LeanGenTests.Effects.External
