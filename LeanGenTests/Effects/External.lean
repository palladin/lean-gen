import LeanGenTests.Effects.Correctness
import LeanGen.VerifiedCCde.Effects.Correctness

/-! The same draw-and-print kernel with real external calls. -/

set_option autoImplicit false

namespace LeanGenTests.Effects.External
open LeanGen LeanGen.Effects LeanGen.VerifiedCCde.Effects

inductive Op : List Cde.Scalar → Cde.Ty → Type where
  | draw : Op [] .u32
  | printInt : Op [.u32] .unit

def sig : Signature Op where
  name
    | .draw => "lean_gen_draw"
    | .printInt => "lean_gen_print"
  distinct := by intro _ _ _ _ a b; cases a <;> cases b <;> simp
  fresh := by intro _ _ op args; cases op <;> rfl

def context (C : Cde) (send : Perform Op C) {σ : Cde.Region} : Kernel.Ctx C σ where
  random := ⟨fun use => send.call .draw args[] use⟩
  out := ⟨fun x => send.emit .printInt args[x]⟩

-- Wrong arity, argument width and result usage must fail before lowering.
example (C : Cde) (send : Perform Op C) {σ : Cde.Region}
    (x : C.Exp σ .u32) (_wide : C.Exp σ .u64) : C.Stm σ .unit := by
  fail_if_success exact send.emit .printInt args[]
  fail_if_success exact send.emit .printInt args[_wide]
  fail_if_success exact send.call .draw args[x] fun _ => C.unit
  fail_if_success exact send.emit .draw args[]
  fail_if_success exact send.call .printInt args[x] fun _ => C.unit
  exact send.emit .printInt args[x]

def kernel : VerifiedCCde.Effects.Kernel Op [] .u64 where
  build C send := Kernel.drawAndSum C (context C send)
  construction := by
    intros
    simp only [Kernel.drawAndSum, context]
    effect_derivation

def handler {S : Type} (ctx : Spec.Ctx (StateM S)) : Handler Op S
  | _, _, .draw, args[], s => ctx.random.nextUInt32.run s
  | _, _, .printInt, args[x], s => (ctx.out.printInt x).run s

def checked := compile "draw_print_sum" sig kernel

theorem eval_eq_spec {S : Type} (ctx : Spec.Ctx (StateM S)) (s : S) (fuel : Nat) :
    (eval (handler ctx) kernel () s fuel).out = .ok ((Spec.drawAndSum ctx).run s) := rfl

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
    | .draw, args[], (x, log) => (x, second, drawMarker :: log)
    | .printInt, args[v], (x, log) => ((), x, v.toUInt64 :: log)

private def records (s : UInt32 × Array UInt64) (h : UInt32 × List UInt64) :=
  s.1 = h.1 ∧ s.2.toList.reverse = h.2

private theorem replay_agrees (second : UInt32) :
    HandlersAgree (handler (replay second)) (recorder second).handle records := by
  rintro _ _ op args ⟨x,log⟩ ⟨y,hist⟩ ⟨rfl,rfl⟩
  have push (v : UInt64) : (log.push v).toList.reverse = v :: log.toList.reverse := by simp
  cases op with
  | draw => cases args; exact ⟨rfl,rfl,push drawMarker⟩
  | printInt =>
    cases args with
    | cons v rest => cases rest; exact ⟨rfl,rfl,push v.toUInt64⟩

theorem correct {S : Type} (ctx : Spec.Ctx (StateM S)) {u : VerifiedCCde.Checked}
    (ok : checked = .ok u) :
    ∀ fuel, Agrees fuel "draw_print_sum" kernel (handler ctx) ⟨sig, handler ctx⟩ Eq u :=
  compile_correct (HandlersAgree.refl (handler ctx)) ok

example (second : UInt32) {u : VerifiedCCde.Checked} (ok : checked = .ok u) :
    ∀ fuel, Agrees fuel "draw_print_sum" kernel (handler (replay second)) (recorder second) records u :=
  compile_correct (replay_agrees second) ok

-- Compare the emitted declarations directly with the host's C prototypes.
#guard checked.toOption.any fun u =>
  let imports := u.ast.functions.filter (·.body.isNone)
  let t := VerifiedCCde.scalar .u32
  imports.size == 2 &&
    imports.any (fun f => f.name == "lean_gen_draw" && f.type.same (.mk t [] false true)) &&
    imports.any (fun f => f.name == "lean_gen_print" &&
      f.type.same (.mk (VerifiedCCde.qual .void) [t] false true))

#guard (eval (handler Spec.seededCtx) kernel () {seed := 42} 0).out.toOption ==
  some (1462308461, {seed := 378494188, printed := #[1083814273,378494188]})

inductive Action where
  | drew (x : UInt32)
  | printed (x : UInt32)
  deriving BEq

/-- Read the returned draw or the printed argument from a typed event. -/
def observation (e : Event Op) : Action :=
  match e with
  | @Event.mk _ _ (some _) .draw .nil x => .drew x
  | @Event.mk _ _ none .printInt (.cons x .nil) _ => .printed x

#guard
  let r := eval (handler Spec.seededCtx) kernel () {seed := 42} 0
  r.events.map observation ==
    [.drew 1083814273,.printed 1083814273,.drew 378494188,.printed 378494188]

end LeanGenTests.Effects.External
