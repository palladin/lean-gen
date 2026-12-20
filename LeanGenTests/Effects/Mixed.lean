import LeanGen.VerifiedCCde.Effects.Correctness

/-! Calls with different widths, signed arguments and floating-point replies. -/

set_option autoImplicit false

namespace LeanGenTests.Effects.Mixed
open LeanGen LeanGen.Effects LeanGen.VerifiedCCde.Effects

inductive Op : List Cde.Scalar → Cde.Ty → Type where
  | update : Op [.u64, .u64, .i16, .u8] .u64
  | echo : Op [.f64] .f64

def sig : Signature Op where
  name
    | .update => "lean_gen_update"
    | .echo => "lean_gen_echo"
  distinct := by intro _ _ _ _ a b; cases a <;> cases b <;> simp
  fresh := by intro _ _ op args; cases op <;> rfl

-- Each iteration reads the previous reply from an array.
def update : Kernel Op [.base .u64] .u64 where
  build C send x :=
    C.newArray (.array fun _ : Fin 1 => .value x) fun p =>
      C.seq (C.for_ (C.index 0) (C.index 2) fun i =>
        send.call .update args[C.arrayGet' (C.load p) (C.fin 0), C.sizeOps.toUInt64 i,
          C.lit (-2), C.lit 12] fun reply =>
          C.arraySet (.here p) (C.fin 0) reply)
        (C.ret (C.arrayGet' (C.load p) (C.fin 0)))
  construction := by effect_derivation

def echo : Kernel Op [.base .f64] .f64 where
  build C send x := send.call .echo args[x] fun y => C.ret y
  construction := by effect_derivation

def step (x i : UInt64) (bias : Int16) (delta : UInt8) : UInt64 :=
  x + i + bias.toInt64.toUInt64 + delta.toUInt64

def updateTwice (x : UInt64) := step (step x 0 (-2) 12) 1 (-2) 12

def handler : Handler Op (List UInt64)
  | _, _, .update, args[x,i,bias,delta], log =>
    (step x i bias delta, x :: log)
  | _, _, .echo, args[x], log => (x, log)

def checked :=
  VerifiedCCde.compile #[function "update_twice" sig update, function "echo_float" sig echo]

#guard checked.isOk
#guard !(compile "lean_gen_update" sig echo).isOk
#guard !(compile "main" sig update).isOk
#guard (eval handler update 5 [] 0).out.toOption == some (26, [15,5])
#guard (eval handler echo (-2.5) [] 0).out.toOption == some (-2.5, [])

end LeanGenTests.Effects.Mixed
