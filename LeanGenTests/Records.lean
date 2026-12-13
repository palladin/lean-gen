import LeanGen.Examples.Memory.Correctness
import LeanGenTests.NativeCall

/-! Typed record paths, rejection of invalid initializers, and native layout checks. -/

set_option autoImplicit false

namespace LeanGenTests.Records

open LeanGen LeanGen.Testing LeanGen.Examples.Memory
open scoped LeanGen.Cde

example : Kernel.Point = Cde.Ty.record [("x", .u32), ("y", .u32)] := rfl
example : Kernel.Point.xField = .here := rfl
example : Kernel.Point.yField = .there .here := rfl
example : Cde.IsBase (.array 100 Kernel.Particle) := inferInstance
example : Kernel.Particle.massField.index = 2 := rfl
example : Kernel.Particle.massField.wordOffset = 4 := rfl

/-- error: duplicate field 'x' -/
#guard_msgs in
cde_struct Duplicate where
  x : .u32
  x : .f32

example (C : Cde) {σ : Cde.Region} (p : C.Local σ Kernel.Point) :
    (cde { p.x := p.x + 1 } : C.Stm σ .unit) =
      C.assign (C.field p Kernel.Point.xField) (C.add (C.dref (C.field p Kernel.Point.xField)) (C.u32 1)) :=
  rfl

example (C : Cde) : C.Stm .closed .u32 := by
  fail_if_success exact cde { let mut p : Kernel.Point := { x := 1 }; return p.x }
  fail_if_success exact cde { let mut p : Kernel.Point := { x := 1, x := 2, y := 3 }; return p.x }
  fail_if_success exact cde { let mut p : Kernel.Point := { x := 1, y := 2, z := 3 }; return p.x }
  fail_if_success exact cde { let mut p : Kernel.Point := { x := 1, y := 2 }; return p.z }
  fail_if_success exact cde { let mut p : Kernel.Point := { x := 1, y := 2 }; p.x := C.index 3; return p.x }
  exact cde { let mut p : Kernel.Point := { y := 4, x := 3 }; return p.x }

example (C : Cde) (p : C.Local .closed Kernel.Point) : C.Stm .closed .u32 := by
  fail_if_success exact C.ret (C.dref (C.field p Kernel.Particle.massField))
  fail_if_success exact C.assign p (C.load (C.addr p))
  fail_if_success
    have escape : C.Stm .closed (.ptr .u32 (.local Kernel.Point .closed)) :=
      cde { let mut q : Kernel.Point := { x := 3, y := 4 }; return C.addr q.x }
  exact C.ret (C.dref (C.field p Kernel.Point.xField))

example : Semantics.execute (Kernel.pointNorm Semantics.backend (fun _ => .ok 3) (fun _ => .ok 4)) =
    .ok 32 := rfl

-- A failure in a later field prevents the body from running, even if it reads only x.
private def failingInit (C : Cde) : C.Stm .closed .u32 :=
  cde {
    let mut p : Kernel.Point := { x := 3, y := C.check (C.lt (C.u32 1) (C.u32 0)) (C.u32 4) }
    return p.x
  }

example : Semantics.execute (failingInit Semantics.backend) = .error .outOfBounds := rfl

cde_struct Entry where
  tag : .u8
  value : .u32
  count : .u16

private def recordArray (C : Cde) (x y : C.Exp .closed .u32) : C.Stm .closed .u32 :=
  let init : Cde.Initializer (C.Exp .closed) (.array 2 Entry) := .array fun _ =>
    .cons (.value (C.lit 3)) (.cons (.value x) (.last (.value (C.lit 500))))
  C.withArray init fun table =>
    let first := Cde.Place.here (C.elementAddr (C.addr table) (C.fin 0))
    let second := Cde.Place.here (C.elementAddr (C.addr table) (C.fin 1))
    cde {
      second.value := y
      second.tag += 5
      second.count += 13
      let mut dst : .u32 := first.value
      dst += second.value * C.cast .u32 second.count
      return dst + C.cast .u32 first.tag + C.cast .u32 second.tag
    }

private def recordArrayProc : CdeTop.Kernel [.base .u32, .base .u32] .u32 := .of fun C =>
  C.argBase "x" fun x => C.argBase "y" fun y => C.procBody (recordArray C x y)

private def arraySpec (x y : UInt32) : UInt32 := x + y * 513 + 3 + 8

example (x y : UInt32) :
    Semantics.execute (recordArray Semantics.backend (fun _ => .ok x) (fun _ => .ok y)) =
      .ok (arraySpec x y) := by
  have initOk {α : Type} (a : α) : Vector.ofFnM (fun _ : Fin 2 => Except.ok (ε := Semantics.Fault) a) =
      .ok (Vector.ofFn fun _ : Fin 2 => a) := Vector.ofFnM_pure
  simp [recordArray, Cde.withArray, Cde.newArray, Semantics.execute, Semantics.evalInitializer,
    Cde.lit, initOk]
  rfl

cde_struct RefCell where
  link : .ptr .u32 (.local .u32 .closed)
  flag : .bool

private def pointerField (C : Cde) : C.Stm .closed .u32 :=
  cde {
    let mut x : .u32 := 1
    let mut p : RefCell := { flag := x < 2, link := C.addr x }
    if p.flag then C.store p.link 4
    return x
  }

example : Semantics.execute (pointerField Semantics.backend) = .ok 4 := rfl

def check (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) : IO Nat := do
  let particles ← NativeCall.compileProc dir runner "particle_moment"
    (Kernel.particleMomentProc runner.compiler.top)
  let particle : Differential (UInt32 × UInt32 × UInt32) Float32 (UInt32 × UInt32 × Float32) Float32 := {
    spec := fun (x, y, mass) => Spec.particleMoment x y mass.toFloat32
    adapter := ⟨fun (x, y, mass) => (x, y, mass.toFloat32), .ok⟩
    invokeMany := particles.invokeMany }
  let cases ← particle.run config #[(3, 4, 2), (0xffffffff, 0xfffffffe, 7), (0, 0xffffffff, 5),
    (0xffffffff, 42, 0), (0xfffffffe, 0xfffffffd, 0xffffffff)]
  let n ← checkReport "particle_moment" particles runner config particle cases
  let entries ← NativeCall.compileProc dir runner "record_array" (recordArrayProc runner.compiler.top)
  let arrayTest : Differential (UInt32 × UInt32) UInt32 (UInt32 × UInt32) UInt32 := {
    spec := fun (x, y) => arraySpec x y
    adapter := ⟨id, .ok⟩
    invokeMany := entries.invokeMany }
  let report ← arrayTest.run config #[(0, 0), (1, 2), (0xffffffff, 1), (0, 0xffffffff)]
  return n + (← checkReport "record_array" entries runner config arrayTest report)

end LeanGenTests.Records
