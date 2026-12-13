import LeanGen.Cde.Notation
import LeanGen.CdeTop.Kernel

set_option autoImplicit false

namespace LeanGen.Examples.Memory.Kernel
open scoped LeanGen.Cde

cde_struct Point where
  x : .u32
  y : .u32

cde_struct Particle where
  position : Point
  velocity : Point
  mass : .f32

/-- Move a point one step along the x-axis and compute its squared norm. -/
def pointNorm (C : Cde) (x y : C.Exp .closed .u32) : C.Stm .closed .u32 :=
  cde {
    let mut p : Point := { x := x, y := y }
    p.x := p.x + 1
    return p.x * p.x + p.y * p.y
  }

/-- Move a particle by (1, 2). The pointer to y aliases the nested field. -/
def particleMoment (C : Cde) (x y : C.Exp .closed .u32) (mass : C.Exp .closed .f32) :
    C.Stm .closed .f32 :=
  cde {
    let mut p : Particle := {
      position := { x := x, y := y }
      velocity := { x := 1, y := 2 }
      mass := mass
    }
    let py := C.addr p.position.y
    p.position.x += p.velocity.x
    C.store py (p.position.y + p.velocity.y)
    let dx := C.cast .f32 p.position.x
    let dy := C.cast .f32 p.position.y
    return p.mass * (dx * dx + dy * dy)
  }

def particleMomentProc : CdeTop.Kernel [.base .u32, .base .u32, .base .f32] .f32 := .of fun C =>
  C.argBase "x" fun x =>
    C.argBase "y" fun y =>
      C.argBase "mass" fun mass =>
        C.procBody (particleMoment C x y mass)

/-- Square each caller-owned word in place and return the number of elements visited. -/
def squareInPlace : CdeTop.MutArrayKernel .u32 .u64 := .argMutArray fun C {n} {_} xs =>
  cde {
    C.forFin n fun i => cde {
      let x := xs[i]
      xs[i] := x * x
    }
    return C.sizeOps.toUInt64 (C.dim n)
  }

/-- Each lookup consumes the index belonging to that dimension. -/
def matrixAt (C : Cde) {σ : Cde.Region} {m n}
    (a : C.Exp σ (.array m (.array n .u64)))
    (i : C.Exp σ (.fin m)) (j : C.Exp σ (.fin n)) : C.Stm σ .u64 :=
  cde { return a[i][j] }

/-- Offset tables describe ragged rows at the calling boundary. -/
def raggedAt (C : Cde) {n m} (data : C.Exp .closed (.array n .u64))
    (offsets : C.Exp .closed (.array m .index))
    (i j : C.Exp .closed .index) : C.Stm .closed .u64 :=
  cde {
    let lo := C.getAtIndex offsets i
    let hi := C.getAtIndex offsets (C.indexNext i (C.dim m))
    let width := C.indexSpan lo hi (C.dim n)
    let pos := C.sizeOps.add lo (C.indexBound j width) (C.dim n)
    return C.getAtIndex data pos
  }

/-- Read a cell of an initialized 2 × 3 inline array of UInt64 values. -/
def inlineAt (C : Cde) (cell : Fin 2 → Fin 3 → C.Exp .closed .u64)
    (i : C.Exp .closed (.fin 2)) (j : C.Exp .closed (.fin 3)) : C.Stm .closed .u64 :=
  let init := Cde.Initializer.array fun r =>
    .array fun c => .value (cell r c)
  C.newArray init fun matrix =>
    matrixAt C (C.load matrix) (C.weaken i) (C.weaken j)

/-- Follow a pointer to a pointer, retarget it, and observe both locals through a single scalar result. -/
def retarget (C : Cde) (first second : C.Exp .closed .u32) : C.Stm .closed .u64 :=
  cde {
    let mut x : .u32 := 1
    let mut z : .u32 := 10
    let toZ := C.addr z
    let mut p := C.addr x
    let pp := C.addr p
    C.store (C.load pp) first
    C.store pp toZ
    C.store (C.load pp) second
    return C.cast .u64 x * 4294967296 + C.cast .u64 z
  }

/-- Export the two writes as ordinary scalar parameters of a native procedure. -/
def retargetProc : CdeTop.Kernel [.base .u32, .base .u32] .u64 := .of fun C =>
  C.argBase "first" fun first =>
    C.argBase "second" fun second =>
      C.procBody (retarget C first second)

/-- Supply six row-major values to the fixed-size initializer. -/
def inlineEntry (C : Cde) {n} (data : C.Exp .closed (.array n .u64)) (args : Vector (C.Exp .closed .index) 2) :=
  inlineAt C (fun r c =>
    let i := C.index (r.val * 3 + c.val) (by have := USize.le_size; omega)
    C.getAtIndex data i) (C.checkFin 2 args[0]) (C.checkFin 3 args[1])

def raggedEntry (C : Cde) {n m} (data : C.Exp .closed (.array n .u64))
    (offsets : C.Exp .closed (.array m .index))
    (args : Vector (C.Exp .closed .index) 2) :=
  raggedAt C data offsets args[0] args[1]

def retargetEntry (C : Cde) {n} (data : C.Exp .closed (.array n .u32)) :=
  let word (i : C.Exp .closed .index) := C.getAtIndex data i
  retarget C (word (C.index 0)) (word (C.index 1))

end LeanGen.Examples.Memory.Kernel
