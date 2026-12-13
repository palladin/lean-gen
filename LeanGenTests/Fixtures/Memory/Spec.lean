set_option autoImplicit false

namespace LeanGenTests.Fixtures.Memory.Spec

def pointNorm (x y : UInt32) : UInt32 :=
  let x' := x + 1
  x' * x' + y * y

/-- Coordinates wrap as UInt32 before conversion to single precision. -/
def particleMoment (x y : UInt32) (mass : Float32) : Float32 :=
  let dx := (x + 1).toFloat32
  let dy := (y + 2).toFloat32
  mass * (dx * dx + dy * dy)

def squareInPlace (xs : Array UInt32) : Nat × Array UInt32 :=
  (xs.size, xs.map fun x => x * x)

def matrixAt {rows cols : Nat} (matrix : Vector (Vector UInt64 cols) rows)
    (i : Fin rows) (j : Fin cols) : UInt64 :=
  matrix[i][j]

def raggedAt (rows : Array (Array UInt64)) (i j : Nat) : Option UInt64 := do
  let row ← rows[i]?
  row[j]?

/-- The two writes in Oleg's retargeting example are observed independently. -/
def retarget (first second : UInt32) : UInt32 × UInt32 := (first, second)

end LeanGenTests.Fixtures.Memory.Spec
