set_option autoImplicit false

namespace LeanGen.Examples.Memory.Spec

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

end LeanGen.Examples.Memory.Spec
