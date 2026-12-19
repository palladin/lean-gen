import LeanGen.VerifiedCCde.Compiler

/-! Independent kernels can share one checked C translation unit. Keep their
original final programs available to both interpreters. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde

inductive Export where
  | kernel {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
      (build : (C : CdeTop.Operations) → C.Proc ps r)
  | writable {ps : List CdeTop.Param} {k r : Cde.Scalar} (name : String)
      (build : (C : CdeTop) → C.Proc ps r (some k))

def Export.build : Export → Except String Function
  | .kernel name p => procedure name (p top)
  | .writable name p => procedure name (p top)

def Export.valid : Export → Prop
  | .kernel _ p => CdeTop.Operations.BuiltFromOperations p
  | .writable _ p => CdeTop.BuiltWritable p

def compileCollection (entries : Array Export) : Except String Checked :=
  entries.mapM Export.build >>= compile

end LeanGen.VerifiedCCde
