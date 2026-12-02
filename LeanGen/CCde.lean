import LeanGen.Cde

set_option autoImplicit false

namespace LeanGen.CCde

structure ArrayView where
  data : String
  size : String

abbrev Code := StateM Nat String

private def fresh (stem : String) : StateM Nat String := do
  let n ← get
  set (n + 1)
  return s!"{stem}{n}"

private def indent (s : String) : String :=
  String.intercalate "\n" (s.splitOn "\n" |>.map ("  " ++ ·))

/-- Direct C interpretation. UInt64 intermediates and explicit truncations
preserve the intended UInt32 modular arithmetic despite integer promotions. -/
abbrev backend : Cde where
  Exp _ _ := String
  Mut _ _ := String
  Arr _ := ArrayView
  Stm _ _ := Code
  u32 x := s!"UINT32_C({x.toNat})"
  index i := s!"((size_t){i})"
  add x y := s!"((uint32_t)((uint64_t)({x}) + (uint64_t)({y})))"
  mul x y := s!"((uint32_t)((uint64_t)({x}) * (uint64_t)({y})))"
  logAnd x y := s!"((uint32_t)(({x}) & ({y})))"
  equal x y := s!"(({x}) == ({y}))"
  arrayLen array := array.size
  arrayGet' array i := s!"{array.data}[{i}]"
  dref loc := loc
  assign loc value := pure s!"{loc} = {value};"
  unit := pure ""
  seq p q := do
    let ps ← p
    let qs ← q
    return ps ++ "\n" ++ qs
  if_ p yes no := do
    let ys ← yes
    let ns ← no
    if ns.isEmpty then
      return s!"if ({p}) \{\n{indent ys}\n}"
    else
      return s!"if ({p}) \{\n{indent ys}\n} else \{\n{indent ns}\n}"
  letL x body := do
    let name ← fresh "v"
    let b ← body name
    return s!"\{\n{indent (s!"const uint32_t {name} = {x};\n{b}")}\n}"
  newRef initial body := do
    let name ← fresh "acc"
    let b ← body name
    return s!"\{\n{indent (s!"uint32_t {name} = {initial};\n{b}")}\n}"
  weaken x := x
  weakenMut x := x
  for_ lower upper body := do
    let lo ← fresh "lo"
    let hi ← fresh "hi"
    let i ← fresh "i"
    let b ← body i
    return s!"\{\n" ++ indent
      (s!"const size_t {lo} = {lower};\nconst size_t {hi} = {upper};\n" ++
       s!"for (size_t {i} = {lo}; {i} < {hi}; ++{i}) \{\n{indent b}\n}") ++ "\n}"
  ret value := pure s!"return {value};"

/-- Wrap a closed scalar-returning kernel. C callers must provide n readable
elements. The printer and external compiler are covered by differential tests. -/
def render (name : String) (program : backend.Stm Unit UInt32) : String :=
  let body := (program.run 0).1
  s!"uint32_t {name}(size_t n, const uint32_t *input) \{\n" ++
    indent body ++ "\n}\n"

def preamble : String := "#include <stdint.h>\n#include <stddef.h>\n\n"

end LeanGen.CCde
