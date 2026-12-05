import LeanGen.Cde
import Std.Data.HashSet.Basic

set_option autoImplicit false

namespace LeanGen.CCde

private structure RenderState where
  nextName : Nat := 0
  largestIndex : Nat := 0
  reads : Std.HashSet String := {}

private abbrev Code := StateM RenderState String

/-- A C expression with its object scope and result type. -/
structure Exp (σ α : Type) where
  private mk ::
  private code : Code

/-- An assignable C local in scope `σ`. -/
structure Mut (σ α : Type) where
  private mk ::
  private name : String

/-- A C statement with its object scope and result type. -/
structure Stm (σ α : Type) where
  private mk ::
  private code : Code

/-- A C array parameter and its length, indexed by element type. -/
structure ArrayView (α : Type) where
  private mk ::
  private data : String
  private size : String

/-- The read-only array parameter of the current kernel calling convention. -/
def input : ArrayView UInt32 := ⟨"input", "n"⟩

private def fresh (stem : String) : Code := do
  let n ← modifyGet fun s => (s.nextName, { s with nextName := s.nextName + 1 })
  return s!"{stem}{n}"

private def readName (name : String) : Code := do
  modify fun s => { s with reads := s.reads.insert name }
  return name

private def RenderState.discardUnused (state : RenderState) (name : String) : String :=
  if state.reads.contains name then "" else s!"(void){name};\n"

private def indent (s : String) : String :=
  s
    |>.splitOn "\n"
    |>.map ("  " ++ ·)
    |> String.intercalate "\n"

private def localBlock (decl name value body : String) : Code := do
  let unused := (← get) |>.discardUnused name
  return "{\n" ++ indent (s!"{decl} {name} = {value};\n" ++ unused ++ body) ++ "\n}"

/-- Direct C interpretation. UInt64 intermediates and explicit truncations
preserve the intended UInt32 modular arithmetic despite integer promotions. -/
abbrev backend : Cde where
  Exp := Exp
  Mut := Mut
  Arr := ArrayView
  Stm := Stm
  u32 x := ⟨pure s!"UINT32_C({x.toNat})"⟩
  index i _ := ⟨do
    modify fun s => { s with largestIndex := max i s.largestIndex }
    return s!"((size_t)UINT64_C({i}))"⟩
  add x y := ⟨do return s!"((uint32_t)((uint64_t)({← x.code}) + (uint64_t)({← y.code})))"⟩
  mul x y := ⟨do return s!"((uint32_t)((uint64_t)({← x.code}) * (uint64_t)({← y.code})))"⟩
  modConst x n _ := ⟨do return s!"((uint32_t)(({← x.code}) % UINT32_C({n.toNat})))"⟩
  gt x y := ⟨do return s!"({← x.code}) > ({← y.code})"⟩
  logAnd x y := ⟨do return s!"((uint32_t)(({← x.code}) & ({← y.code})))"⟩
  equal x y := ⟨do return s!"({← x.code}) == ({← y.code})"⟩
  arrayLen array := ⟨readName array.size⟩
  arrayGet' array i := ⟨do return s!"{← readName array.data}[{← i.code}]"⟩
  dref loc := ⟨readName loc.name⟩
  assign loc value := ⟨do return s!"{loc.name} = {← value.code};"⟩
  unit := ⟨pure ""⟩
  seq p q := ⟨do return (← p.code) ++ "\n" ++ (← q.code)⟩
  if_ p yes no := ⟨do
    let condition ← p.code
    let ys ← yes.code
    let ns ← no.code
    if ns.isEmpty then
      return s!"if ({condition}) \{\n{indent ys}\n}"
    else
      return s!"if ({condition}) \{\n{indent ys}\n} else \{\n{indent ns}\n}"⟩
  letL x body := ⟨do
    let value ← x.code
    let name ← fresh "v"
    let b ← body ⟨readName name⟩ |>.code
    localBlock "const uint32_t" name value b⟩
  newRef initial body := ⟨do
    let value ← initial.code
    let name ← fresh "acc"
    let b ← body ⟨name⟩ |>.code
    localBlock "uint32_t" name value b⟩
  weaken x := ⟨x.code⟩
  weakenMut x := ⟨x.name⟩
  for_ lower upper body := ⟨do
    let lowerBound ← lower.code
    let upperBound ← upper.code
    let lo ← fresh "lo"
    let hi ← fresh "hi"
    let i ← fresh "i"
    let b ← body ⟨pure i⟩ |>.code
    return s!"\{\n" ++ indent
      (s!"const size_t {lo} = {lowerBound};\nconst size_t {hi} = {upperBound};\n" ++
       s!"for (size_t {i} = {lo}; {i} < {hi}; ++{i}) \{\n{indent b}\n}") ++ "\n}"⟩
  ret value := ⟨do return s!"return {← value.code};"⟩

/-- Wrap a closed scalar-returning kernel. C callers must provide n readable
elements. When cross-compiling, the target must represent the index literals used. -/
def render (name : String) (program : backend.Stm Unit UInt32) : String :=
  let (body, state) := program.code |>.run {}
  let check := if state.largestIndex == 0 then "" else
    s!"_Static_assert(SIZE_MAX >= UINT64_C({state.largestIndex}), \"index literal exceeds SIZE_MAX\");\n"
  let unused := state.discardUnused input.size ++ state.discardUnused input.data
  s!"uint32_t {name}(size_t n, const uint32_t *input) \{\n" ++
    indent (check ++ unused ++ body) ++ "\n}\n"

def preamble : String := "#include <stdint.h>\n#include <stddef.h>\n\n"

end LeanGen.CCde
