import LeanGen.Cde.Scalar

set_option autoImplicit false

namespace LeanGen.Cde

/-- A typed projection into shared storage. Copies of a location access the same cell. -/
structure Location (σ α : Type) where
  get : σ → α
  set : α → σ → σ
  get_set : ∀ value state, get (set value state) = value := by intros; rfl

/-- The cell most recently added to a local stack. -/
abbrev Location.fst {σ α : Type} : Location (α × σ) α where
  get := Prod.fst
  set value state := (value, state.2)

/-- An array dimension is fixed by the generator or bound by the procedure signature. -/
inductive Dim where
  | fixed (size : Nat)
  | param (slot : Nat)
  deriving DecidableEq, Repr

@[reducible] instance (n : Nat) : OfNat Dim n := ⟨.fixed n⟩
@[reducible] instance : Coe Nat Dim := ⟨.fixed⟩

/-- Assign a length to each procedure dimension slot for one interpretation. -/
abbrev Dim.Env := Nat → Nat

abbrev Dim.eval (env : Dim.Env) : Dim → Nat
  | .fixed n => n
  | .param i => env i

/-- Concrete storage types used when interpreting an object region in a dimension environment. -/
structure Dim.Types where
  Index : Dim → Type
  Buffer : Dim → Type → Type
  fixedIndex (n : Nat) : Index (.fixed n) = Fin n
  fixedBuffer (n : Nat) (α : Type) : Buffer (.fixed n) α = Vector α n
  /-- Caller-owned storage for pointers supplied to a raw kernel. -/
  Memory : Type := Unit

/-- Interpret scope types in one invocation's dimension environment. -/
abbrev Dim.Types.ofEnv (env : Dim.Env) (memory : Type := Unit) : Dim.Types where
  Memory := memory
  Index n := Fin (n.eval env)
  Buffer n α := Vector α (n.eval env)
  fixedIndex _ := rfl
  fixedBuffer _ _ := rfl

mutual
  /-- Object types. A pointer records the lexical region in which its address is valid. -/
  inductive Ty where
    | scalar (kind : Scalar)
    /-- A length or cursor, represented by `Nat` in the semantics and a 64-bit word on AArch64. -/
    | index
    | bool
    | unit
    | ptr (element : Ty) (home : Region)
    /-- An element position strictly below its array dimension. -/
    | fin (bound : Dim)
    | array (length : Dim) (element : Ty)
    /-- The end of a record's field list. -/
    | recordEnd
    | member (name : String) (field rest : Ty)
    deriving DecidableEq

  /-- The object locals available when taking an address. Regions erase on emission. -/
  inductive Region where
    /-- The caller's writable storage. -/
    | root
    /-- The empty local stack of a kernel with value-only inputs. -/
    | closed
    | local (cell : Ty) (parent : Region)
    deriving DecidableEq
end

mutual
  abbrev Ty.denoteWith (types : Dim.Types) : Ty → Type
    | .scalar k => k.denote
    | .index => Nat
    | .bool => Bool
    | .unit => Unit
    | .fin n => types.Index n
    | .ptr t r => Location (r.denoteWith types) (t.denoteWith types)
    | .array n t => types.Buffer n (t.denoteWith types)
    | .recordEnd => Unit
    | .member _ t rest => t.denoteWith types × rest.denoteWith types

  abbrev Region.denoteWith (types : Dim.Types) : Region → Type
    | .root => types.Memory
    | .closed => Unit
    | .local t r => t.denoteWith types × r.denoteWith types
end

abbrev Ty.denoteIn (env : Dim.Env) := Ty.denoteWith (.ofEnv env)
abbrev Region.denoteIn (env : Dim.Env) := Region.denoteWith (.ofEnv env)

abbrev Ty.denote := Ty.denoteIn (fun _ => 0)
abbrev Region.denote := Region.denoteIn (fun _ => 0)

namespace Ty

/-- Pointer-bearing inputs require the pointee's home region. A value buffer adds no
storage requirement to the rest of the arguments. -/
abbrev inputScope (t : Ty) (outer : Region := .closed) : Region := match t with
  | .ptr _ r => r
  | .array _ element => inputScope element outer
  | .member _ t u => inputScope t (inputScope u outer)
  | _ => outer

@[match_pattern] abbrev u8 := scalar .u8
@[match_pattern] abbrev u16 := scalar .u16
@[match_pattern] abbrev u32 := scalar .u32
@[match_pattern] abbrev u64 := scalar .u64
@[match_pattern] abbrev i8 := scalar .i8
@[match_pattern] abbrev i16 := scalar .i16
@[match_pattern] abbrev i32 := scalar .i32
@[match_pattern] abbrev i64 := scalar .i64
@[match_pattern] abbrev f32 := scalar .f32
@[match_pattern] abbrev f64 := scalar .f64

/-- Named fields in declaration order. Names are part of the object type. -/
abbrev record : List (String × Ty) → Ty
  | [] => .recordEnd
  | (name, t) :: fields => .member name t (record fields)

end Ty

/-- A typed projection. A proof of membership determines both the name and the type. -/
inductive Field : Ty → Ty → Type
  | here {name t rest} : Field (.member name t rest) t
  | there {name t rest u} : Field rest u → Field (.member name t rest) u

/-- Declaration order, independent of the target layout. -/
def Field.index {s t : Ty} : Field s t → Nat
  | .here => 0
  | .there f => f.index + 1

/-- Scalar and pointer values admit whole-value reads and writes. -/
class inductive ByValue : Ty → Prop
  | scalar (k : Scalar) : ByValue (.scalar k)
  | fin (n : Dim) : ByValue (.fin n)
  | index : ByValue .index
  | bool : ByValue .bool
  | ptr {t : Ty} {r : Region} : ByValue (.ptr t r)

attribute [instance] ByValue.scalar ByValue.index ByValue.bool ByValue.ptr ByValue.fin

/-- A field holds a by-value cell or a nested record. Arrays may contain records. -/
class inductive FieldType : Ty → Prop
  | value {t : Ty} : ByValue t → FieldType t
  | recordEnd : FieldType .recordEnd
  | member {name t u} : FieldType (.member name t u)

attribute [instance] FieldType.member FieldType.recordEnd
instance {t : Ty} [h : ByValue t] : FieldType t := .value h

/-- Object types that can occupy storage. Arrays and pointers require admissible elements.
`Ty.unit` is reserved for statement results. -/
class inductive IsBase : Ty → Prop
  | scalar (k : Scalar) : IsBase (.scalar k)
  | index : IsBase .index
  | bool : IsBase .bool
  | fin (n : Dim) : IsBase (.fin n)
  | ptr {t : Ty} {r : Region} : IsBase t → IsBase (.ptr t r)
  | array {n : Dim} {t : Ty} : IsBase t → IsBase (.array n t)
  | recordEnd : IsBase .recordEnd
  | member {name t u} : FieldType t → FieldType u → IsBase t → IsBase u → IsBase (.member name t u)

instance {name : String} {t u : Ty} [a : FieldType t] [b : FieldType u] [c : IsBase t] [d : IsBase u] :
    IsBase (.member name t u) := .member a b c d

attribute [instance] IsBase.recordEnd IsBase.scalar IsBase.index IsBase.bool IsBase.fin
instance {t : Ty} {r : Region} [h : IsBase t] : IsBase (.ptr t r) := .ptr h
instance {n : Dim} {t : Ty} [h : IsBase t] : IsBase (.array n t) := .array h

theorem IsBase.pointee {t : Ty} {r : Region} : IsBase (.ptr t r) → IsBase t
  | .ptr h => h

theorem IsBase.element {n : Dim} {t : Ty} : IsBase (.array n t) → IsBase t
  | .array h => h

/-- A structural path from the current scope to an enclosing storage region. -/
class inductive Suffix (home : Region) : Region → Type
  | here : Suffix home home
  | under {σ : Region} {t : Ty} (outer : Suffix home σ) : Suffix home (.local t σ)

attribute [instance] Suffix.here
instance {home σ : Region} {t : Ty} [p : Suffix home σ] : Suffix home (.local t σ) := .under p

/-- Interpret a lexical path in the evaluator's concrete state for this invocation. -/
def Suffix.location {types : Dim.Types} {home σ : Region} {α : Type} (path : Suffix home σ)
    (loc : Location (home.denoteWith types) α) : Location (σ.denoteWith types) α :=
  match path with
  | .here => loc
  | .under parent =>
    let outer := parent.location (types := types) loc
    ⟨fun s => outer.get s.2, fun v s => (s.1, outer.set v s.2), fun v s => outer.get_set v s.2⟩

/-- A result can cross a binder when every address in it remains live in the enclosing region. -/
class inductive Live (σ : Region) : Ty → Prop
  | scalar (k : Scalar) : Live σ (.scalar k)
  | index : Live σ .index
  | fin (n : Dim) : Live σ (.fin n)
  | bool : Live σ .bool
  | unit : Live σ .unit
  | ptr {t : Ty} {r : Region} (p : Suffix r σ) (h : Live σ t) : Live σ (.ptr t r)
  | array {n} {t : Ty} (h : Live σ t) : Live σ (.array n t)
  | recordEnd : Live σ .recordEnd
  | member {name t u} : Live σ t → Live σ u → Live σ (.member name t u)

instance {σ : Region} {name : String} {t u : Ty} [a : Live σ t] [b : Live σ u] :
    Live σ (.member name t u) := .member a b

attribute [instance] Live.recordEnd Live.scalar Live.index Live.fin Live.bool Live.unit
instance {σ r : Region} {t : Ty} [p : Suffix r σ] [h : Live σ t] : Live σ (.ptr t r) := .ptr p h
instance {σ : Region} {t : Ty} {n} [h : Live σ t] : Live σ (.array n t) := .array h

theorem Live.weaken {σ : Region} {cell t : Ty} [h : Live σ t] : Live (.local cell σ) t := by
  induction h with
  | scalar | index | fin | bool | unit => constructor
  | ptr p _ ih => exact .ptr (.under p) ih
  | array _ ih => exact .array ih
  | recordEnd => exact .recordEnd
  | member _ _ a b => exact .member a b

/-- An initializer tree for local storage. Every inline array dimension has a positive fixed extent. -/
inductive Initializer (Exp : Ty → Type) : Ty → Type
  | value {t : Ty} [ByValue t] (x : Exp t) : Initializer Exp t
  | array {t : Ty} {n : Nat} (elements : Fin (n + 1) → Initializer Exp t) :
      Initializer Exp (.array (.fixed (n + 1)) t)
  | last {name : String} {t : Ty} [FieldType t] (x : Initializer Exp t) :
      Initializer Exp (.member name t .recordEnd)
  | cons {name next : String} {t u rest : Ty} [FieldType t] (x : Initializer Exp t)
      (xs : Initializer Exp (.member next u rest)) :
      Initializer Exp (.member name t (.member next u rest))

end LeanGen.Cde
