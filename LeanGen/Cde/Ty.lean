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

/-- Local scope types for bounded indices and arrays. A kernel can inspect a fixed
dimension directly. A parameter's length is available through the object operation `dim`. -/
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
    /-- A length or cursor, represented by `Nat` in Lean and `size_t` in C. -/
    | index
    | bool
    | unit
    | ptr (element : Ty) (home : Region)
    /-- An element position strictly below its array dimension. -/
    | fin (bound : Dim)
    | array (length : Dim) (element : Ty)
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

/-- Pointer-bearing inputs run in the pointee's home region. Scalar buffers use the empty stack. -/
abbrev inputScope (types : Dim.Types) : Ty → Type
  | .ptr _ r => r.denoteWith types
  | .array _ t => inputScope types t
  | _ => Unit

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

end Ty

/-- Object types that can occupy storage. Arrays and pointers require admissible elements.
`Ty.unit` is reserved for statement results. -/
class inductive IsBase : Ty → Prop
  | scalar (k : Scalar) : IsBase (.scalar k)
  | index : IsBase .index
  | bool : IsBase .bool
  | fin (n : Dim) : IsBase (.fin n)
  | ptr {t : Ty} {r : Region} : IsBase t → IsBase (.ptr t r)
  | array {n : Dim} {t : Ty} : IsBase t → IsBase (.array n t)

attribute [instance] IsBase.scalar IsBase.index IsBase.bool IsBase.fin
instance {t : Ty} {r : Region} [h : IsBase t] : IsBase (.ptr t r) := .ptr h
instance {n : Dim} {t : Ty} [h : IsBase t] : IsBase (.array n t) := .array h

theorem IsBase.pointee {t : Ty} {r : Region} : IsBase (.ptr t r) → IsBase t
  | .ptr h => h

theorem IsBase.element {n : Dim} {t : Ty} : IsBase (.array n t) → IsBase t
  | .array h => h

/-- C scalar and pointer values admit whole-value reads and writes. -/
class inductive ByValue : Ty → Prop
  | scalar (k : Scalar) : ByValue (.scalar k)
  | fin (n : Dim) : ByValue (.fin n)
  | index : ByValue .index
  | bool : ByValue .bool
  | ptr {t : Ty} {r : Region} : ByValue (.ptr t r)

attribute [instance] ByValue.scalar ByValue.index ByValue.bool ByValue.ptr ByValue.fin

/-- Evidence that the home state is a suffix of the currently active local stack. -/
class inductive Suffix (home : Type) : Type → Type 1
  | here : Suffix home home
  | under {σ τ : Type} (outer : Suffix home σ) : Suffix home (τ × σ)

attribute [instance] Suffix.here
instance {home σ τ : Type} [p : Suffix home σ] : Suffix home (τ × σ) := .under p

def Suffix.location {home σ α : Type} (path : Suffix home σ)
    (loc : Location home α) : Location σ α :=
  match path with
  | .here => loc
  | @Suffix.under _ _ _ parent =>
    let outer := parent.location loc
    ⟨fun s => outer.get s.2, fun v s => (s.1, outer.set v s.2), fun v s => outer.get_set v s.2⟩

/-- A result can cross a binder only when its borrowed addresses are live outside it. -/
class inductive Live (σ : Type) (types : Dim.Types) : Ty → Prop
  | scalar (k : Scalar) : Live σ types (.scalar k)
  | index : Live σ types .index
  | fin (n : Dim) : Live σ types (.fin n)
  | bool : Live σ types .bool
  | unit : Live σ types .unit
  | ptr {t : Ty} {r : Region} (p : Suffix (r.denoteWith types) σ) (h : Live σ types t) : Live σ types (.ptr t r)
  | array {n} {t : Ty} (h : Live σ types t) : Live σ types (.array n t)

attribute [instance] Live.scalar Live.index Live.fin Live.bool Live.unit
instance {types : Dim.Types} {σ : Type} {t : Ty} {r : Region}
    [p : Suffix (r.denoteWith types) σ] [h : Live σ types t] : Live σ types (.ptr t r) := .ptr p h
instance {types : Dim.Types} {σ : Type} {t : Ty} {n} [h : Live σ types t] :
    Live σ types (.array n t) := .array h

theorem Live.weaken {types : Dim.Types} {σ τ : Type} {t : Ty} [h : Live σ types t] : Live (τ × σ) types t := by
  induction h with
  | scalar | index | fin | bool | unit => constructor
  | ptr p _ ih => exact .ptr (.under p) ih
  | array _ ih => exact .array ih

/-- Identify the active local scope when borrowing an address. -/
class RegionOf (types : Dim.Types) (σ : Type) where
  region : Region
  denotes : region.denoteWith types = σ

class ObjectOf (types : Dim.Types) (α : Type) where
  ty : Ty
  denotes : ty.denoteWith types = α

variable {types : Dim.Types}

@[reducible] instance (r : Region) : RegionOf types (r.denoteWith types) := ⟨r, rfl⟩
@[reducible] instance (t : Ty) : ObjectOf types (t.denoteWith types) := ⟨t, rfl⟩
@[reducible] instance : RegionOf types Unit := ⟨.closed, rfl⟩
@[reducible] instance : RegionOf types types.Memory := ⟨.root, rfl⟩
@[reducible] instance {α σ : Type} [a : ObjectOf types α] [r : RegionOf types σ] : RegionOf types (α × σ) :=
  ⟨.local a.ty r.region, by simp only [Region.denoteWith, a.denotes, r.denotes]⟩

@[reducible] instance (k : Scalar) : ObjectOf types k.denote := ⟨.scalar k, rfl⟩
@[reducible] instance : ObjectOf types Nat := ⟨.index, rfl⟩
@[reducible] instance : ObjectOf types Bool := ⟨.bool, rfl⟩
@[reducible] instance : ObjectOf types UInt8 := ⟨.u8, rfl⟩
@[reducible] instance : ObjectOf types UInt16 := ⟨.u16, rfl⟩
@[reducible] instance : ObjectOf types UInt32 := ⟨.u32, rfl⟩
@[reducible] instance : ObjectOf types UInt64 := ⟨.u64, rfl⟩
@[reducible] instance : ObjectOf types Int8 := ⟨.i8, rfl⟩
@[reducible] instance : ObjectOf types Int16 := ⟨.i16, rfl⟩
@[reducible] instance : ObjectOf types Int32 := ⟨.i32, rfl⟩
@[reducible] instance : ObjectOf types Int64 := ⟨.i64, rfl⟩
@[reducible] instance : ObjectOf types Float32 := ⟨.f32, rfl⟩
@[reducible] instance : ObjectOf types Float := ⟨.f64, rfl⟩
@[reducible] instance (n : Dim) : ObjectOf types (types.Index n) := ⟨.fin n, rfl⟩
@[reducible] instance {α : Type} (n : Dim) [a : ObjectOf types α] :
    ObjectOf types (types.Buffer n α) :=
  ⟨.array n a.ty, by rw [Ty.denoteWith, a.denotes]⟩
@[reducible] instance {n : Nat} : ObjectOf types (Fin n) := ⟨.fin (.fixed n), types.fixedIndex n⟩
@[reducible] instance {α : Type} {n : Nat} [a : ObjectOf types α] : ObjectOf types (Vector α n) :=
  ⟨.array (.fixed n) a.ty, by simp only [Ty.denoteWith, types.fixedBuffer, a.denotes]⟩
@[reducible] instance {σ α : Type} [r : RegionOf types σ] [a : ObjectOf types α] : ObjectOf types (Location σ α) :=
  ⟨.ptr a.ty r.region, by simp only [Ty.denoteWith, a.denotes, r.denotes]⟩

/-- The selected region always describes the current scope, including symbolic extents. -/
instance {σ : Type} [r : RegionOf types σ] : Suffix (r.region.denoteWith types) σ :=
  r.denotes.symm ▸ .here

/-- A C initializer tree. Every inline array dimension has a positive fixed extent. -/
inductive Initializer (Exp : Ty → Type) : Ty → Type
  | value {t : Ty} [ByValue t] (x : Exp t) : Initializer Exp t
  | array {t : Ty} {n : Nat} (elements : Fin (n + 1) → Initializer Exp t) :
      Initializer Exp (.array (.fixed (n + 1)) t)

end LeanGen.Cde
