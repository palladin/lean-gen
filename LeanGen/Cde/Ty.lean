import LeanGen.Cde.Scalar

set_option autoImplicit false

namespace LeanGen.Cde

/-- A typed projection into shared storage. Copies of a location access the same cell. -/
structure Location (σ α : Type) where
  get : σ → α
  set : α → σ → σ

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
    | root
    | local (cell : Ty) (parent : Region)
    deriving DecidableEq
end

mutual
  abbrev Ty.denoteIn (env : Dim.Env) : Ty → Type
    | .scalar k => k.denote
    | .index => Nat
    | .bool => Bool
    | .unit => Unit
    | .fin n => Fin (n.eval env)
    | .ptr t r => Location (r.denoteIn env) (t.denoteIn env)
    | .array n t => Vector (t.denoteIn env) (n.eval env)

  abbrev Region.denoteIn (env : Dim.Env) : Region → Type
    | .root => Unit
    | .local t r => t.denoteIn env × r.denoteIn env
end

abbrev Ty.denote := Ty.denoteIn (fun _ => 0)
abbrev Region.denote := Region.denoteIn (fun _ => 0)

namespace Ty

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
    ⟨fun s => outer.get s.2, fun v s => (s.1, outer.set v s.2)⟩

/-- A result can cross a binder only when its borrowed addresses are live outside it. -/
class inductive Live (σ : Type) (env : Dim.Env) : Ty → Prop
  | scalar (k : Scalar) : Live σ env (.scalar k)
  | index : Live σ env .index
  | fin (n : Dim) : Live σ env (.fin n)
  | bool : Live σ env .bool
  | unit : Live σ env .unit
  | ptr {t : Ty} {r : Region} (p : Suffix (r.denoteIn env) σ) (h : Live σ env t) : Live σ env (.ptr t r)
  | array {n} {t : Ty} (h : Live σ env t) : Live σ env (.array n t)

attribute [instance] Live.scalar Live.index Live.fin Live.bool Live.unit
instance {env : Dim.Env} {σ : Type} {t : Ty} {r : Region}
    [p : Suffix (r.denoteIn env) σ] [h : Live σ env t] : Live σ env (.ptr t r) := .ptr p h
instance {env : Dim.Env} {σ : Type} {t : Ty} {n} [h : Live σ env t] :
    Live σ env (.array n t) := .array h

theorem Live.weaken {env : Dim.Env} {σ τ : Type} {t : Ty} [h : Live σ env t] : Live (τ × σ) env t := by
  induction h with
  | scalar | index | fin | bool | unit => constructor
  | ptr p _ ih => exact .ptr (.under p) ih
  | array _ ih => exact .array ih

/-- Identify the active local scope when borrowing an address. -/
class RegionOf (env : Dim.Env) (σ : Type) where
  region : Region
  denotes : region.denoteIn env = σ

class ObjectOf (env : Dim.Env) (α : Type) where
  ty : Ty
  denotes : ty.denoteIn env = α

variable {env : Dim.Env}

@[reducible] instance (r : Region) : RegionOf env (r.denoteIn env) := ⟨r, rfl⟩
@[reducible] instance (t : Ty) : ObjectOf env (t.denoteIn env) := ⟨t, rfl⟩
@[reducible] instance : RegionOf env Unit := ⟨.root, rfl⟩
@[reducible] instance {α σ : Type} [a : ObjectOf env α] [r : RegionOf env σ] : RegionOf env (α × σ) :=
  ⟨.local a.ty r.region, by simp only [Region.denoteIn, a.denotes, r.denotes]⟩

@[reducible] instance (k : Scalar) : ObjectOf env k.denote := ⟨.scalar k, rfl⟩
@[reducible] instance : ObjectOf env Nat := ⟨.index, rfl⟩
@[reducible] instance : ObjectOf env Bool := ⟨.bool, rfl⟩
@[reducible] instance : ObjectOf env UInt8 := ⟨.u8, rfl⟩
@[reducible] instance : ObjectOf env UInt16 := ⟨.u16, rfl⟩
@[reducible] instance : ObjectOf env UInt32 := ⟨.u32, rfl⟩
@[reducible] instance : ObjectOf env UInt64 := ⟨.u64, rfl⟩
@[reducible] instance : ObjectOf env Int8 := ⟨.i8, rfl⟩
@[reducible] instance : ObjectOf env Int16 := ⟨.i16, rfl⟩
@[reducible] instance : ObjectOf env Int32 := ⟨.i32, rfl⟩
@[reducible] instance : ObjectOf env Int64 := ⟨.i64, rfl⟩
@[reducible] instance : ObjectOf env Float32 := ⟨.f32, rfl⟩
@[reducible] instance : ObjectOf env Float := ⟨.f64, rfl⟩
@[reducible] instance {n : Nat} : ObjectOf env (Fin n) := ⟨.fin (.fixed n), rfl⟩
@[reducible] instance {α : Type} {n : Nat} [a : ObjectOf env α] : ObjectOf env (Vector α n) :=
  ⟨.array (.fixed n) a.ty, by simp only [Ty.denoteIn, Dim.eval, a.denotes]⟩
@[reducible] instance {σ α : Type} [r : RegionOf env σ] [a : ObjectOf env α] : ObjectOf env (Location σ α) :=
  ⟨.ptr a.ty r.region, by simp only [Ty.denoteIn, a.denotes, r.denotes]⟩

/-- The selected region always describes the current scope, including symbolic extents. -/
instance {σ : Type} [r : RegionOf env σ] : Suffix (r.region.denoteIn env) σ :=
  r.denotes.symm ▸ .here

/-- A C initializer tree. Every inline array dimension has a positive fixed extent. -/
inductive Initializer (Exp : Ty → Type) : Ty → Type
  | value {t : Ty} [ByValue t] (x : Exp t) : Initializer Exp t
  | array {t : Ty} {n : Nat} (elements : Fin (n + 1) → Initializer Exp t) :
      Initializer Exp (.array (.fixed (n + 1)) t)

end LeanGen.Cde
