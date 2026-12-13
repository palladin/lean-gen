import LeanGen.Kraken.Native
import LeanGen.Semantics

/-! A path into a live allocation has two interpretations. The evaluator follows it
to a typed getter and setter. The compiler computes a byte offset from the same
field and array layout. Extending the scope preserves both interpretations. -/

set_option autoImplicit false

namespace LeanGen.Native
open Cde (Region Ty Dim)

/-- Number of consecutive leaf cells occupied by one value, before conversion to bytes. -/
def cellCount (env : Dim.Env) : Ty → Nat
  | .array n t => n.eval env * cellCount env t
  | .recordEnd => 0
  | .member _ t u => t.recordWords + u.recordWords
  | _ => 1

theorem inline_count {t : Ty} (env : Dim.Env) (h : Cde.FieldType t) :
    cellCount env t = t.recordWords := by
  cases h with
  | value v => cases v <;> rfl
  | _ => rfl

/-- The compiler's multiplication of nested dimensions yields the semantic row stride. -/
theorem fold_arrayDimensions (env : Dim.Env) (t : Ty) (start : Nat) :
    (arrayDimensions t).foldl (fun acc n => acc * n.eval env) start = start * cellCount env t := by
  induction t using cellCount.induct generalizing start with
  | case1 n t ih =>
    simpa only [arrayDimensions, cellCount, List.foldl_cons, Nat.mul_assoc] using ih (start * n.eval env)
  | case2 | case3 => rfl
  | case4 t notArray notEnd notMember =>
    cases t <;> first
      | exact (Nat.mul_one start).symm
      | exact (notArray _ _ rfl).elim
      | exact (notEnd rfl).elim
      | exact (notMember _ _ _ rfl).elim

/-- Projections into a live lexical allocation. -/
inductive LocationPath (env : Dim.Env) : Region → Ty → Type where
  | here {r t} : LocationPath env (.local t r) t
  | outer {r t cell} : LocationPath env r t → LocationPath env (.local cell r) t
  | element {r n t} : LocationPath env r (.array n t) → Fin (n.eval env) → LocationPath env r t
  | first {r name t u} : LocationPath env r (.member name t u) → LocationPath env r t
  | rest {r name t u} : LocationPath env r (.member name t u) → LocationPath env r u

/-- The typed getter and setter interpreted by the source evaluator. -/
def LocationPath.location {env : Dim.Env} {r : Region} {t : Ty} :
    LocationPath env r t → Cde.Location (r.denoteIn env) (t.denoteIn env)
  | .here => .fst
  | .outer loc => Semantics.Location.weaken loc.location
  | .element base i => Semantics.elementLocation base.location i
  | .first base => Semantics.firstLocation base.location
  | .rest base => Semantics.restLocation base.location

/-- Stack slots are numbered from the outside so entering a nested local preserves outer addresses. -/
def depth : Region → Nat
  | .empty => 0
  | .local _ parent => depth parent + 1

/-- Byte size of a value in the native layout. -/
def extent (env : Dim.Env) (t : Ty) := cellCount env t * (leafType t).bytes

theorem extent_array (env : Dim.Env) (n : Dim) (t : Ty) :
    extent env (.array n t) = n.eval env * extent env t := by
  simp only [extent, cellCount, leafType, Nat.mul_assoc]

theorem inline_extent {t : Ty} (env : Dim.Env) (h : Cde.FieldType t) :
    extent env t ≤ t.recordWords * 8 := by
  rw [extent, inline_count env h]
  exact Nat.mul_le_mul_left _ (NativeType.bytes_le_word _)

theorem extent_member (env : Dim.Env) (name : String) (t u : Ty) :
    extent env (.member name t u) = t.recordWords * 8 + u.recordWords * 8 :=
  Nat.add_mul ..

/-- Both the allocation base and the displacement within it count bytes. -/
structure CellAddress where
  allocation : Nat
  displacement : Nat

/-- Resolve an lvalue using the frame's assignment of lexical slots to physical allocations. -/
def LocationPath.address {env : Dim.Env} (slots : Nat → Nat) {r : Region} {t : Ty} :
    LocationPath env r t → CellAddress
  | @LocationPath.here _ parent _ => ⟨slots (depth parent), 0⟩
  | .outer loc => loc.address slots
  | .element base i =>
    let a := base.address slots
    { a with displacement := a.displacement + i.val * extent env t }
  | .first base => base.address slots
  | @LocationPath.rest _ _ _ head _ base =>
    let a := base.address slots
    { a with displacement := a.displacement + head.recordWords * 8 }

variable {env : Dim.Env} {σ : Region} {t : Ty}

/-- Add the selected field or element displacement to the allocation base. -/
def LocationPath.offset (p : LocationPath env σ t) (slots : Nat → Nat) :=
  let a := p.address slots
  a.allocation + a.displacement

theorem LocationPath.element_offset {slots : Nat → Nat} {dim : Dim}
    (p : LocationPath env σ (.array dim t)) (i : Fin (dim.eval env)) :
    (p.element i).offset slots = p.offset slots + i.val * extent env t := by
  simp only [offset, address, Nat.add_assoc]

theorem LocationPath.rest_offset {slots : Nat → Nat} {u : Ty} {name : String}
    (p : LocationPath env σ (.member name t u)) :
    p.rest.offset slots = p.offset slots + t.recordWords * 8 := by
  simp only [offset, address, Nat.add_assoc]

/-- Weaken a path through arbitrarily many enclosing locals, as required by a borrow. -/
def LocationPath.lift {env : Dim.Env} {r outer : Region} {t : Ty} (p : LocationPath env r t) :
    Cde.Suffix r outer → LocationPath env outer t
  | .here => p
  | .under h => .outer (p.lift h)

theorem LocationPath.lift_location {env : Dim.Env} {r outer : Region} {t : Ty} (p : LocationPath env r t)
    (scope : Cde.Suffix r outer) :
    (p.lift scope).location = scope.location (types := .ofEnv env) p.location := by
  induction scope with
  | here => rfl
  | under parent ih => exact congrArg Semantics.Location.weaken ih

theorem LocationPath.lift_address {env : Dim.Env} {r outer : Region} {t : Ty} (p : LocationPath env r t)
    (scope : Cde.Suffix r outer) (slots : Nat → Nat) : (p.lift scope).address slots = p.address slots := by
  induction scope with
  | here => rfl
  | under parent ih => exact ih

theorem suffix_depth {r σ : Region} (path : Cde.Suffix r σ) : depth r ≤ depth σ := by
  induction path with
  | here => exact Nat.le_refl _
  | under _ ih => rw [depth]; omega

theorem LocationPath.agree {env : Dim.Env} {σ : Region} {t : Ty}
    {a b : Nat → Nat} (p : LocationPath env σ t)
    (same : ∀ i, i < depth σ → a i = b i) : p.address a = p.address b := by
  induction p with
  | here => rw [address, address, same _ (Nat.lt_succ_self _)]
  | outer _ ih => exact ih fun i lt => same i (Nat.lt_succ_of_lt lt)
  | first _ ih | rest _ ih | element _ _ ih => rw [address, address, ih same]

end LeanGen.Native
