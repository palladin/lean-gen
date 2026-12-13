import LeanGen.Kraken.Locations
import LeanGen.Kraken.Preservation.Kernel

/-! A typed representation of live source values. Pointers carry paths
through lexical locals, fields and subscripts. Array values can denote caller
storage or the current contents of a local array. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

export LeanGen.Native (cellCount inline_count fold_arrayDimensions depth extent
  extent_array inline_extent extent_member CellAddress suffix_depth
  LocationPath LocationPath.address LocationPath.lift_address)

/-- The linked code and call frame stay fixed throughout a kernel.
A binder extends the placement of lexical slots and the set of writable words. -/
structure World where
  image : Image
  origin : Nat
  c : Activation
  extra : Nat
  memory : DataMem → Prop
  runtime : RuntimeLinked image extra
  outside : c.caller = Std.ExtHashMap.sep (Kraken.Stack.Reserve extra c.sp.toBitVec) memory
  slots : Nat → Nat
  mutableWord : Nat → Prop
  level : Nat

/-- A logical byte range lies entirely in one allocation domain. -/
def Fits (c : Activation) (off n : Nat) : Prop :=
  off + n ≤ c.capacity * 8 ∨ bufferStart ≤ off ∧ off + n ≤ bufferStart + c.borrow.size

/-- Order borrowed storage before every nested stack allocation. -/
def rank (off : Nat) := if off < bufferStart then 2^64 + off else off - bufferStart

def Activation.address (c : Activation) (off : Nat) : UInt64 :=
  if off < bufferStart then c.sp + off.toUInt64 else c.borrow.ptr + (off-bufferStart).toUInt64

theorem Fits.add {c : Activation} {off n i : Nat} (h : Fits c off n) (le : i ≤ n) :
    c.address (off+i) = c.address off + i.toUInt64 ∧ rank (off+i) = rank off + i := by
  have := c.space
  unfold Fits at h
  simp only [Activation.address, rank, bufferStart] at *
  split <;> split <;> try omega
  · simp [Nat.toUInt64, UInt64.ofNat_add, UInt64.add_assoc, Nat.add_assoc]
  · simp [show off+i-65536 = off-65536+i by omega, Nat.toUInt64, UInt64.ofNat_add,
      UInt64.add_assoc]

/-- Representation independent of the current contents of mutable locals.
Only read-only array arguments can be captured directly by a binder. -/
def Raw (env : Dim.Env) (g : World) : (t : Ty) → t.denoteIn env → UInt64 → Prop
  | .unit, _, _ | .recordEnd, _, _ | .member .., _, _ => False
  | .scalar k, x, v => Admissible (.scalar k) v ∧ Runtime.decode k v = x
  | .bool, b, v => v = if b then 1 else 0
  | .index, i, v => v.toNat = i
  | .fin _, i, v => v.toNat = i.val
  | .ptr t r, loc, v =>
    Cde.IsBase t ∧ depth r ≤ g.level ∧ ∃ p : LocationPath env r t, loc = p.location ∧
      ∀ slots, (∀ i, i < g.level → slots i = g.slots i) →
        let a := p.address slots
        v = g.c.address a.allocation + a.displacement.toUInt64
  | .array _ (.scalar k), xs, v => Readable g.memory k xs.toArray v
  | .array _ _, _, _ => False

export LeanGen.Native (localBytes storeValue Encoded Encoded.narrow storeValue_bytes load_value)

/-- A local is a tree of consecutive leaf values. Each leaf occupies its
native number of little-endian bytes inside a frame word. -/
def Stored (env : Dim.Env) (g : World) (w : Words) :
    (t : Ty) → t.denoteIn env → Nat → Prop
  | .array n t, xs, off =>
    ∀ i : Fin (n.eval env), Stored env g w t xs[i] (off + i.val * extent env t)
  | .recordEnd, _, _ => True
  | .member _ t u, x, off =>
    Stored env g w t x.1 off ∧ Stored env g w u x.2 (off + t.recordWords * 8)
  | t, x, off => ∃ v, Raw env g t x v ∧ Encoded w off (nativeType t).bytes v

def Contents (env : Dim.Env) (g : World) (w : Words) :
    (t : Ty) → t.denoteIn env → UInt64 → Prop
  | .array n t, xs, v => Raw env g (.array n t) xs v ∨
    ∃ off, v = g.c.address off ∧ off % (leafType t).bytes = 0 ∧
      Fits g.c off (extent env (.array n t)) ∧
      (∀ i, i < extent env (.array n t) → g.mutableWord ((off+i)/8)) ∧
      Cde.IsBase t ∧ Stored env g w (.array n t) xs off
  | .member name t u, x, v =>
    let ty := Ty.member name t u
    Raw env g ty x v ∨ ∃ off, v = g.c.address off ∧ Stored env g w ty x off
  | .recordEnd, x, v =>
    Raw env g .recordEnd x v ∨ ∃ off, v = g.c.address off
  | t, x, v => Raw env g t x v

def highWater (env : Dim.Env) (g : World) : Region → Nat
  | .empty => 0
  | .local t parent => rank (g.slots (depth parent)) + extent env t

/-- Each lexical scope owns a disjoint allocation above its parent. -/
def Active (env : Dim.Env) (g : World) (w : Words) :
    (σ : Region) → σ.denoteIn env → Prop
  | .empty, _ => True
  | .local t parent, st =>
    let off := g.slots (depth parent)
    Active env g w parent st.2 ∧ Stored env g w t st.1 off ∧
    highWater env g parent ≤ rank off ∧ off % 8 = 0 ∧ Fits g.c off (extent env t) ∧
    (∀ i, i < extent env t → g.mutableWord ((off+i)/8)) ∧ Cde.Live parent t ∧ Cde.IsBase t ∧ (0 < extent env t ∨ bufferStart ≤ off)

def Protected (g : World) : Slot → Prop
  | .stack off => ¬g.mutableWord (off/8)
  | _ => True

def Earlier (s : BuildState) : Slot → Prop
  | .stack off => off < s.size
  | .address off => off < s.size
  | .literal _ => True

def Represents {env : Dim.Env} (g : World) (w : Words)
    (t : Ty) (x : t.denoteIn env) (v : Slot) : Prop :=
  Protected g v ∧ ∃ raw, Holds g.c w v raw ∧ Contents env g w t x raw

/-- A scalar-only call can preserve a borrowed buffer as part of the caller's
frame. Passing an array still requires the separate read-only array proof. -/
def CanPassArrays (g : World) (ps : List CdeTop.Param) : Prop :=
  ∀ k, CdeTop.Param.array k ∈ ps → g.c.borrow = .empty

structure Bindings {env : Dim.Env} (g : World) (R : Relation env) (w : Words) : Prop where
  value {σ t a b} : R.exp σ t a b →
    ∃ x v, a = (fun _ => .ok x) ∧ expressionAction b = pure v ∧
      Protected g v ∧ ∃ raw, Holds g.c w v raw ∧ Raw env g t x raw
  linked {ps k a b} : R.symbol ps k a b → CanPassArrays g ps ∧
    Callee g.image g.extra (AArch64Cde.callee b).name ps k (Semantics.applyInputs ps a)

/-- Static scope facts can be reused at each iteration. -/
structure Scope {env : Dim.Env} (g : World) (R : Relation env) (s : BuildState) : Prop where
  aligned : s.size % 8 = 0
  allocated {i : Nat} : g.mutableWord i → i * 8 < s.size ∨ 8192 ≤ i
  vars {σ t a b} : R.exp σ t a b → ∃ v, expressionAction b = pure v ∧ Earlier s v
  dims {i : Nat} {v} : s.dimensions[i]? = some v → Earlier s v
  linked {ps k a b} : R.symbol ps k a b → CanPassArrays g ps ∧
    Callee g.image g.extra (AArch64Cde.callee b).name ps k (Semantics.applyInputs ps a)

def Dims (env : Dim.Env) (g : World) (ds : Array Slot) (w : Words) : Prop :=
  ∀ i v, ds[i]? = some v → Protected g v ∧ ∃ raw, Holds g.c w v raw ∧ raw.toNat = env i

def Invariant {env : Dim.Env} (g : World) (R : Relation env) (ds : Array Slot)
    (σ : Region) (st : σ.denoteIn env) (d : MachineData) : Prop :=
  g.c.inside d ∧ ∃ w, g.c.storage w d ∧ Bindings g R w ∧ Dims env g ds w ∧ Active env g w σ st

def Placed (g : World) (t : BuildState) : Prop :=
  Loaded g.image g.origin t ∧ t.size ≤ g.c.final.size

end Preservation
end LeanGen.AArch64
