import LeanGen.Kraken.Preservation.Transfer

/-! Row-major address computation at machine width, including nested dimensions. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {ty : NativeType} {p i : Slot} {raw addr : UInt64} {off : Nat}
    {st : σ.denoteIn env} {w' : Words}

theorem leaf_width (base : Cde.IsBase t) : Width (leafType t).bytes := by
  induction base with
  | scalar k => exact native_width (ty := .scalar k) (by
      cases k with
      | int i => cases i <;> decide
      | _ => decide)
  | array _ ih => exact ih
  | _ => unfold Width; exact of_decide_eq_true rfl

theorem scalar_word {k : Cde.Scalar} (x : k.denote) :
    Raw env g (.scalar k) x (k.toBits x).toUInt64 := by
  have fit : k.toBits x < UInt64.size :=
    Nat.lt_of_lt_of_le (k.toBits_lt x) (Nat.pow_le_pow_right (by decide) (scalarWidth k).2)
  exact ⟨scalar_fits x, by rw [Runtime.decode, Nat.toUInt64,
    UInt64.toNat_ofNat_of_lt' fit, Cde.Scalar.ofBits_toBits]⟩

theorem Raw.admissible {x : t.denoteIn env} (rep : Raw env g t x raw) :
    Admissible (nativeType t) raw := by
  cases t with
  | unit => exact False.elim rep
  | scalar => exact rep.1
  | bool =>
    change raw = if (x : Bool) then 1 else 0 at rep
    subst raw
    cases x <;> exact ⟨by decide,by decide⟩
  | _ => change 0 < 64 ∧ raw.toNat < 2 ^ 64; exact ⟨by decide,raw.toNat_lt_size⟩

def rowOffset (dims : List Dim) (i : Slot) : Build Slot :=
  dims.foldlM (fun acc dim => do Build.bin .size .mul acc (← AArch64Cde.dimension dim)) i

theorem Forward.rowOffset (dims : List Dim) (i : Slot) : Forward (Preservation.rowOffset dims i) :=
  Forward.fold fun _ _ => (Forward.dimension _).bind fun _ => Forward.bin ..

theorem Evaluates.rowOffset (dims : List Dim) {j : Nat} (o : Operand g s w i j.toUInt64) :
    Evaluates g R s w st .index (Preservation.rowOffset dims i)
      (.ok (dims.foldl (fun acc n => acc * n.eval env) j).toUInt64.toNat) := by
  induction dims generalizing s w i j with
  | nil => exact Evaluates.operand o rfl
  | cons n rest ih =>
    rw [Preservation.rowOffset, List.foldlM_cons, List.foldl_cons, bind_assoc]
    have tail (l : Slot) := (Forward.bin .size .mul i l).bind (Forward.rowOffset rest)
    refine (Evaluates.dim n).let_ (Forward.dimension _) tail ?_
    intro u w1 v y e k dim rep
    refine (Evaluates.bin .mul (o.keep e k) dim rfl).let_ (Forward.bin ..) (Forward.rowOffset rest) ?_
    intro z w2 out bits f k' result eq
    change y.toNat = n.eval env at rep
    change bits.toNat = (binResult .size .mul j.toUInt64 y).toNat at eq
    have same : bits = (j * n.eval env).toUInt64 := by
      rw [← UInt64.toNat_inj, eq, ← rep, Nat.toUInt64, UInt64.ofNat_mul, UInt64.ofNat_toNat]
      rfl
    subst bits
    exact ih result

theorem Evaluates.element {j : Nat} (base : Cde.IsBase t)
    (ptr : Operand g s w p addr) (idx : Operand g s w i j.toUInt64) :
    Evaluates g R s w st .index (AArch64Cde.element t p i)
      (.ok (addr + (j * extent env t).toUInt64).toNat) := by
  change Evaluates _ _ _ _ _ _ (Preservation.rowOffset (arrayDimensions t) i >>=
    fun off => Build.offset (leafType t) p off) _
  refine (Evaluates.rowOffset _ idx).let_ (Forward.rowOffset ..) (fun _ => Forward.offset ..) ?_
  intro u w1 v y e k stride rep
  change y.toNat = ((arrayDimensions t).foldl (fun acc n => acc * n.eval env) j).toUInt64.toNat at rep
  rw [fold_arrayDimensions] at rep
  have eq : (y.toNat * (leafType t).bytes).toUInt64 = (j * extent env t).toUInt64 := by
    rw [rep, extent, ← Nat.mul_assoc, Nat.toUInt64, UInt64.ofNat_mul, UInt64.ofNat_toNat,
      UInt64.ofNat_mul, UInt64.ofNat_mul, UInt64.ofNat_mul]
  rw [← eq]
  refine Evaluates.make (raw := addr + (y.toNat * (leafType t).bytes).toUInt64) rfl ?_
  intro z w2 f h ctx out q
  exact produces_offset ctx ((ptr.keep e k).keep f h).2.2 (stride.keep f h).2.2 (leaf_width base)



theorem Operand.of_index {x : Nat} (o : Operand g s w i raw) (rep : raw.toNat = x) :
    Operand g s w i x.toUInt64 := by
  subst x
  rwa [Nat.toUInt64, UInt64.ofNat_toNat]

theorem Evaluates.address {act : Build Slot} {x : t.denoteIn env}
    (h : Evaluates g R s w st .index act (.ok addr.toNat)) (rep : Raw env g t x addr) :
    Evaluates g R s w st t act (.ok x) := by
  constructor
  intro a z out w0 e k ctx run pl d pre
  refine eventually_weaken _ _ _ _ ?_ (h.run e k ctx run pl d pre)
  rintro q ⟨pc, w', state, keep, early, safe, bits, read, eq⟩
  have same : bits = addr := UInt64.toNat_inj.mp eq
  subst bits
  exact ⟨pc, w', state, keep, early, safe, addr, read, rep.contents⟩

variable {r : Region} {n : Dim}

theorem Raw.element {p : Cde.Location (r.denoteIn env) ((Ty.array n t).denoteIn env)}
    (h : Raw env g (.ptr (.array n t) r) p addr) (i : Fin (n.eval env)) :
    Raw env g (.ptr t r) (Semantics.elementLocation p i) (addr + (i.val * extent env t).toUInt64) := by
  obtain ⟨base, lev, parent, rfl, read⟩ := h
  refine ⟨base.element, lev, .element parent i, rfl, ?_⟩
  intro slots eq
  simp only [read slots eq, LocationPath.address, Nat.toUInt64, UInt64.ofNat_add, UInt64.add_assoc]

theorem Raw.field {s : Ty} {p : Cde.Location (r.denoteIn env) (s.denoteIn env)}
    (h : Raw env g (.ptr s r) p addr) (f : Cde.Field s t) :
    Raw env g (.ptr t r) (Semantics.fieldLocation (types := .ofEnv env) f p)
      (addr + (f.wordOffset * 8).toUInt64) := by
  induction f generalizing addr with
  | here =>
    obtain ⟨base, lev, parent, rfl, read⟩ := h
    cases base with
    | member _ _ a _ =>
      refine ⟨a, lev, .first parent, rfl, ?_⟩
      intro slots eq
      rw [read slots eq, Cde.Field.wordOffset, Nat.zero_mul, show Nat.toUInt64 0 = 0 by rfl, UInt64.add_zero]
      rfl
  | @there name head rest u f ih =>
    obtain ⟨base, lev, parent, rfl, read⟩ := h
    cases base with
    | member _ _ _ b =>
      rw [Cde.Field.wordOffset, Nat.add_mul, Nat.toUInt64, UInt64.ofNat_add, ← UInt64.add_assoc]
      apply ih (p := Semantics.restLocation parent.location)
      refine ⟨b, lev, .rest parent, rfl, ?_⟩
      intro slots eq
      simp only [read slots eq, LocationPath.address, Nat.toUInt64, UInt64.ofNat_add, UInt64.add_assoc]

theorem Expression.fieldAddr {src : Ty} (f : Cde.Field src t)
    {a : (Semantics.kernelOperations env).Exp σ (.ptr src r)}
    {b : kernelOperations.Exp σ (.ptr src r)}
    (da : Derives R (.exp σ (.ptr src r)) a b) (e : Expression R a b) :
    Expression R ((Semantics.kernelOperations env).fieldAddr a f) (kernelOperations.fieldAddr b f) := by
  let i : Slot := .literal f.wordOffset.toUInt64.toNat
  refine Expression.of_eval (act := do Build.offset .ptr (← expressionAction b) i) rfl ?_
  intro g s w st ctx lev
  change Evaluates g R s w st (.ptr t r) _
    (do return Semantics.fieldLocation (types := .ofEnv env) f (← a st))
  refine (e.eval lev).bind (ctx.expr da) (fun _ => Forward.offset ..) ?_
  intro u w1 j raw p h k ptr val
  refine Evaluates.make (val.field f) ?_
  intro z w2 d l scope out q
  have idx : Holds g.c w2 i f.wordOffset.toUInt64 := by
    have := Holds.lit (c := g.c) (w := w2) f.wordOffset.toUInt64.toNat_lt_size
    rwa [Nat.toUInt64, UInt64.ofNat_toNat] at this
  have same : (f.wordOffset * 8).toUInt64 =
      (f.wordOffset.toUInt64.toNat * Native.NativeType.ptr.bytes).toUInt64 := by
    simp only [Nat.toUInt64, UInt64.ofNat_mul, UInt64.ofNat_toNat]
    rfl
  rw [same]
  exact produces_offset scope (ptr.keep d l).2.2 idx (by unfold Width; decide)

theorem Expression.borrow {path : Cde.Suffix r σ}
    {a : (Semantics.kernelOperations env).Exp σ (.ptr t r)}
    {b : kernelOperations.Exp σ (.ptr t r)}
    (da : Derives R (.exp σ (.ptr t r)) a b) (e : Expression R a b) :
    Expression R (@(Semantics.kernelOperations env).borrow _ _ _ path a)
      (@kernelOperations.borrow _ _ _ path b) := by
  refine Expression.of_eval (act := expressionAction b >>= pure) (by simp; rfl) ?_
  intro g s w st ctx lev
  change Evaluates g R s w st (.ptr t σ) _ (do return path.location (types := .ofEnv env) (← a st))
  refine (e.eval lev).bind (ctx.expr da) Forward.pure ?_
  intro u w1 i raw x h k input val
  obtain ⟨base, _, p, rfl, read⟩ := val
  refine Evaluates.operand input ⟨base,lev,p.lift path, (p.lift_location path).symm, ?_⟩
  intro slots same
  rw [LocationPath.lift_address]
  exact read slots same

theorem Expression.elementAddr
    {a : (Semantics.kernelOperations env).Exp σ (.ptr (.array n t) r)}
    {b : kernelOperations.Exp σ (.ptr (.array n t) r)}
    {x : (Semantics.kernelOperations env).Exp σ (.fin n)} {y : kernelOperations.Exp σ (.fin n)}
    (da : Derives R (.exp σ (.ptr (.array n t) r)) a b) (dx : Derives R (.exp σ (.fin n)) x y)
    (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).elementAddr a x)
      (kernelOperations.elementAddr b y) := by
  refine Expression.of_eval (act := do
    AArch64Cde.element t (← expressionAction b) (← expressionAction y)) rfl ?_
  intro g s w st ctx lev
  change Evaluates g R s w st (.ptr t r) _ (do return Semantics.elementLocation (← a st) (← x st))
  refine (left.eval lev).bind (ctx.expr da) (fun _ => (ctx.expr dx).bind fun _ => Forward.element ..) ?_
  intro u w1 i v p f h ptr val
  refine (right.eval lev).bind (ctx.expr dx) (fun _ => Forward.element ..) ?_
  intro z w2 j raw idx e k fin num
  exact (Evaluates.element val.1.element (ptr.keep e k)
    (fin.of_index (x := idx.val) num)).address (val.element idx)

end Preservation
end LeanGen.AArch64
