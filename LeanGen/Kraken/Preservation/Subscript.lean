import LeanGen.Kraken.Preservation.Input

/-! Array subscripts over packed arguments and nested local arrays. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {st : σ.denoteIn env} {w' : Words} {off n : Nat} {x : t.denoteIn env}
    {dim : Dim} {xs : (Ty.array dim t).denoteIn env}

variable {p : Slot} {addr : UInt64}

theorem Raw.buffer {xs : (Ty.array dim t).denoteIn env}
    (input : Raw env g (.array dim t) xs addr) :
    ∃ k, t = .scalar k := by
  cases t with
  | scalar => exact ⟨_,rfl⟩
  | _ => exact False.elim input

theorem Contents.base (a : Contents env g w (.array dim t) xs addr) : Cde.IsBase t := by
  rcases a with input | ⟨_,_,_,_,_,base,_⟩
  · obtain ⟨k, rfl⟩ := input.buffer
    exact .scalar k
  · exact base

theorem Contents.kept (a : Contents env g w (.array dim t) xs addr)
    (ctx : Scope g R s) (keep : Kept s w w') : Contents env g w' (.array dim t) xs addr := by
  rcases a with input | ⟨off,rfl,align,fits,owned,base,stored⟩
  · exact .inl input
  · have res : Resident env g w (.array dim t) xs off := ⟨.array base,align,fits,owned,stored⟩
    exact (res.kept ctx keep).contents

theorem Contents.subscript (a : Contents env g w (.array dim t) xs addr)
    (ctx : Scope g R s) (i : Fin (dim.eval env))
    (ptr : Operand g s w p (addr + (i.val * extent env t).toUInt64)) :
    Evaluates g R s w st t (AArch64Cde.read t p) (.ok xs[i]) := by
  rcases a with input | ⟨off,rfl,align,fits,owned,base,stored⟩
  · obtain ⟨k, rfl⟩ := input.buffer
    have bound : i.val < xs.toArray.size := by rw [Vector.size_toArray]; exact i.isLt
    have h : Readable g.memory k xs.toArray addr := input
    rw [read_value]
    obtain ⟨x,ok,eq,tail,cell⟩ := h i bound
    rw [Vector.getElem_toArray] at eq
    refine Evaluates.make (raw := x) (show Raw env g (.scalar k) xs[i] x from ⟨ok,eq⟩) ?_
    intro u w1 e k' scope out z
    have eq : extent env (.scalar k) = k.width/8 := by
      simp [extent, cellCount, leafType, nativeType, LeanGen.Native.NativeType.bytes]
    rw [eq] at ptr
    apply produces_read scope (ptr.keep e k').2.2 ok
    exact fetch_cell (k := k) cell
  · have res : Resident env g w (.array dim t) xs off := ⟨.array base,align,fits,owned,stored⟩
    have := child_end (t := t) i
    rw [← (fits.add (i := i.val * extent env t) (by omega)).1] at ptr
    exact (res.child i).read ctx ptr

theorem Expression.arrayGet
    {a : (Semantics.kernelOperations env).Exp σ (.array dim t)} {b : kernelOperations.Exp σ (.array dim t)}
    {x : (Semantics.kernelOperations env).Exp σ (.fin dim)} {y : kernelOperations.Exp σ (.fin dim)}
    (da : Derives R (.exp σ (.array dim t)) a b) (dx : Derives R (.exp σ (.fin dim)) x y)
    (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).arrayGet' a x) (kernelOperations.arrayGet' b y) := by
  constructor
  intro g s z out ctx built placed lev st w d pre
  change (do
    let i ← expressionAction b
    let j ← expressionAction y
    AArch64Cde.read t (← AArch64Cde.element t i j) : Build Slot).run s = _ at built
  obtain ⟨i,u,run,rest⟩ := Build.bind_ok built
  have e := ctx.expr da run
  have tail (j : Slot) := (Forward.element t i j).bind (Forward.readAt t)
  have pl := placed.before ((ctx.expr dx).bind tail rest)
  refine (left.run ctx run pl lev st w d pre).bind ?_
  intro xs q hit
  apply At.cases hit
  rintro data ⟨w1,state,keep,early,safe,addr,read,val⟩
  have ptr : Operand g u w1 i addr := ⟨early,safe,read⟩
  have ev : Evaluates g R u w1 st t (do
      let j ← expressionAction y
      AArch64Cde.read t (← AArch64Cde.element t i j)) (do return xs[← x st]) := by
    refine (right.eval lev).bind (ctx.expr dx) tail ?_
    intro m w2 j v idx f k fin num
    refine (Evaluates.element val.base (ptr.keep f k)
      (fin.of_index (x := idx.val) num)).let_ (Forward.element ..) (Forward.readAt t) ?_
    intro n w3 p bits h k' dest eq
    obtain rfl : bits = addr + (idx.val * extent env t).toUInt64 := UInt64.toNat_inj.mp eq
    exact (val.kept (ctx.advance e) (k.trans f.size k')).subscript (ctx.advance ((e.trans f).trans h)) idx dest
  exact (ev.run (.refl _) (.refl _ _) (ctx.advance e) rest placed data
    (state.change e.dims)).weaken fun _ _ h => ⟨h.1,h.2.before e keep⟩


end Preservation
end LeanGen.AArch64
