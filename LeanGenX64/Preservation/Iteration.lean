import LeanGenX64.Preservation.Counter

/-! Loop body invariants and bindings of the saved limit and current index. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {lo hi : Slot} {low limit : UInt64} {body : Slot → Build Unit}
    {head done : String} {i : Nat} {st : σ.denoteIn env}

variable {f : (Semantics.kernelOperations env).Exp σ t → (Semantics.kernelOperations env).Stm σ .unit}
    {k : kernelOperations.Exp σ t → kernelOperations.Stm σ .unit}
    {work : Nat → σ.denoteIn env → Except Semantics.Fault (Unit × σ.denoteIn env)}

def fixed (x : t.denoteIn env) : (Semantics.kernelOperations env).Exp σ t := fun _ => .ok x

/-- Keeping the already evaluated upper bound in scope makes its slot survive
a body containing arbitrary writes. The bound is never reevaluated. -/
def IterationBody {env : Dim.Env} (R : Relation env) {σ : Region} {t : Ty}
    (f : (Semantics.kernelOperations env).Exp σ t → (Semantics.kernelOperations env).Stm σ .unit)
    (k : kernelOperations.Exp σ t → kernelOperations.Stm σ .unit) : Prop :=
  ∀ {i l} (limit : Nat) (hi : Slot),
    Statement ((R.bind (σ := σ) (t := t) i l).bind (σ := σ) (t := .index) (fixed limit) (operand hi))
      (f i) (k l)

theorem Bindings.top {st : σ.denoteIn env} {x : t.denoteIn env} {v : Slot}
    (bs : Bindings g (R.bind (σ := σ) (t := t) (fixed x) (operand v)) w) :
    Protected g v ∧ ∃ raw, Holds g.c w v raw ∧ Raw env g t x raw := by
  obtain ⟨y, i, eq, slot, saved⟩ := bs.value .here
  obtain rfl : x = y := Except.ok.inj (congrFun eq st)
  obtain rfl : v = i := congrArg (fun p : Build Slot =>
    ((p.run g.c.final).toOption.map Prod.fst).getD default) slot
  exact saved

theorem Holds.index {x : UInt64} {off : Nat} (h : Holds g.c w (.stack off) x) :
    w (off / 8) = x := by
  cases h
  simp

def iteration {σ : Region} {t : Ty} (k : kernelOperations.Exp σ t → kernelOperations.Stm σ .unit)
    (v : Slot) : Build Unit := Functor.discard (statementAction (k (operand v)))

theorem iterations (ctx : Scope g R s) (lev : depth σ = g.level) (room : s.size/8 < g.c.capacity)
    (body : IterationBody R f k)
    (index : ∀ i, i < limit.toNat → ∃ x : t.denoteIn env,
      work i = f (fixed x) ∧ ∀ v : UInt64, Raw env g t x v ↔ v.toNat = i) :
    Iterations R g s hi limit (σ := σ) (iteration k) work := by
  intro a z step run placed i hi' st d h
  obtain ⟨x, eq, rep⟩ := index i hi'
  rw [eq]
  obtain ⟨w, pre, bound, val⟩ := h
  have align : s.size / 8 * 8 = s.size := by have := ctx.aligned; omega
  have early : Earlier a (.stack s.size) := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) step.size
  have free : Protected g (.stack s.size) := by
    intro used
    have := g.c.space
    have := ctx.allocated used
    omega
  have save : Holds g.c w (.stack s.size) (w (s.size/8)) := by
    have read := Holds.slot (c := g.c) (w := w) room
    rwa [align] at read
  have before : Extends s (withCounter s) :=
    ⟨List.prefix_refl _, Nat.le_add_right .., rfl, rfl, Or.inr ⟨by
      have hb := g.c.bound
      change s.size + 8 ≤ 32768
      unfold Activation.capacity Build.frameBytes Frame.frameBytes at room
      omega, by simp [withCounter]⟩⟩
  have e := before.trans step
  have idxScope := (ctx.advance e).bind (σ := σ) (t := t) (x := x) early
  have both := idxScope.bind (σ := σ) (t := .index) (x := limit.toNat) (bound.1.mono e.size)
  have bs := pre.2.2.1.bind (σ := σ) free save ((rep _).mpr val)
  have bs' := bs.bind (σ := σ) (t := .index) (x := limit.toNat) bound.2.1 bound.2.2 rfl
  have start := pre.change e.dims
  refine ((body (i := fixed x) (l := operand (.stack s.size)) limit.toNat hi).discard both run
    placed lev st d ⟨pre.1,w,pre.2.1,bs',start.2.2.2⟩).weaken ?_
  rintro r q ⟨pc, ins, w', stored, binds, dims, active⟩
  obtain ⟨safe, raw, read, boundEq⟩ := binds.top (st := st)
  obtain ⟨_, bits, read', idx⟩ := binds.drop.top (st := st)
  have same : raw = limit := UInt64.toNat_inj.mp boundEq
  subst raw
  rw [e.dims] at dims
  refine ⟨pc,w', ⟨ins,stored,binds.drop.drop,dims,active⟩, ⟨bound.1,safe,read⟩, ?_⟩
  rw [read'.index]
  exact (rep _).mp idx



theorem Observes.bind_eq {m : Image} {α β : Type} {q : MachineState}
    {src : Except Semantics.Fault α} {cont : α → Except Semantics.Fault β}
    {p : α → MachineState → Prop} {post : β → MachineState → Prop}
    (h : Observes m src p q)
    (k : ∀ x, src = .ok x → ∀ r, p x r → Observes m (cont x) post r) :
    Observes m (src >>= cont) post q := by
  cases src with
  | ok x => exact Observes.before h (k x rfl)
  | error f => cases f <;> exact h

theorem Statement.counted
    {left right : Build Slot} {lower upper : Except Semantics.Fault Nat} {out : Option Slot}
    (df : ∀ {i l}, Derives (R.bind i l) (.stm σ .unit) (f i) (k l))
    (ok : IterationBody R f k)
    (ctx : Scope g R s) (lev : depth σ = g.level)
    (lf : Forward left) (rf : Forward right)
    (leftOk : ∀ w, Evaluates g R s w st .index left lower)
    (rightOk : ∀ w, Evaluates g R s w st .index right upper)
    (index : ∀ n, upper = .ok n → ∀ i, i < n → ∃ x : t.denoteIn env,
      work i = f (fixed x) ∧ ∀ v : UInt64, Raw env g t x v ↔ v.toNat = i)
    (built : (do
      let x ← left
      let y ← right
      Build.counted x y (iteration k)
      return none : Build (Option Slot)).run s = .ok (out,u)) (placed : Placed g u) :
    Simulates g.image g.origin s u (do
      let x ← lower
      let y ← upper
      Semantics.loop work x (y-x) st) (Invariant g R s.dimensions σ st)
      (Returned g R s u σ .unit out) := by
  intro d hd
  obtain ⟨w, pre⟩ := hd.state (s := s)
  obtain ⟨i, m, lRun, rest⟩ := Build.bind_ok built
  obtain ⟨j, n, rRun, rem⟩ := Build.bind_ok rest
  obtain ⟨_, final, action, eq⟩ := Build.bind_ok rem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
  have fw : ∀ v, Forward (iteration k v) := by
    intro v
    have form := df (i := fun _ => .error .outOfBounds) (l := operand v)
    have h : Forward (statementAction (k (operand v))) :=
      form.interpret Forward.laws (ctx.stable.bind (Forward.pure v))
    exact h.discard
  have pl := placed.before (Forward.counted fw action)
  have e := lf lRun
  have h := rf rRun
  refine ((leftOk w).run (.refl _) (.refl _ _) ctx lRun (pl.before h) d pre).bind ?_
  intro a q hq
  apply At.cases hq
  rintro d' ⟨w', inv, keep, early, safe, low, read, val⟩
  refine ((rightOk w).run e keep (ctx.advance e) rRun pl d' (inv.change e.dims)).bind_eq ?_
  intro b okB r hr
  apply At.cases hr
  rintro d'' ⟨w'', inv', keep', before, prot, high, held, bits⟩
  change low.toNat = a at val
  change high.toNat = b at bits
  subst a b
  have prior := e.trans h
  refine (counted_simulates (f := work) (ctx.advance prior) action placed fw
    (fun _ sc cap => iterations sc lev cap ok (index _ okB)) (inv'.change h.dims)
    (read.kept early keep') ⟨before,prot,held⟩).weaken ?_
  rintro r q ⟨pc, ret⟩
  rw [prior.dims] at ret
  cases r
  exact ⟨pc, ret.unit (s := s)⟩

theorem Statement.for_ {a b : (Semantics.kernelOperations env).Exp σ .index}
    {x y : kernelOperations.Exp σ .index}
    {f : (Semantics.kernelOperations env).Exp σ .index → (Semantics.kernelOperations env).Stm σ .unit}
    {k : kernelOperations.Exp σ .index → kernelOperations.Stm σ .unit}
    (da : Derives R (.exp σ .index) a x) (db : Derives R (.exp σ .index) b y)
    (df : ∀ {i l}, Derives (R.bind i l) (.stm σ .unit) (f i) (k l))
    (left : Expression R a x) (right : Expression R b y) (ok : IterationBody R f k) :
    Statement R ((Semantics.kernelOperations env).for_ a b f) (kernelOperations.for_ x y k) := by
  constructor
  intro g s u out ctx built placed lev st
  exact Statement.counted (work := fun i => f (fixed i)) df ok ctx lev (ctx.expr da) (ctx.expr db)
    (fun _ => left.eval (Nat.le_of_eq lev)) (fun _ => right.eval (Nat.le_of_eq lev))
    (fun _ _ i _ => ⟨i,rfl,fun _ => Iff.rfl⟩) built placed

theorem Statement.forFin {n : Dim}
    {f : (Semantics.kernelOperations env).Exp σ (.fin n) → (Semantics.kernelOperations env).Stm σ .unit}
    {k : kernelOperations.Exp σ (.fin n) → kernelOperations.Stm σ .unit}
    (df : ∀ {i l}, Derives (R.bind i l) (.stm σ .unit) (f i) (k l))
    (ok : IterationBody R f k) :
    Statement R ((Semantics.kernelOperations env).forFin n f) (kernelOperations.forFin n k) := by
  constructor
  intro g s u out ctx built placed lev st
  let work : Nat → σ.denoteIn env → Except Semantics.Fault (Unit × σ.denoteIn env) :=
    fun i x => if h : i < n.eval env then f (fixed ⟨i,h⟩) x else .error .outOfBounds
  have zero (w : Words) : Evaluates g R s w st .index (Build.literal .size 0) (.ok 0) := by
    rw [show Build.literal .size 0 = pure (.literal 0) by simp [Build.literal, LeanGen.Native.NativeType.bytes]]
    exact Evaluates.operand (raw := 0) ⟨trivial,trivial,.lit (by decide)⟩ rfl
  refine Statement.counted (work := work) df ok ctx lev (Forward.literal ..) (Forward.dimension n)
    zero (fun _ => Evaluates.dim n) ?_ built placed
  intro limit eq i lt
  obtain rfl := Except.ok.inj eq
  exact ⟨⟨i,lt⟩, by funext x; simp [work,lt], fun _ => Iff.rfl⟩

end Preservation
end LeanGen.X64
