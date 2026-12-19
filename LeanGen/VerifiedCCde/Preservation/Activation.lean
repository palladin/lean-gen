import LeanGen.VerifiedCCde.Preservation.Placement
import LeanGen.VerifiedCCde.Preservation.Supply

/-! Physical invariants of an activation. The binding map is injective
and refers only to earlier blocks. Dead locals can remain in the map,
since a new lifetime always binds a fresh identifier. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Proof.CStep
open VerifiedCC.Spike (AByte)

structure Activation (base : Nat) (f : Store) : Prop where
  memory : ReadyMemory f.mem
  below : base ≤ f.mem.next
  bound : ∀ {id b}, f.act.locals id = some b → b < f.mem.next
  unique : ∀ {id id' b}, f.act.locals id = some b → f.act.locals id' = some b → id = id'

variable {w : World} {f g : Store} {n i base b d off al : Nat} {xs : List AByte} {ids : List Nat}
    {v : LocalVar} {c : Chunk}

theorem prior_disjoint {id : String} (old : PriorName n id) (le : n ≤ i) :
    id ≠ s!"v{i}" := by
  rcases old with ⟨j,rfl⟩ | ⟨j,lt,rfl⟩
  · exact param_ne
  · exact fun eq => (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le)) (name_eq.mp eq)

theorem Activation.fresh (h : Activation base f) (next : base ≤ b) (le : n ≤ i)
    (bound : f.act.locals s!"v{i}" = some b) : ¬Protected base n f b := by
  rintro (lt | ⟨id,old,eq⟩)
  · exact Nat.not_lt_of_le next lt
  · exact prior_disjoint old le (h.unique eq bound)

theorem Activation.change (h : Activation base f) (b off : Nat) (xs : List AByte) :
    Activation base { f with mem := writeBytes f.mem b off xs } := by
  exact ⟨h.memory.change _ _ _,by simpa using h.below,fun eq => by
    simpa using h.bound eq,h.unique⟩

theorem Activation.replace (h : Activation base f) (b : Nat) (xs : List AByte) :
    Activation base (f.replace b xs) := h.change b 0 xs

theorem Activation.respond (h : Activation base f) {name : String} {home : Nat} {args : List UInt64}
    {r : UInt64} : Activation base (f.responded w name home args r) := by
  refine ⟨⟨⟨h.memory.bounded,h.memory.died,?_⟩,h.memory.prior⟩,h.below,h.bound,h.unique⟩
  obtain ⟨pl,ok⟩ := h.memory.consistent
  exact ⟨pl,ok⟩

theorem freeAll_constraints {m : Mem} : (m.freeAll ids).constraints = m.constraints := by
  induction ids generalizing m with
  | nil => rfl
  | cons _ ids ih =>
    rw [Mem.freeAll]
    split <;> exact ih

theorem Activation.release (h : Activation base f) (live : LiveDistinct f.mem ids) :
    Activation base (f.release ids) := by
  refine ⟨⟨(freeAll_pres ids h.memory.toMInv live).1,?_⟩,by simpa using h.below,
    fun eq => by simpa using h.bound eq,h.unique⟩
  intro c mem p q same
  apply h.memory.prior c _ p q
  · simpa only [Store.release_next] using same
  · exact (freeAll_constraints (ids := ids) (m := f.mem)) ▸ mem

def Store.allocate (f : Store) (v : LocalVar) (size align : Nat) : Store :=
  { f with act := f.act.bind v.name f.mem.next
           mem := (f.mem.alloc size align [] (.object true)
             (regLike := regLikeIn f.act.body v)).1 }

theorem Activation.alloc (h : Activation base f) (v : LocalVar)
    (pos : 0 < al) (fit : al + n ≤ Mem.addrBound) :
    Activation base (f.allocate v n al) := by
  refine ⟨h.memory.alloc pos fit,Nat.le_succ_of_le h.below,?_,?_⟩
  · intro id b eq
    change b < f.mem.next + 1
    simp only [Store.allocate,Act.bind] at eq
    split at eq
    · cases eq; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.bound eq)
  · intro x y b left right
    simp only [Store.allocate,Act.bind] at left right
    split at left <;> split at right
    · subst_vars; rfl
    · cases left; exact (Nat.lt_irrefl _ (h.bound right)).elim
    · cases right; exact (Nat.lt_irrefl _ (h.bound left)).elim
    · exact h.unique left right

theorem Activation.keeps (h : Activation base f) (name : v.name = s!"v{i}") (le : n ≤ i)
    (size align : Nat) : Keeps base n f (f.allocate v size align) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro id old
    simp only [Store.allocate,Act.bind,name,prior_disjoint old le,↓reduceIte]
  · intro b early
    apply alloc_blocks_ne
    rcases early with lt | ⟨_,_,eq⟩
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le lt h.below)
    · exact Nat.ne_of_lt (h.bound eq)

def Store.reserveValue (f : Store) (v : LocalVar) := f.allocate v v.align v.align

theorem ptr_access {elem : QualType}
    (h : accessOf .x86_64_linux (ptr elem) = some (c,al)) : c.size = 8 ∧ al = 8 := by
  obtain ⟨t,_,_⟩ := elem
  cases t <;> cases h <;> exact ⟨rfl,rfl⟩

theorem PlainLocal.layout (h : PlainLocal v) (lp : LP64 w) (cs : Array Composite) :
    0 < v.align ∧ v.align + v.align ≤ Mem.addrBound ∧
    objSize w.program.target cs v.type.ty = some v.align ∧
    localAlign w.program.target cs v = v.align ∧
    volRanges w.program.target cs v.align v.type = [] ∧ localKind v.type = .object true ∧
    holdsComp v.type.ty = false ∧
    ∀ c al, accessOf w.program.target v.type = some (c,al) → c.size = v.align ∧ al = v.align := by
  rw [show w.program.target = .x86_64_linux from lp]
  have eq := h.align {}
  unfold localAlign
  rcases valueType_cases h.data with ty | ty | ty | ty | ty | ⟨_,ty⟩ <;> rw [ty] at eq ⊢
  all_goals
    generalize v.align = n at eq ⊢
    cases eq
    refine ⟨by decide,by decide,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro c al get
    first | exact ptr_access get | cases get; exact ⟨rfl,rfl⟩

theorem Activation.reserveValue (h : Activation base f) (lp : LP64 w) (var : PlainLocal v) :
    Activation base (f.reserveValue v) := by
  obtain ⟨pos,fit,_⟩ := var.layout lp #[]
  exact h.alloc v pos fit

theorem PlainLocal.allocate (h : PlainLocal v) (lp : LP64 w) (mem : Activation base f)
    (decl : f.act.localVar v.name = some v)
    {names : List String} {a : Act} {m : Mem} {ids : List Nat}
    (tail : AllocLocals w.program (f.reserveValue v).act (f.reserveValue v).mem names a m ids) :
    AllocLocals w.program f.act f.mem (v.name :: names) a m (f.mem.next :: ids) := by
  obtain ⟨_,_,sz,align,vol,kind,_⟩ := h.layout lp (w.program.comps f.act.unit)
  refine .cons decl sz ?_ ?_ <;> rw [align,vol,kind]
  · exact (mem.reserveValue lp h).memory.consistent
  · exact tail

theorem PlainLocal.reserve (h : PlainLocal v) (lp : LP64 w) (decl : f.act.localVar v.name = some v) :
    Automatic w (f.reserveValue v) v f.mem.next := by
  obtain ⟨pos,_,sz,_,_,_,basic,access⟩ := h.layout lp (w.program.comps f.act.unit)
  refine ⟨by simp [Store.reserveValue, Store.allocate, Act.bind],decl,basic,⟨_,sz⟩,?_⟩
  intro c al ty
  obtain ⟨width,rfl⟩ := access c al ty.access
  obtain ⟨blk,hb,ok⟩ : CellAt (f.reserveValue v).mem f.mem.next v.align v.align :=
    cellAt_alloc pos (Nat.le_refl _) (Nat.dvd_refl _) pos
  exact ⟨blk,hb,by simpa [width] using ok,Nat.dvd_zero _,trivial⟩

end LeanGen.VerifiedCCde.Preservation
