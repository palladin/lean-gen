import LeanGen.Kraken.Preservation.Initializer

/-! Installing evaluated operands into consecutive local array cells. -/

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

variable {vs : Array Slot} {ty : NativeType} {p : Slot} {i : Nat}

def writeCell (ty : NativeType) (p v : Slot) (i : Nat) : Build Unit := do
  Build.store ty (← Build.offset ty p (.literal i)) v

def writeCells (ty : NativeType) (p : Slot) (i : Nat) : List Slot → Build Unit
  | [] => pure ()
  | v :: tail => do writeCell ty p v i; writeCells ty p (i+1) tail

theorem cells_list (ty : NativeType) (p : Slot) (vs : Array Slot) :
    AArch64Cde.initializeCells ty p vs = writeCells ty p 0 vs.toList := by
  let step := fun (v : Slot) (s : Std.Legacy.Range) => do
    match Std.Stream.next? s with
    | none => pure (.done s : ForInStep _)
    | some (i,s') => do
      Build.store ty (← Build.offset ty p (.literal i)) v
      pure (.yield s')
  have list (l : List Slot) (i n : Nat) (len : i + l.length = n) :
      (do let _ ← forIn l (Std.toStream [i:n]) step; pure () : Build Unit) = writeCells ty p i l := by
    induction l generalizing i with
    | nil => rfl
    | cons v l ih =>
      rw [List.length_cons] at len
      have h := ih (i+1) (by omega)
      have next : Std.Stream.next? (Std.toStream [i:n]) = some (i, Std.toStream [i+1:n]) := by
        simp [Std.Stream.next?, Std.toStream, show i < n by omega]
      rw [List.forIn_cons, writeCells, ← h]
      simp only [step, next, writeCell, bind_assoc, pure_bind]
  change (do let _ ← forIn vs (Std.toStream [:vs.size]) step; pure () : Build Unit) = _
  rw [← Array.forIn_toList]
  exact list _ 0 _ (by simp)

theorem Forward.cell (ty : NativeType) (p v : Slot) (i : Nat) : Forward (writeCell ty p v i) :=
  (Forward.offset ..).bind fun _ => Forward.store ..

theorem Forward.cells (ty : NativeType) (p : Slot) (i : Nat) (l : List Slot) :
    Forward (writeCells ty p i l) := by
  induction l generalizing i with
  | nil => exact Forward.pure _
  | cons _ _ ih => exact (Forward.cell ..).bind fun _ => ih _

def Filling (g : World) (s : BuildState) (w : Words) (ty : NativeType) (vs : Array Slot)
    (i : Nat) (d : MachineData) : Prop :=
  g.c.inside d ∧ ∃ w', g.c.storage w' d ∧ Kept s w w' ∧
    ∀ j : Fin vs.size, j.val < i → ∃ raw, Holds g.c w vs[j] raw ∧
      Encoded w' (s.size + j.val * ty.bytes) ty.bytes raw

theorem fill_cell {a : BuildState} (ctx : Scope g R s) (flat : Flat env g s w t x vs)
    (width : Width ty.bytes) (e : Extends s a) (space : s.size + vs.size * ty.bytes ≤ a.size)
    (i : Fin vs.size) (run : (writeCell ty (.address s.size) vs[i] i.val).run a = .ok ((),u))
    (pl : Placed g u) :
    Simulates g.image g.origin a u (.ok ()) (Filling g s w ty vs i.val)
      (fun _ => Filling g s w ty vs (i.val+1)) := by
  intro d h
  obtain ⟨ins,w1,mem,keep,done⟩ := h
  unfold writeCell at run
  obtain ⟨v,m,offsetRun,write⟩ := Build.bind_ok run
  have step := Forward.offset _ _ _ offsetRun
  have tail := Forward.store _ _ _ write
  have room := Nat.le_trans space (Nat.le_trans step.size (Nat.le_trans tail.size pl.2))
  have pos := width.pos
  have len := Nat.mul_le_mul_right ty.bytes i.isLt
  rw [Nat.succ_mul] at len
  have bound : i.val < 2 ^ 64 := by
    have := g.c.bound
    have := Nat.le_mul_of_pos_right i.val pos
    omega
  have align : s.size % ty.bytes = 0 := by
    have := ctx.aligned
    rcases width with h|h|h|h <;> rw [h] <;> omega
  let off := s.size + i.val * ty.bytes
  have aligned : off % ty.bytes = 0 := by rw [Nat.add_mul_mod_self_right]; exact align
  have cap : off/8 < g.c.capacity := by have := g.c.space.1; unfold off; omega
  have start := produces_offset (ctx.advance e) (w := w1) .addr (.lit bound) width offsetRun
    (pl.before tail) d ⟨ins,mem⟩
  refine eventually_trans _ _ _ _ start ?_
  intro q hq
  apply At.cases hq
  rintro data ⟨inside,_,_,w2,store,k,ptr⟩
  rw [show i.val.toUInt64.toNat = i.val from UInt64.toNat_ofNat_of_lt' bound,
    UInt64.add_assoc, Nat.toUInt64, ← UInt64.ofNat_add] at ptr
  obtain ⟨early,raw,read⟩ := flat.ready i
  have prior := keep.trans e.size k
  refine eventually_weaken _ _ _ _ ?_ (write_exec (off := off) ptr (read.kept early prior) width
    aligned cap write pl inside store)
  rintro r ⟨pc,inside',memory⟩
  refine ⟨pc,inside',_,memory,?_,?_⟩
  · intro j lt
    have := ctx.aligned
    have := g.c.space
    exact (patch_same (show j ≠ off/8 by unfold off; omega)).trans (prior j lt)
  · intro j lt
    by_cases last : j = i
    · subst j
      exact ⟨raw,read,patch_here _ _ (width.fit aligned)⟩
    · have earlier : j.val < i.val := by have ne := mt Fin.ext last; omega
      obtain ⟨v,hv,enc⟩ := done j earlier
      refine ⟨v,hv,?_⟩
      have before := Nat.mul_le_mul_right ty.bytes earlier
      rw [Nat.succ_mul] at before
      unfold Encoded writeWord
      rw [patch_outside _ _ (width.fit aligned) _ _ (.inl (by unfold off; omega))]
      have hold : (s.size + j.val * ty.bytes)/8 * 8 < a.size := by omega
      unfold localBytes
      rw [k _ (.inl hold)]
      exact enc



theorem fill_remaining {a : BuildState} (ctx : Scope g R s) (flat : Flat env g s w t x vs)
    (width : Width ty.bytes) (e : Extends s a) (space : s.size + vs.size * ty.bytes ≤ a.size)
    (todo : List Slot) (i : Nat) (len : i+todo.length = vs.size)
    (indices : ∀ j (hj : j < todo.length), todo[j] = vs[i+j]'(by omega))
    (run : (writeCells ty (.address s.size) i todo).run a = .ok ((),u)) (pl : Placed g u) :
    Simulates g.image g.origin a u (.ok ()) (Filling g s w ty vs i)
      (fun _ => Filling g s w ty vs vs.size) := by
  induction todo generalizing i a with
  | nil =>
    obtain rfl : a = u := (Prod.mk.inj (Except.ok.inj run)).2
    have eq : i = vs.size := by simpa using len
    subst i
    exact Simulates.pure fun _ h => h
  | cons v tail ih =>
    rw [List.length_cons] at len
    have lt : i < vs.size := by omega
    obtain rfl : v = vs[i] := indices 0 (Nat.zero_lt_succ _)
    rw [writeCells] at run
    obtain ⟨_,m,cell,rest⟩ := Build.bind_ok run
    have step := Forward.cell _ _ _ _ cell
    have before := pl.before (Forward.cells _ _ _ _ rest)
    intro d pre
    refine eventually_trans _ _ _ _ (fill_cell ctx flat width e space ⟨i,lt⟩ cell before d pre) ?_
    have next := ih (e.trans step) (Nat.le_trans space step.size) (i+1) (by omega)
      (fun j hj => by simpa [Nat.add_assoc,Nat.add_comm 1] using! indices (j+1) (by simp [hj])) rest
    exact fun _ h => next.post h

theorem fill_exec {a : BuildState} (ctx : Scope g R s) (flat : Flat env g s w t x vs)
    (base : Cde.IsBase t) (e : Extends s a) (space : s.size + extent env t ≤ a.size)
    (run : (AArch64Cde.initializeCells (leafType t) (.address s.size) vs).run a = .ok ((),u))
    (pl : Placed g u) (pre : State g R s σ st w d) :
    Eventually g.image.step (At g.image g.origin u (fun data =>
      ∃ w', State g R s σ st w' data ∧ Stored env g w' t x s.size))
      (g.image.atPC (pos g.origin a) d) := by
  rw [cells_list] at run
  have room : s.size + vs.size * (leafType t).bytes ≤ a.size := by rw [flat.length]; exact space
  refine eventually_weaken _ _ _ _ ?_ (fill_remaining ctx flat (leaf_width base) e room vs.toList
    0 (by simp) (fun j h => by simp) run pl d ⟨pre.1,w,pre.2.1,.refl _ _,by simp⟩)
  rintro q ⟨pc,inside,w',mem,keep,done⟩
  exact ⟨pc,w',pre.kept ctx keep inside mem,flat.storage _ (fun j => done j j.isLt)⟩

theorem initializer_positive {E : Ty → Type} (a : Cde.Initializer E t) :
    0 < cellCount env t := by
  induction a with
  | @value t v _ => cases v <;> exact Nat.zero_lt_one
  | @array t n _ ih =>
    rw [cellCount]
    exact Nat.mul_pos (Nat.zero_lt_succ n) (ih 0)


theorem Statement.newArray {ret : Ty} [NeZero n] [Cde.IsBase t] [Cde.Live σ t] [Cde.Live σ ret]
    {a : SourceInit env σ (.array (.fixed n) t)} {b : TargetInit σ (.array (.fixed n) t)}
    {f : (Semantics.kernelOperations env).Exp (.local (.array (.fixed n) t) σ)
        (.ptr (.array (.fixed n) t) (.local (.array (.fixed n) t) σ)) →
      (Semantics.kernelOperations env).Stm (.local (.array (.fixed n) t) σ) ret}
    {k : kernelOperations.Exp (.local (.array (.fixed n) t) σ)
        (.ptr (.array (.fixed n) t) (.local (.array (.fixed n) t) σ)) →
      kernelOperations.Stm (.local (.array (.fixed n) t) σ) ret}
    (df : ∀ {i l}, Derives (R.bind i l) (.stm (.local (.array (.fixed n) t) σ) ret) (f i) (k l))
    (initial : Initializer R a b) (body : ∀ {i l}, Statement (R.bind i l) (f i) (k l)) :
    Statement R ((Semantics.kernelOperations env).newArray a f) (kernelOperations.newArray b k) := by
  constructor
  intro g s z out ctx built placed lev st d hd
  let cell := Ty.array (.fixed n) t
  change (do
      let slots ← AArch64Cde.flatten b
      let p ← Build.alloc (leafType cell) slots.size
      AArch64Cde.initializeCells (leafType cell) p slots
      statementAction (k (operand p)) : Build (Option Slot)).run s = _ at built
  obtain ⟨vs,m,run,rest⟩ := Build.bind_ok built
  obtain ⟨p,q,alloc,tail⟩ := Build.bind_ok rest
  obtain ⟨_,u,write,cont⟩ := Build.bind_ok tail
  obtain ⟨rfl,size,code⟩ := allocation alloc
  have e := initial.forward ctx run
  have fwd := Forward.alloc _ _ alloc
  have step := Forward.initializeCells _ _ _ write
  have pl := placed.before (body_forward df ctx _ cont)
  have scope := ctx.advance e
  obtain ⟨w,pre⟩ := hd.state (s := s)
  refine (initial.run ctx run ((pl.before step).before fwd) (Nat.le_of_eq lev) st w d pre).bind ?_
  intro x r hit
  apply At.cases hit
  rintro data ⟨w1,state,_,flat⟩
  have base : Cde.IsBase cell := .array inferInstance
  have positive : 0 < extent env cell := Nat.mul_pos (initializer_positive a) (leaf_width base).pos
  rw [flat.length] at size
  have fill := fill_exec scope flat base fwd size write pl (state.change e.dims)
  rw [show pos g.origin q = pos g.origin m by rw [pos, pos, code]] at fill
  refine Observes.before fill ?_
  intro r hr
  apply At.cases hr
  rintro data' ⟨w',before,installed⟩
  exact Statement.scoped body scope lev e.dims base positive
    (Nat.le_trans size step.size) (fwd.trans step) cont placed pl.2 before installed

end Preservation
end LeanGen.AArch64
