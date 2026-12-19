import LeanGen.VerifiedCCde.Preservation.Borrowed

/-! A counted in-place traversal. The body snapshots the old element in
a block-local temporary and writes the result back through the input pointer. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

namespace InPlace

def cursor : LocalVar := { name := "v0", type := word, align := 8, loc }
def stop : LocalVar := { name := "v1", type := word, align := 8, loc }
def tmp (k : Cde.Scalar) : LocalVar := { name := "v2", type := scalar k, align := bytes k, loc }
def bound := read (varExpr (scalarAt 0 .u64))
def item (k : Cde.Scalar) := elementLval (read (varExpr (arrayVar 1 k))) (read (varExpr cursor)) k
def body (k : Cde.Scalar) (op : Expr → Expr) : Block where
  names := #[(tmp k).name]
  statements := #[initSlot (tmp k) (read (item k)), assign (item k) (op (read (varExpr (tmp k))))]

abbrev State (k : Cde.Scalar) (n : Nat) := Vector k.denote n × Unit

def step {k : Cde.Scalar} {n : Nat} (fn : k.denote → k.denote) (i : Fin n) : Action (State k n) :=
  fun st => .ok ((), st.1.set i.val (fn st.1[i]), ())

def Unary (w : World) (k : Cde.Scalar) (fn : k.denote → k.denote) (op : Expr → Expr) :=
  ∀ f e x, ScalarValue w f e k x → ScalarValue w f (op e) k (fn x)

structure Loop (w : World) {k : Cde.Scalar} {n : Nat} (data base : Nat) (st : State k n)
    (f : Store) : Prop where
  memory : ReadyMemory f.mem
  buffer : Borrowed f k st.1.toArray data base
  cursorSlot : Slot w f cursor base 8 8
  stopSlot : Slot w f stop (base+1) 8 8
  declared : ScalarLocal f (tmp k) k

variable {w : World} {f : Store} {n base data b d : Nat} {k : Cde.Scalar} {st : State k n}
    {fn : k.denote → k.denote} {op : Expr → Expr} {i : Fin n} {bs : List Nat}

theorem Loop.write (h : Loop w data base st f) (le : base ≤ b) (len : Nat) (x : Int) :
    Loop w data base st (f.write b len x) :=
  ⟨h.memory.write _ _ _, h.buffer.write le _ _, h.cursorSlot.writeAny, h.stopSlot.writeAny,
    ⟨h.declared.declared,rfl,rfl⟩⟩

theorem privateSlots :
    PrivateCounters w (Loop (k := k) (n := n) w data base) cursor stop base (base+1) :=
  ⟨by omega, rfl, rfl, fun _ _ h => h.cursorSlot, fun _ _ h => h.stopSlot,
    fun _ _ h x _ => h.write (Nat.le_refl _) 8 x, fun _ _ h x _ => h.write (by omega) 8 x⟩

structure Visit (w : World) (data base : Nat) (i : Fin n) (bs : List Nat)
    (st : State k n) (f : Store) : Prop where
  loop : Loop w data base st f
  counters : Counters w f cursor stop base (base+1) i.val n
  temp : ∃ t, bs = [t] ∧ base+1 < t ∧ Slot w f (tmp k) t (bytes k) (bytes k)

theorem Loop.enter (lp : LP64 w) (h : Loop w data base st f)
    (cs : Counters w f cursor stop base (base+1) i.val n) :
    Visit w data base i [f.mem.next] st (reserve f (tmp k) k) := by
  obtain ⟨_,block,_⟩ := h.stopSlot.live
  have lt : base+1 < f.mem.next := h.memory.lt_next block
  have left := cs.cursor.reserveOther (k := k) (v := tmp k) (by simp [tmp,cursor]) (by omega)
  have right := cs.limit.reserveOther (k := k) (v := tmp k) (by simp [tmp,stop]) lt
  exact ⟨⟨h.memory.reserve _ _,h.buffer.reserve (by omega) _ _ (by simp [tmp])
      (by simp [tmp]),left.toSlot,right.toSlot,⟨h.declared.declared,rfl,rfl⟩⟩,
    ⟨cs.separate,left,right,rfl,rfl,cs.fits,cs.bounded⟩,
    f.mem.next,rfl,lt,h.declared.slot lp⟩

theorem Visit.write (h : Visit w data base i [b] st f) (lt : base+1 < b) (len : Nat) (x : Int) :
    Visit w data base i [b] st (f.write b len x) := by
  obtain ⟨t, eq, _, slot⟩ := h.temp
  cases eq
  have cs := h.counters
  exact ⟨h.loop.write (by omega) len x,
    ⟨cs.separate,cs.cursor.frame (by omega),cs.limit.frame (by omega),rfl,rfl,cs.fits,cs.bounded⟩,
    b,rfl,lt,slot.writeAny⟩

theorem Visit.update (h : Visit w data base i bs st f) {x : k.denote} {z : Nat}
    (rep : Represents k x z) :
    Visit w data base i bs (st.1.set i.val x, ()) (f.setElement data k i.val z) := by
  obtain ⟨b,eq,lt,slot⟩ := h.temp
  have low := h.loop.buffer.below
  have cs := h.counters
  have left := cs.cursor.afterSet (k := k) (j := i.val) (z := z) (data := data) (by omega)
  have right := cs.limit.afterSet (k := k) (j := i.val) (z := z) (data := data) (by omega)
  have idx : i.val < st.1.toArray.size := by simp
  exact ⟨⟨h.loop.memory.change _ _ _, h.loop.buffer.update idx rep,
       left.toSlot,right.toSlot,⟨h.loop.declared.declared,rfl,rfl⟩⟩,
    ⟨cs.separate,left,right,rfl,rfl,cs.fits,cs.bounded⟩,b,eq,lt,slot.afterSet (by omega)⟩

theorem Visit.leave (h : Visit w data base i bs st f) :
    base ∉ bs ∧ base+1 ∉ bs ∧
      Loop w data base st ((f.write base 8 (i.val+1 : Nat)).release bs) := by
  obtain ⟨b,rfl,lt,slot⟩ := h.temp
  have left : base ∉ [b] := by simp; omega
  have right : base+1 ∉ [b] := by simp; omega
  have next := h.loop.write (Nat.le_refl _) 8 (i.val+1 : Nat)
  exact ⟨left,right,next.memory.free (slot.writeAny.live), next.buffer.release (by omega),
    next.cursorSlot.releaseOther left,next.stopSlot.releaseOther right,
    ⟨next.declared.declared,rfl,rfl⟩⟩

theorem visit (lp : LP64 w) (value : Unary w k fn op) :
    Segment w (Visit w data base i bs) (body k op).statements.toList (step (k := k) fn i)
      (resume (updated (Visit w data base i bs))) := by
  intro st f h tail cont stk
  obtain ⟨b,rfl,lt,slot⟩ := h.temp
  have idx : i.val < st.1.toArray.size := by simp
  have load : ScalarValue w f (read (item k)) k st.1[i] :=
    h.loop.buffer.input.2.2.2.readAt lp (h.loop.buffer.input.2.2.1.value lp) h.counters.index idx
  obtain ⟨z,rep,ev⟩ := load.raw
  apply Runs.of_exec
  refine exec_nullSeq (.done (slot.initComputed ev ?_))
  have written := h.write lt (bytes k) z
  have cell : Contains w (f.write b (bytes k) z) (tmp k) b k st.1[i] := slot.writeScalar rfl rep
  obtain ⟨y,enc,res⟩ := (value _ _ _ cell.value).raw
  apply Runs.of_exec
  refine exec_nullSeq (.done ?_)
  exact written.loop.buffer.input.2.2.2.assign lp (written.loop.buffer.input.2.2.1.value lp)
    written.counters.index idx enc res (Runs.ok ⟨_,rfl,written.update enc⟩)

theorem traversal (lp : LP64 w) (value : Unary w k fn op) :
    Segment w (Loop (k := k) (n := n) w data base)
      (finiteCode cursor stop bound (body k op))
      (Semantics.loop (finiteStep n (step (k := k) fn)) 0 n)
      (resume (updated (Loop w data base))) := by
  refine Segment.forFin privateSlots ?_ ?_
  · intro st f h
    simpa [bound] using h.buffer.input.length lp
  · intro j
    refine Command.iteration j.isLt (Visit w data base j) (Visit w data base j) ?_
      (fun _ => visit lp value) (fun _ _ _ h => h.counters) (fun _ _ _ h => h.leave)
    intro st f h cs
    exact ⟨_,_,_,h.declared.allocate lp (h.memory.room _ _) .nil,h.enter lp cs⟩

def run {k : Cde.Scalar} {n : Nat} (fn : k.denote → k.denote) (st : State k n) :
    Except Semantics.Fault (UInt64 × State k n) := do
  let (_, next) ← Semantics.loop (finiteStep n (step (k := k) fn)) 0 n st
  return (n.toUInt64, next)

def code (k : Cde.Scalar) (op : Expr → Expr) : List Stmt :=
  finiteCode cursor stop bound (body k op) ++ [.ret (some bound)]

theorem segment (lp : LP64 w) (value : Unary w k fn op) :
    Segment w (Loop (k := k) (n := n) w data base) (code k op)
      (run (k := k) fn) (returned .u64 (Loop w data base)) := by
  refine Segment.seq (traversal (n := n) (base := base) (data := data) lp value)
    (Segment.ret (r := .u64) (v := fun _ => n.toUInt64) (e := bound) ?_)
  intro st f h
  have v : Input f 0 .u64 n.toUInt64 := by simpa using h.buffer.input.2.1
  exact (v.value lp).evaluates

theorem entry (lp : LP64 w) (value : Unary w k fn op) {xs : Array k.denote} {c : Context}
    (names : c.block.names.toList = ["v0","v1"])
    (body : c.block.statements.toList = code k op)
    (a : ScalarLocal f cursor .u64) (b : ScalarLocal f stop .u64) (t : ScalarLocal f (tmp k) k)
    (mem : ReadyMemory f.mem) (input : Mutable f 0 k xs data) :
    BodyRuns w (functionBody c) f
      ((run (k := k) fn (xs.toVector, ())).map (fun (v, ys, _) => (v, ys.toArray)))
      .u64 Prod.fst (fun x g => Mutable g 0 k x.2 data) := by
  let first := reserve f cursor .u64
  let inner := reserve first stop .u64
  have ready := mem.reserve cursor .u64
  have second : ScalarLocal first stop .u64 := ⟨b.declared,rfl,rfl⟩
  have alloc : AllocLocals w.program f.act f.mem c.block.names.toList inner.act inner.mem
      [f.mem.next,f.mem.next+1] := by
    rw [names]
    exact a.allocate lp (mem.room _ _) (second.allocate lp (ready.room _ _) .nil)
  have initial : Loop (k := k) (n := xs.size) w data f.mem.next (xs.toVector,()) inner := by
    refine ⟨ready.reserve stop .u64, ?_, ?_, second.slot lp, ⟨t.declared,rfl,rfl⟩⟩
    · have h := (input.borrow mem.toMInv).reserve (Nat.le_refl _) cursor .u64 (by decide) (by decide)
      exact h.reserve (Nat.le_succ f.mem.next) stop .u64 (by decide) (by decide)
    · exact (a.slot lp).reserveOther (by decide) (Nat.lt_succ_self _)
  refine Segment.function (r := .u64) (run := run (k := k) fn)
    (R := Loop (k := k) (n := xs.size) w data f.mem.next)
    alloc initial ?_ _ _ _ (fun _ _ h => ⟨rfl,h.buffer.toMutable⟩)
  rw [body]
  exact segment lp value

end InPlace

end LeanGen.VerifiedCCde.Preservation
