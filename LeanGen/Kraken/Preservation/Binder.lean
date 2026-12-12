import LeanGen.Kraken.Preservation.Lifetime

/-! Entry and exit rules for scoped allocations of a scalar, a pointer or a whole array. -/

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

variable {r : Region} {raw : UInt64} {i : Slot}

theorem Protected.enter (h : Protected g i) (early : Earlier s i) :
    Protected (g.enter s.size n) i := by
  cases i with
  | stack off =>
    change off < s.size at early
    exact fun bad => bad.elim h (fun h => by omega)
  | _ => trivial

theorem Protected.leave (h : Protected (g.enter off n) i) : Protected g i := by
  cases i with
  | stack => exact fun bad => h (.inl bad)
  | _ => trivial

theorem Scope.enter (ctx : Scope g R s) (e : Extends s u) (space : s.size + n ≤ u.size) :
    Scope (g.enter s.size n) R u where
  aligned := (ctx.advance e).aligned
  allocated h := h.elim (fun h => (ctx.advance e).allocated h) (fun h => .inl (Nat.lt_of_lt_of_le h.2 space))
  vars h := (ctx.advance e).vars h
  dims h := (ctx.advance e).dims h
  linked := ctx.linked

theorem Bindings.enter (bs : Bindings g R w) (ctx : Scope g R s) :
    Bindings (g.enter s.size n) R w where
  value h := by
    obtain ⟨x,v,eq,slot,safe,raw,read,rep⟩ := bs.value h
    obtain ⟨i,code,early⟩ := ctx.vars h
    obtain rfl : v = i := congrArg (fun p : Build Slot =>
      ((p.run s).toOption.map Prod.fst).getD default) (slot.symm.trans code)
    exact ⟨x,v,eq,slot,safe.enter early,raw,read,rep.enter⟩
  linked := bs.linked

theorem Bindings.leave (bs : Bindings (g.enter off n) R w') (before : Bindings g R w) :
    Bindings g R w' where
  value h := by
    obtain ⟨x,v,eq,slot,safe,raw,read,rep⟩ := bs.value h
    obtain ⟨_,_,_,_,_,_,_,old⟩ := before.value h
    exact ⟨x,v,eq,slot,safe.leave,raw,read,rep.leave old.scoped⟩
  linked := bs.linked

theorem Dims.enter (ds : Dims env g s.dimensions w) (ctx : Scope g R s) :
    Dims env (g.enter s.size n) s.dimensions w := by
  intro i v h
  obtain ⟨safe,val⟩ := ds i v h
  exact ⟨safe.enter (ctx.dims h),val⟩

theorem Dims.leave (ds : Dims env (g.enter off n) s.dimensions w) :
    Dims env g s.dimensions w := by
  intro i v h
  obtain ⟨safe,val⟩ := ds i v h
  exact ⟨safe.leave,val⟩

def localBinding (R : Relation env) (σ : Region) (t : Ty) (off : Nat) :=
  R.bind (σ := .local t σ) (t := .ptr t (.local t σ)) (fixed .fst) (operand (.address off))

theorem State.local_entry [live : Cde.Live σ t]
    (pre : State g R s σ st w d) (ctx : Scope g R s) (lev : depth σ = g.level)
    (base : Cde.IsBase t) (pos : 0 < extent env t) (room : s.size + extent env t ≤ g.c.capacity * 8)
    (val : Stored env g w t x s.size) :
    Invariant (g.enter s.size (extent env t)) (localBinding R σ t s.size) s.dimensions
      (.local t σ) (x,st) d := by
  have level := Nat.le_of_eq lev
  have small : s.size < bufferStart := by have := g.c.space; unfold bufferStart; omega
  have addr : Raw env (g.enter s.size (extent env t)) (.ptr t (.local t σ))
      .fst (g.c.sp + s.size.toUInt64) := by
    refine ⟨base,by rw [depth,lev]; exact Nat.le_refl _,.here,rfl,?_⟩
    intro slots same
    have eq := same (depth σ) (by rw [lev]; exact Nat.lt_succ_self _)
    rw [lev] at eq
    simp only [LocationPath.address,eq, World.enter,lev, ↓reduceIte,Nat.zero_mul,
      Activation.address,small, show Nat.toUInt64 0 = 0 by rfl, UInt64.add_zero]
  refine ⟨pre.1,w,pre.2.1,(pre.2.2.1.enter ctx).bind (v := .address s.size)
    trivial (.addr) addr,pre.2.2.2.1.enter ctx,?_⟩
  rw [Active]
  have atSlot : (g.enter s.size (extent env t)).slots (depth σ) = s.size := ite_eq_left lev
  simp only [atSlot, highWater_enter level]
  refine ⟨pre.2.2.2.2.enter level,val.enter base,?_,ctx.aligned,.inl room,?_,live,base,.inl pos⟩
  · rw [rank, ite_eq_left small]; exact pre.2.2.2.2.bound ctx
  intro i hi
  exact .inr (by have := ctx.aligned; omega)


variable {ret : Ty}
    {f : (Semantics.kernelOperations env).Exp (.local t σ) (.ptr t (.local t σ)) →
      (Semantics.kernelOperations env).Stm (.local t σ) ret}
    {k : kernelOperations.Exp (.local t σ) (.ptr t (.local t σ)) →
      kernelOperations.Stm (.local t σ) ret}
    {out : Option Slot}

theorem Returned.local_exit [live : Cde.Live σ ret]
    {y : ret.denoteIn env × (Ty.denoteIn env t × σ.denoteIn env)}
    (lev : depth σ = g.level) (space : highWater env g σ ≤ 2^64 + s.size) (limit : s.size + extent env t ≤ 32768) (before : Bindings g R w)
    (res : Returned (g.enter s.size (extent env t)) (localBinding R σ t s.size) s u
      (.local t σ) ret out y d) : Returned g R s u σ ret out (y.1,y.2.2) d := by
  obtain ⟨w', ⟨inside,store,bs,ds,active⟩,result⟩ := res
  have level := Nat.le_of_eq lev
  refine ⟨w', ⟨inside,store,bs.drop.leave before,ds.leave (s := s),active.1.leave level space limit⟩,?_⟩
  cases out with
  | none => exact result
  | some i =>
    obtain ⟨byVal,early,safe,raw,read,val⟩ := result
    exact ⟨byVal,early,safe.leave,raw,read,(val.raw.leave (scoped_live _ live level)).contents⟩


theorem Statement.scoped [Cde.Live σ t] [Cde.Live σ ret] {start : BuildState}
    (body : ∀ {i l}, Statement (R.bind i l) (f i) (k l))
    (ctx : Scope g R s) (lev : depth σ = g.level) (dims : s.dimensions = start.dimensions)
    (base : Cde.IsBase t) (pos : 0 < extent env t) (space : s.size + extent env t ≤ u.size)
    (e : Extends s u) (run : (statementAction (k (operand (.address s.size)))).run u = .ok (out,z))
    (placed : Placed g z) (room : u.size ≤ g.c.final.size)
    (pre : State g R s σ st w d) (val : Stored env g w t x s.size) :
    Observes g.image (do
      let (res, (_, outer)) ← f (fixed .fst) (x,st)
      return (res,outer)) (fun y => At g.image g.origin z (Returned g R start z σ ret out y))
      (g.image.atPC (Preservation.pos g.origin u) d) := by
  have cap : s.size + extent env t ≤ g.c.capacity * 8 :=
    Nat.le_trans space (Nat.le_trans room g.c.space.1)
  have active := pre.local_entry ctx lev base pos cap val
  have sc : Scope (g.enter s.size (extent env t)) (localBinding R σ t s.size) u :=
    (ctx.enter e space).bind (v := .address s.size) (show s.size < u.size by omega)
  rw [← e.dims] at active
  have work := (body (i := fixed .fst) (l := operand (.address s.size))).run sc run placed
    (by rw [depth,lev]; rfl) (x,st) d active
  refine work.bind ?_
  rintro ⟨res,inner,st'⟩ q ⟨pc, w', state, ret⟩
  apply Observes.pure
  have result : Returned (g.enter s.size (extent env t)) (localBinding R σ t s.size) s z
      (.local t σ) _ out (res,inner,st') q.data :=
    ⟨w',state.change e.dims.symm,ret⟩
  obtain ⟨w'',state',returned⟩ := result.local_exit lev (pre.2.2.2.2.bound ctx)
    (by have := g.c.bound; omega) pre.2.2.1
  exact ⟨pc,w'',state'.change dims.symm,returned⟩

theorem allocation {ty : NativeType} {count : Nat}
    (run : (Build.alloc ty count).run s = .ok (i,u)) :
    i = .address s.size ∧ s.size + count * ty.bytes ≤ u.size ∧ u.code = s.code := by
  simp [Build.alloc,Build.reserve] at run
  split at run
  · contradiction
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj run)
    refine ⟨rfl,?_,rfl⟩
    rw [Nat.mul_comm count ty.bytes]
    dsimp
    omega



theorem Statement.body_forward
    (df : ∀ {i l}, Derives (R.bind i l) (.stm (.local t σ) ret) (f i) (k l))
    (ctx : Scope g R s) (p : Slot) : Forward (statementAction (k (operand p))) :=
  (df (i := fixed .fst) (l := operand p)).interpret Forward.laws (ctx.stable.bind (Forward.pure p))

theorem Statement.newRef [Cde.ByValue t] [Cde.Live σ t] [Cde.Live σ ret]
    {a : (Semantics.kernelOperations env).Exp σ t} {b : kernelOperations.Exp σ t}
    (da : Derives R (.exp σ t) a b)
    (df : ∀ {i l}, Derives (R.bind i l) (.stm (.local t σ) ret) (f i) (k l))
    (initial : Expression R a b) (body : ∀ {i l}, Statement (R.bind i l) (f i) (k l)) :
    Statement R ((Semantics.kernelOperations env).newRef a f) (kernelOperations.newRef b k) := by
  constructor
  intro g s z out ctx built placed lev st d hd
  change (do
      let i ← expressionAction b
      let p ← Build.alloc (nativeType t) 1
      Build.store (nativeType t) p i
      statementAction (k (operand p)) : Build (Option Slot)).run s = _ at built
  obtain ⟨i,m,run,rest⟩ := Build.bind_ok built
  obtain ⟨p,n,alloc,tail⟩ := Build.bind_ok rest
  obtain ⟨_,u,write,cont⟩ := Build.bind_ok tail
  obtain ⟨rfl, size, code⟩ := allocation alloc
  rw [Nat.one_mul] at size
  have e := ctx.expr da run
  have fwd := Forward.alloc _ _ alloc
  have step := Forward.store _ _ _ write
  have pl := placed.before (body_forward df ctx _ cont)
  have scope := ctx.advance e
  obtain ⟨w,pre⟩ := hd.state (s := s)
  refine (initial.run ctx run ((pl.before step).before fwd) (Nat.le_of_eq lev) st w d pre).bind ?_
  intro x q hit
  apply At.cases hit
  rintro data ⟨w1,state,_,_,_,raw,read,rep⟩
  have base := rep.raw.base
  obtain ⟨bytes,ty⟩ := byValue_layout (env := env) (t := t)
  have width := leaf_width base
  rw [ty] at width
  have positive := width.pos
  have align : m.size % (nativeType t).bytes = 0 := by
    have := scope.aligned
    rcases width with h|h|h|h <;> rw [h] <;> omega
  have room : m.size/8 < g.c.capacity := by
    have := g.c.space.1
    have := pl.2
    have := step.size
    omega
  have store := write_exec (g := g) .addr read width align room write pl state.1 state.2.1
  rw [show pos g.origin n = pos g.origin m by rw [pos, pos, code]] at store
  refine Observes.before store ?_
  intro r hr
  apply At.cases hr
  rintro data' ⟨inside,mem⟩
  have keep : Kept m w1 (writeWord w1 m.size (nativeType t).bytes raw) := by
    intro j lt
    have := scope.aligned
    have := g.c.space
    exact patch_same (by omega)
  have before := (state.change e.dims).kept scope keep inside mem
  refine Statement.scoped body scope lev e.dims base (by omega)
    (Nat.le_trans (by rwa [bytes]) step.size) (fwd.trans step) cont placed pl.2 before ?_
  exact stored_value.mpr ⟨_,rep.raw,patch_here _ _ (width.fit align)⟩

end Preservation
end LeanGen.AArch64
