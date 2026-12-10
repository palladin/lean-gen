import LeanGen.LLVM.BodyPreservation

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Cde (Dim Region Ty Scalar)
open Lean.IR (VarId Arg)
variable {env : Dim.Env} {R : BodyRelation env} {σ : Region} {t u z : Ty}

theorem lookup_one {regs : Eval.Registers} {v : VarId} {raw : Eval.Value} (h : Eval.lookup regs (.var v) = .ok raw) :
    (#[v].map Arg.var).mapM (Eval.lookup regs) = .ok #[raw] := by
  rw [show #[v].map Arg.var = #[.var v] by rfl']
  change [Arg.var v].toArray.mapM (Eval.lookup regs) = _
  simp [h,bind,Except.bind,pure,Except.pure]
  rfl

theorem lookup_two {regs : Eval.Registers} {v u : VarId} {a b : Eval.Value}
    (l : Eval.lookup regs (.var v) = .ok a) (r : Eval.lookup regs (.var u) = .ok b) :
    (#[v,u].map Arg.var).mapM (Eval.lookup regs) = .ok #[a,b] := by
  rw [show #[v,u].map Arg.var = #[.var v,.var u] by rfl']
  change [Arg.var v, .var u].toArray.mapM (Eval.lookup regs) = _
  simp [l,r,bind,Except.bind,pure,Except.pure]
  rfl

theorem ValueRep.scalar {k : Scalar} {x : k.denote} {n : Nat} {slots : Nat → Nat} {M : Machine}
    {m : Eval.Memory} {raw : Eval.Value} :
    ValueRep env n slots (.scalar k) x M m raw ↔ raw.decodeScalar k = some x :=
  ⟨fun h => h slots (fun _ _ => rfl), fun h _ _ => h⟩

theorem ValueRep.word {k : Scalar} {x : k.denote} {n : Nat} {slots : Nat → Nat} {M : Machine}
    {m : Eval.Memory} {raw : Eval.Value} (rep : ValueRep env n slots (.scalar k) x M m raw) :
    ∃ bits, raw = .word bits ∧ (Eval.Value.word bits).decodeScalar k = some x := by
  have h := ValueRep.scalar.mp rep
  cases raw with
  | word bits => exact ⟨bits,rfl,h⟩
  | ptr | unit => cases h

theorem ValueRep.index {x : Nat} {n : Nat} {slots : Nat → Nat} {M : Machine} {m : Eval.Memory} {raw : Eval.Value} :
    ValueRep env n slots .index x M m raw ↔ raw = .word x ∧ x < 2 ^ M.width.bits :=
  ⟨fun h => h slots (fun _ _ => rfl), fun h _ _ => h⟩

theorem ValueRep.flag {b : Bool} {n : Nat} {slots : Nat → Nat} {M : Machine} {m : Eval.Memory} {raw : Eval.Value} :
    ValueRep env n slots .bool b M m raw ↔ raw = .word (if b then 1 else 0) :=
  ⟨fun h => h slots (fun _ _ => rfl), fun h _ _ => h⟩

theorem ValueRep.fin {d : Dim} {x : Fin (d.eval env)} {n : Nat} {slots : Nat → Nat} {M : Machine} {m : Eval.Memory} {raw : Eval.Value} :
    ValueRep env n slots (.fin d) x M m raw ↔ raw = .word x.val ∧ x.val < 2 ^ M.width.bits :=
  ⟨fun h => h slots (fun _ _ => rfl), fun h _ _ => h⟩

private abbrev Src := Semantics.kernelOperations
private abbrev Dst := LLVMCde.kernelOperations

/-- Apply a primitive to two arbitrary compiled operands. Their expressions can themselves
contain memory reads, short-circuiting, or bounds checks. -/
theorem Expression.binary {a : (Src env).Exp σ t} {b : Dst.Exp σ t} {x : (Src env).Exp σ u} {y : Dst.Exp σ u}
    {sa : (Src env).Exp σ z} {tb : Dst.Exp σ z}
    (left : Expression R a b) (right : Expression R x y) (op : Prim) (reg : ∀ ty n, op ≠ .alloc ty n)
    (result : t.denoteIn env → u.denoteIn env → z.denoteIn env)
    (src : ∀ st, sa st = (do return result (← a st) (← x st)))
    (target : LLVMCde.expressionAction tb = (do
      let v ← LLVMCde.expressionAction b
      let w ← LLVMCde.expressionAction y
      Build.primitive op #[v,w]))
    (effect : ∀ n slots (v : t.denoteIn env) (w : u.denoteIn env) M m av aw,
      ValueRep env n slots t v M m av → ValueRep env n slots u w M m aw →
      ∃ raw, (Eval.primitive M.width op [av,aw]).run m = .ok (raw,m) ∧ ValueRep env n slots z (result v w) M m raw) :
    Expression R sa tb := by
  constructor
  · rw [target]
    exact .bind left.state fun _ => .bind right.state fun _ => .primitive op _ (fun t n h => (reg t n h).elim)
  · intro n slots st
    rw [target, src]
    apply Reads.binary (Environment.stable R n slots st) (fun _ id => Operand.stable id _)
      (left.reads n slots st) (right.reads n slots st) (fun _ _ => .primitive op _ (fun t n h => (reg t n h).elim))
    intro l v r w
    apply Reads.post_ok (Q := fun _ id => Operand id (ValueRep env n slots z (result l r))) _ (fun _ _ _ _ _ h => h)
    apply Reads.primitive _ op #[v,w] _ _ reg
    intro M s regs m _ h
    obtain ⟨⟨_,_,av,readA,valA⟩,_,aw,readB,valB⟩ := h
    obtain ⟨raw,action,ok⟩ := effect n slots l r M m av aw valA valB
    exact ⟨#[av,aw],raw,lookup_two readA readB,action,ok⟩

/-- Apply a unary primitive at the width and calling convention of the actual function. -/
theorem Expression.unary {a : (Src env).Exp σ t} {b : Dst.Exp σ t} {sa : (Src env).Exp σ z} {tb : Dst.Exp σ z}
    (operand : Expression R a b) (op : Prim) (reg : ∀ ty n, op ≠ .alloc ty n)
    (result : t.denoteIn env → z.denoteIn env)
    (src : ∀ st, sa st = (do return result (← a st)))
    (target : LLVMCde.expressionAction tb = (do Build.primitive op #[← LLVMCde.expressionAction b]))
    (effect : ∀ n slots (v : t.denoteIn env) M m av, ValueRep env n slots t v M m av →
      ∃ raw, (Eval.primitive M.width op [av]).run m = .ok (raw,m) ∧ ValueRep env n slots z (result v) M m raw) :
    Expression R sa tb := by
  constructor
  · rw [target]
    exact .bind operand.state fun _ => .primitive op _ (fun t n h => (reg t n h).elim)
  · intro n slots st
    rw [target,src]
    apply Reads.bind (Environment.stable R n slots st) (operand.reads n slots st)
      (fun _ => .primitive op _ (fun t n h => (reg t n h).elim))
    intro x v
    apply Reads.post_ok (Q := fun _ id => Operand id (ValueRep env n slots z (result x))) _ (fun _ _ _ _ _ h => h)
    apply Reads.primitive _ op #[v] _ _ reg
    intro M s regs m _ h
    obtain ⟨_,_,av,readA,valA⟩ := h
    obtain ⟨raw,action,ok⟩ := effect n slots x M m av valA
    exact ⟨#[av],raw,lookup_one readA,action,ok⟩

theorem scalar_operation {k : Scalar} {op : Binary} {source : k.denote → k.denote → k.denote}
    (correct : BinaryCorrect k op source) (n : Nat) (slots : Nat → Nat) (a b : k.denote)
    (M : Machine) (m : Eval.Memory) (av bv : Eval.Value)
    (l : ValueRep env n slots (.scalar k) a M m av) (r : ValueRep env n slots (.scalar k) b M m bv) :
    ∃ raw, (Eval.primitive M.width (.binary op (.scalar k)) [av,bv]).run m = .ok (raw,m) ∧
      ValueRep env n slots (.scalar k) (source a b) M m raw := by
  obtain ⟨aa,rfl,ha⟩ := l.word
  obtain ⟨bb,rfl,hb⟩ := r.word
  obtain ⟨bits,run,ok⟩ := correct M.width m aa bb a b ha hb
  exact ⟨_,run,ValueRep.scalar.mpr ok⟩

section
variable {k : Scalar} {a x : (Src env).Exp σ (.scalar k)} {b y : Dst.Exp σ (.scalar k)}

theorem Expression.add (l : Expression R a b) (r : Expression R x y) :
    Expression R ((Src env).add a x) (Dst.add b y) :=
  l.binary r _ (by intros _ _ h; cases h) _ (fun _ => rfl) rfl (scalar_operation (scalar_add k))

theorem Expression.sub (l : Expression R a b) (r : Expression R x y) :
    Expression R ((Src env).sub a x) (Dst.sub b y) :=
  l.binary r _ (by intros _ _ h; cases h) _ (fun _ => rfl) rfl (scalar_operation (scalar_sub k))

theorem Expression.mul (l : Expression R a b) (r : Expression R x y) :
    Expression R ((Src env).mul a x) (Dst.mul b y) :=
  l.binary r _ (by intros _ _ h; cases h) _ (fun _ => rfl) rfl (scalar_operation (scalar_mul k))

theorem Expression.convert (dst : Scalar) (h : Expression R a b) :
    Expression R ((Src env).convert k dst a) (Dst.convert k dst b) := by
  refine h.unary (z := .scalar dst) (.convert (.scalar k) (.scalar dst)) (by intros _ _ eq; cases eq)
    (k.convert dst) ?_ rfl ?_
  · intro st
    change (k.convert dst <$> a st) = (a st >>= fun x => pure (k.convert dst x))
    cases a st <;> rfl
  · intro n slots x M m raw val
    obtain ⟨bits,rfl,decoded⟩ := val.word
    have same := ((Eval.Value.decode_word_iff ..).mp decoded).2
    exact ⟨_,rfl,ValueRep.scalar.mpr (same ▸ Eval.Value.decodeScalar_toBits dst (k.convert dst (k.ofBits bits)))⟩

end

private theorem typedLiteral {ty : NativeType} (bits : Nat) (x : t.denoteIn env) (n : Nat) (slots : Nat → Nat)
    (P : Assertion) (value : ∀ M m, literalFits M.width ty.ir bits = true → ValueRep env n slots t x M m (.word bits)) :
    Reads (.ok x) (Build.literal ty bits) P (Holds n slots t) := by
  apply (Reads.literal x ty bits P).post_ok
  intro M s regs m v h
  obtain ⟨lo,raw,read,rfl,good⟩ := h
  exact ⟨lo,_,read,value M m good⟩

private theorem bitsLiteral {k : Scalar} (x : k.denote) (ty : NativeType) (n : Nat) (slots : Nat → Nat)
    (P : Assertion) (stable : Stable P) :
    Reads (.ok x) (do Build.primitive (.bitsToFloat k) #[← Build.literal ty (k.toBits x)]) P (Holds (env := env) n slots (.scalar k)) := by
  let bits := k.toBits x
  let emit (v : VarId) := Build.primitive (.bitsToFloat k) #[v]
  change Reads ((.ok () : Except Semantics.Fault Unit) >>= fun _ => .ok x) (Build.literal ty bits >>= emit) P _
  apply Reads.bind stable (Reads.literal () ty bits P) (fun _ => .primitive _ _)
  intro _ v
  apply Reads.post_ok (Q := fun _ id => Operand id (ValueRep env n slots (.scalar k) x)) _ (fun _ _ _ _ _ h => h)
  apply Reads.primitive _ (.bitsToFloat k) #[v] _ _ (by intros _ _ h; cases h)
  intro M s regs m _ h
  obtain ⟨_,_,raw,read,eq,_⟩ := h
  subst raw
  exact ⟨#[.word bits], .word bits, lookup_one read, rfl, ValueRep.scalar.mpr (Eval.Value.decodeScalar_toBits ..)⟩

theorem Expression.lit {k : Scalar} (x : k.denote) :
    Expression R ((Src env).lit (σ := σ) x) (Dst.lit x) := by
  cases k with
  | int i =>
    refine ⟨.literal _ _, fun n slots st => ?_⟩
    exact typedLiteral (env := env) (t := .scalar (.int i)) (Scalar.toBits (.int i) x) x n slots _ (fun _ _ _ => ValueRep.scalar.mpr (Eval.Value.decodeScalar_toBits ..))
  | f32 | f64 =>
    refine ⟨.bind (.literal _ _) (fun _ => .primitive _ _), fun n slots st => ?_⟩
    exact bitsLiteral x _ n slots _ (Environment.stable R n slots st)

theorem Expression.dim (d : Dim) : Expression R ((Src env).dim (σ := σ) d) (Dst.dim d) := by
  cases d with
  | fixed k =>
    refine ⟨.literal _ _, fun n slots st => ?_⟩
    exact typedLiteral (ty := .size) k k n slots _ (fun _ _ fit => ValueRep.index.mpr ⟨rfl,decide_eq_true_iff.mp fit⟩)
  | param slot =>
    have same {s t : BuildState} {v : VarId} (h : (LLVMCde.expressionAction (Dst.dim (σ := σ) (.param slot))).run s = .ok (v,t)) :
        s.dimensions[slot]? = some v ∧ t = s := by
      rw [LLVMCde.dim_param_run] at h
      cases got : s.dimensions[slot]? <;> rw [got] at h <;> cases h
      exact ⟨rfl,rfl⟩
    refine ⟨fun _ _ _ h => (same h).2 ▸ BodyState.refl _, fun n slots st => ?_⟩
    apply Reads.existing (env slot) _ (fun _ _ _ h => (same h).2)
    intro M s v regs m built input
    obtain ⟨bound,read,width⟩ := input.dims slot v (same built).1
    exact ⟨bound,_,read,ValueRep.index.mpr ⟨rfl,width⟩⟩

theorem Expression.fin {d : Nat} (i : Fin d) : Expression R ((Src env).fin (σ := σ) i) (Dst.fin i) := by
  refine ⟨.literal _ _, fun n slots st => ?_⟩
  exact typedLiteral (env := env) (t := .fin (.fixed d)) (ty := .size) i.val i n slots _ (fun _ _ fit => ValueRep.fin.mpr ⟨rfl,decide_eq_true_iff.mp fit⟩)

theorem Expression.weaken {a : (Src env).Exp σ t} {b : Dst.Exp σ t} (ok : Expression R a b) (cell : Ty) :
    Expression R ((Src env).weaken (τ := cell) a) (Dst.weaken b) := by
  refine ⟨ok.state, fun n slots st => ?_⟩
  apply (ok.reads n slots st.2).consequence _ (fun _ _ _ _ _ _ h => h)
  intro M s regs m input
  exact ⟨input.bindings,input.symbols,input.dims,input.represented.1,input.live.1,
    fun i j lo hi => input.distinct i j (Nat.lt_succ_of_lt lo) (Nat.lt_succ_of_lt hi),
    Nat.le_trans (Nat.le_succ _) input.depth_le, fun i hi => input.active i (Nat.lt_succ_of_lt hi)⟩

section
variable {a x : (Src env).Exp σ .index} {b y : Dst.Exp σ .index}

theorem Expression.indexLt (l : Expression R a b) (r : Expression R x y) :
    Expression R ((Src env).sizeOps.lt a x) (Dst.sizeOps.lt b y) := by
  refine l.binary r (.cmp .ult .size) (by intros _ _ h; cases h) (fun p q => decide (p < q)) (fun _ => rfl) rfl ?_
  intro n slots p q M m av bv ha hb
  obtain ⟨rfl,_⟩ := ValueRep.index.mp ha
  obtain ⟨rfl,_⟩ := ValueRep.index.mp hb
  exact ⟨_,rfl,ValueRep.flag.mpr rfl⟩

theorem Expression.indexEq (l : Expression R a b) (r : Expression R x y) :
    Expression R ((Src env).sizeOps.equal a x) (Dst.sizeOps.equal b y) := by
  refine l.binary r (.cmp .eq .size) (by intros _ _ h; cases h) (fun p q => p == q) (fun _ => rfl) rfl ?_
  intro n slots p q M m av bv ha hb
  obtain ⟨rfl,_⟩ := ValueRep.index.mp ha
  obtain ⟨rfl,_⟩ := ValueRep.index.mp hb
  exact ⟨_,rfl,ValueRep.flag.mpr rfl⟩

theorem Expression.toUInt64 (h : Expression R a b) :
    Expression R ((Src env).sizeOps.toUInt64 a) (Dst.sizeOps.toUInt64 b) := by
  refine h.unary (z := .u64) (.convert .size (.scalar .u64)) (by intros _ _ h; cases h) Nat.toUInt64
    (fun _ => rfl) rfl ?_
  intro n slots x M m av val
  obtain ⟨rfl,bound⟩ := ValueRep.index.mp val
  cases w : M.width with
  | w32 =>
    rw [w] at bound
    change x < 2 ^ 32 at bound
    have ofBits : Scalar.u32.ofBits x = x.toUInt32 := UInt32.toBitVec_inj.mp (Cde.IntType.toBitVec_ofBits .u32 x)
    have wide : x.toUInt32.toUInt64 = x.toUInt64 := UInt64.toNat_inj.mp (by
      rw [UInt32.toNat_toUInt64]
      change x % 2^32 = x % 2^64
      rw [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt (Nat.lt_trans bound (by decide : 2^32 < 2^64))])
    refine ⟨_,rfl,ValueRep.scalar.mpr ?_⟩
    change (Eval.Value.word (Scalar.u64.toBits (Scalar.u32.ofBits x).toUInt64)).decodeScalar .u64 = some x.toUInt64
    rw [ofBits,wide,Eval.Value.decodeScalar_toBits]
  | w64 =>
    have ofBits : Scalar.u64.ofBits x = x.toUInt64 := UInt64.toBitVec_inj.mp (Cde.IntType.toBitVec_ofBits .u64 x)
    refine ⟨_,rfl,ValueRep.scalar.mpr ?_⟩
    change (Eval.Value.word (Scalar.u64.toBits (Scalar.u64.ofBits x))).decodeScalar .u64 = some x.toUInt64
    rw [ofBits,Eval.Value.decodeScalar_toBits]

end

theorem Expression.ofByte {a : (Src env).Exp σ .u8} {b : Dst.Exp σ .u8} (h : Expression R a b) :
    Expression R ((Src env).sizeOps.ofByte a) (Dst.sizeOps.ofByte b) := by
  refine h.unary (z := .index) (.convert (.scalar .u8) .size) (by intros _ _ h; cases h) UInt8.toNat
    (fun _ => rfl) rfl ?_
  intro n slots x M m av val
  obtain ⟨bits,rfl,read⟩ := val.word
  have decoded := ((Eval.Value.decode_word_iff ..).mp read).2
  have width : x.toNat < 2 ^ M.width.bits := by cases M.width <;> exact Nat.lt_trans x.toNat_lt_size (by decide)
  cases w : M.width with
  | w32 =>
    refine ⟨_,rfl,ValueRep.index.mpr ⟨?_,width⟩⟩
    change Eval.Value.word (Scalar.u32.toBits ((Scalar.u8.ofBits bits).toUInt64.toUInt32)) = .word x.toNat
    rw [decoded, Cde.IntType.toBits_eq]
    apply congrArg Eval.Value.word
    change x.toUInt64.toUInt32.toNat = x.toNat
    simp
  | w64 =>
    refine ⟨_,rfl,ValueRep.index.mpr ⟨?_,width⟩⟩
    change Eval.Value.word (Scalar.u64.toBits ((Scalar.u8.ofBits bits).toUInt64)) = .word x.toNat
    rw [decoded, Scalar.toBits_u64, UInt8.toNat_toUInt64]

end LeanGen.LLVM.Preservation
