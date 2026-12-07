import LeanGen.LLVM.ArrayPreservation

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (VarId)
open Cde (Region Dim Ty)

private abbrev Src := Semantics.kernelOperations
private abbrev Dst := LLVMCde.kernelOperations

/-- The nonzero arm of unsigned division uses the native instruction. For zero, the
lowering returns the specified fallback, including the dividend for natural remainder. -/
theorem Computes.quotient {P : Assertion} (stable : Stable P)
    (ty : NativeType) (unsigned : ty = .size ∨ ∃ k, ty = .scalar (.int k) ∧ k.isSigned = false)
    (rem : Bool) (a b z : VarId) (x y fallback : Nat)
    (lhs : ∀ M s regs m, P M s regs m → WordAt a (fun _ => x) M s regs m)
    (rhs : ∀ M s regs m, P M s regs m → WordAt b (fun _ => y) M s regs m)
    (zero : ∀ M s regs m, P M s regs m → WordAt z (fun _ => fallback) M s regs m) :
    Computes (LLVMCde.quotient ty (if rem then .urem else .udiv) a b z) P
      (fun _ => if y = 0 then fallback else if rem then x % y else x / y) := by
  let op := if rem then Binary.urem else .udiv
  have eq : LLVMCde.quotient ty op a b z = (do
      let zero ← Build.literal ty 0
      let flag ← Build.primitive (.cmp .eq ty) #[b,zero]
      Build.choose ty flag (Pure.pure z) (Build.primitive (.binary op ty) #[a,b])) := by
    rcases unsigned with rfl | ⟨k,rfl,uns⟩
    · rfl
    · simp [LLVMCde.quotient,uns]
      rfl
  change Computes (LLVMCde.quotient ty op a b z) _ _
  rw [eq]
  apply Computes.bind stable (Computes.literal ty 0 P)
  intro zeros
  have cmp := Computes.binary (P := fun M s r m => P M s r m ∧ WordAt zeros (fun _ => 0) M s r m)
    (.cmp .eq ty) (by intros _ _ h; cases h) b zeros (fun _ => y) (fun _ => 0) (fun _ => if y = 0 then 1 else 0)
    (fun M s r m h => rhs M s r m h.1) (fun _ _ _ _ h => h.2) (fun M s r m _ => by
      rcases unsigned with rfl | ⟨i,rfl,_⟩ <;> by_cases hy : y = 0
      all_goals first | (subst y; rfl) | (simp only [ite_eq_right hy]; change Except.ok (Eval.Value.word (if y == 0 then 1 else 0),m) = _; simp [hy]))
  apply Computes.bind (stable.and (Operand.stable _ _)) cmp
  intro flag
  apply Computes.choose ((stable.and (Operand.stable _ _)).and (Operand.stable _ _)) ty flag (decide (y=0))
    (fun _ _ _ _ h => by simpa using (WordAt.read (x := fun _ => if y = 0 then 1 else 0) h.2)) (.pure _) (.primitive _ _)
  · intro h
    have hy := of_decide_eq_true h
    simp only [hy]
    exact Computes.pure z (fun M s r m h => zero M s r m h.1.1)
  · intro h
    have hy := of_decide_eq_false h
    simp only [ite_eq_right hy]
    have kind : ty = .size ∨ ∃ k, ty = .scalar (.int k) := unsigned.imp id fun ⟨k,eq,_⟩ => ⟨k,eq⟩
    apply Computes.binary (.binary op ty) (by intros _ _ h; cases h) a b (fun _ => x) (fun _ => y) _
      (fun M s r m h => lhs M s r m h.1.1) (fun M s r m h => rhs M s r m h.1.1)
    intro M s regs m _
    cases rem with
    | false => exact Eval.unsigned_div kind x y hy m
    | true => exact Eval.unsigned_rem kind x y hy m

variable {env : Dim.Env} {σ : Region} {R : BodyRelation env}

/-- Lift a raw size computation through arbitrary input expressions, keeping the checked
input widths available for the result. -/
private theorem sizeOperation {a c : (Src env).Exp σ .index} {b d : Dst.Exp σ .index}
    {src : (Src env).Exp σ .index} {dst : Dst.Exp σ .index}
    (l : Expression R a b) (r : Expression R c d) (op : Nat → Nat → Nat) (target : VarId → VarId → Build VarId)
    (source : ∀ st, src st = (do return op (← a st) (← c st)))
    (emitted : LLVMCde.expressionAction dst = (do target (← LLVMCde.expressionAction b) (← LLVMCde.expressionAction d)))
    (shape : ∀ v w, Build.BodyAction (target v w))
    (calculate : ∀ (P : Assertion), Stable P → ∀ v w x y,
      (∀ M s regs m, P M s regs m → WordAt v (fun _ => x) M s regs m) →
      (∀ M s regs m, P M s regs m → WordAt w (fun _ => y) M s regs m) →
      Computes (target v w) P (fun _ => op x y))
    (bound : ∀ w x y, x < 2 ^ SizeWidth.bits w → y < 2 ^ w.bits → op x y < 2 ^ w.bits) : Expression R src dst := by
  constructor
  · rw [emitted]; exact .bind l.state fun v => .bind r.state (shape v)
  · intro n slots st
    rw [source,emitted]
    apply Reads.binary (Environment.stable R n slots st) (fun _ v => Operand.stable v _) (l.reads n slots st) (r.reads n slots st) shape
    intro x v y w
    have stable := ((Environment.stable R n slots st).and (Operand.stable v (ValueRep env n slots .index x))).and
      (Operand.stable w (ValueRep env n slots .index y))
    have raw := calculate _ stable v w x y (fun _ _ _ _ h => (Holds.index_word h.1.2).1)
      (fun _ _ _ _ h => (Holds.index_word h.2).1)
    exact Computes.value (env := env) (t := .index) (n := n) (slots := slots) (op x y) raw
      (fun M _ _ _ _ h _ => ValueRep.index.mpr ⟨rfl,bound _ _ _ (Holds.index_word h.1.2).2 (Holds.index_word h.2).2⟩) stable

private theorem quotientShape (op : Binary) (a b z : VarId) : Build.BodyAction (LLVMCde.quotient .size op a b z) :=
  .bind (.literal _ _) fun _ => .bind (.primitive _ _) fun flag => .choose _ flag (.pure _) (.primitive _ _)

theorem Expression.indexDiv {a c : (Src env).Exp σ .index} {b d : Dst.Exp σ .index}
    (l : Expression R a b) (r : Expression R c d) : Expression R ((Src env).sizeOps.div a c) (Dst.sizeOps.div b d) := by
  let emit (v w : VarId) := do LLVMCde.quotient .size .udiv v w (← Build.literal .size 0)
  apply sizeOperation l r (· / ·) emit (fun _ => rfl) rfl (fun v w => .bind (.literal _ _) (quotientShape _ v w)) _
    (fun _ x y hx _ => Nat.lt_of_le_of_lt (Nat.div_le_self x y) hx)
  intro P stable v w x y lhs rhs
  apply Computes.bind stable (Computes.literal .size 0 P)
  intro zero
  have result := Computes.quotient (stable.and (WordAt.stable zero (fun _ => 0))) .size (.inl rfl) false v w zero x y 0
    (fun M s r m h => lhs M s r m h.1) (fun M s r m h => rhs M s r m h.1) (fun _ _ _ _ h => h.2)
  by_cases hy : y = 0 <;> simpa [hy] using result

theorem Expression.indexMod {a c : (Src env).Exp σ .index} {b d : Dst.Exp σ .index}
    (l : Expression R a b) (r : Expression R c d) : Expression R ((Src env).sizeOps.mod a c) (Dst.sizeOps.mod b d) := by
  apply sizeOperation l r (· % ·) (fun v w => LLVMCde.quotient .size .urem v w v) (fun _ => rfl) rfl
    (fun v w => quotientShape _ v w v) _ (fun _ x y hx _ => Nat.lt_of_le_of_lt (Nat.mod_le x y) hx)
  intro P stable v w x y lhs rhs
  have result := Computes.quotient stable .size (.inl rfl) true v w v x y x lhs rhs lhs
  by_cases hy : y = 0 <;> simpa [hy] using result

private theorem checked {α β : Type} {P : Assertion} {Q : α → β → Assertion} (stable : Stable P)
    {condition : Build VarId} {target : Build β} (bit : Bool) (src : Except Semantics.Fault α)
    (test : Computes condition P (fun _ => if bit then 1 else 0)) (shape : Build.BodyAction target)
    (pass : bit = true → Reads src target P Q) (fail : bit = false → src = .error .outOfBounds) :
    Reads src (do Build.check (← condition); target) P Q := by
  apply Computes.thenReads stable test
  intro flag
  have run := Reads.guardThen bit flag (stable.and (Operand.stable flag _))
    (fun _ _ _ _ h => WordAt.read (x := fun _ => if bit then 1 else 0) h.2) shape
    (fun eq => (pass eq).consequence (fun _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h))
  cases h : bit with
  | true => simpa [h] using run
  | false => simpa [h,fail h] using run

private theorem cmpSize {P : Assertion} (strict : Bool) (v w : VarId) (x y : SizeWidth → Nat)
    (lhs : ∀ M s regs m, P M s regs m → WordAt v x M s regs m)
    (rhs : ∀ M s regs m, P M s regs m → WordAt w y M s regs m) :
    Computes (Build.primitive (.cmp (if strict then .ult else .ule) .size) #[v,w]) P
      (fun sw => if (if strict then decide (x sw < y sw) else decide (x sw ≤ y sw)) then 1 else 0) := by
  apply Computes.binary _ (by intros _ _ h; cases h) v w x y _ lhs rhs
  intro M s regs m _; cases strict <;> rfl

theorem Expression.checkFin (d : Dim) {a : (Src env).Exp σ .index} {b : Dst.Exp σ .index}
    (h : Expression R a b) : Expression R ((Src env).checkFin d a) (Dst.checkFin d b) := by
  have dimShape := (Expression.dim (R := R) (σ := σ) d).state
  have tail (v : VarId) : Build.BodyAction (do
      let length ← LLVMCde.dimension d
      let flag ← Build.primitive (.cmp .ult .size) #[v,length]
      Build.check flag
      return v) := .bind dimShape fun _ => .bind (.primitive _ _) fun f => .bind (.check f) fun _ => .pure _
  refine ⟨.bind h.state tail,fun n slots st => ?_⟩
  apply Reads.bind (Environment.stable R n slots st) (h.reads n slots st) tail
  intro x v
  let P : Assertion := fun M s r m => Environment R n slots st M s r m ∧ Holds n slots .index x v M s r m
  have stable : Stable P := (Environment.stable R n slots st).and (Operand.stable v _)
  have length := dimensionWord env d P (fun _ _ _ _ h => h.1.dims)
  apply Computes.thenReads stable length
  intro len
  have test := cmpSize (P := fun M s r m => P M s r m ∧ WordAt len (fun _ => d.eval env) M s r m) true v len
    (fun _ => x) (fun _ => d.eval env) (fun _ _ _ _ h => (Holds.index_word h.1.2).1) (fun _ _ _ _ h => h.2)
  apply checked (stable.and (Operand.stable _ _)) (decide (x < d.eval env)) _ test (.pure v)
  · intro yes
    have lt := of_decide_eq_true yes
    simp only [lt, ↓reduceDIte]
    apply Reads.pure _ v
    intro M s regs m pre
    obtain ⟨word,fit⟩ := Holds.index_word pre.1.2
    exact ⟨word.1,_,word.read,ValueRep.fin.mpr ⟨rfl,fit⟩⟩
  · intro no
    simp [of_decide_eq_false no]

private theorem sub_exact {a b cap : Nat} (order : a ≤ b) (fit : b < cap) :
    (b+cap-a)%cap = b-a := by
  rw [show b+cap-a = b-a+cap by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem Expression.distance {a c : (Src env).Exp σ .index} {b d : Dst.Exp σ .index}
    (l : Expression R a b) (r : Expression R c d) : Expression R ((Src env).sizeOps.distance a c) (Dst.sizeOps.distance b d) := by
  let emit (v w : VarId) := do
    Build.check (← Build.primitive (.cmp .ule .size) #[v,w])
    Build.primitive (.binary .sub .size) #[w,v]
  have tail (v w : VarId) : Build.BodyAction (emit v w) := .bind (.primitive _ _) fun flag => .bind (.check flag) fun _ => .primitive _ _
  refine ⟨.bind l.state (fun v => .bind r.state (tail v)),fun n slots st => ?_⟩
  apply Reads.binary (Environment.stable R n slots st) (fun _ v => Operand.stable v _) (l.reads n slots st) (r.reads n slots st) tail
  intro x v y w
  let P : Assertion := fun M s regs m => (Environment R n slots st M s regs m ∧ Holds n slots .index x v M s regs m) ∧ Holds n slots .index y w M s regs m
  have stable : Stable P := ((Environment.stable R n slots st).and (Operand.stable _ _)).and (Operand.stable _ _)
  have lhs (M s regs m) (h : P M s regs m) := (Holds.index_word h.1.2).1
  have rhs (M s regs m) (h : P M s regs m) := (Holds.index_word h.2).1
  apply checked stable (decide (x≤y)) _ (cmpSize false v w _ _ lhs rhs) (.primitive _ _)
  · intro yes
    have le := of_decide_eq_true yes
    simp only [le, ↓reduceIte]
    have sub := Computes.binary (P := P) (.binary .sub .size) (by intros _ _ h; cases h) w v
      (fun _ => y) (fun _ => x) (fun _ => y-x) rhs lhs (fun M s regs m h => by
        change Except.ok (Eval.Value.word ((y+2^M.width.bits-x)%2^M.width.bits),m) = _
        rw [sub_exact le (Holds.index_word h.2).2])
    exact Computes.value (env := env) (t := .index) (n := n) (slots := slots) (y-x) sub
      (fun _ _ _ _ _ h _ => ValueRep.index.mpr ⟨rfl,Nat.lt_of_le_of_lt (Nat.sub_le ..) (Holds.index_word h.2).2⟩) stable
  · intro no
    simp [of_decide_eq_false no]

private def fitsFlag (mul : Bool) (a b cap : VarId) : Build VarId :=
  if mul then do
    let zero ← Build.literal .size 0
    let bz ← Build.primitive (.cmp .eq .size) #[b,zero]
    let maxA ← LLVMCde.quotient .size .udiv cap b zero
    let le ← Build.primitive (.cmp .ule .size) #[a,maxA]
    Build.primitive (.binary .or .flag) #[bz,le]
  else do
    let le ← Build.primitive (.cmp .ule .size) #[a,cap]
    let delta ← Build.primitive (.binary .sub .size) #[cap,a]
    let fits ← Build.primitive (.cmp .ule .size) #[b,delta]
    Build.primitive (.binary .and .flag) #[le,fits]

private theorem flagShape (mul : Bool) (a b cap : VarId) : Build.BodyAction (fitsFlag mul a b cap) := by
  cases mul with
  | false => exact .bind (.primitive _ _) fun _ => .bind (.primitive _ _) fun _ => .bind (.primitive _ _) fun _ => .primitive _ _
  | true =>
    exact .bind (.literal _ _) fun z => .bind (.primitive _ _) fun _ =>
      .bind (quotientShape .udiv cap b z) fun _ => .bind (.primitive _ _) fun _ => .primitive _ _

private theorem boundedForm (mul : Bool) (a b cap : VarId) (policy : Cde.SizeOverflow) :
    LLVMCde.bounded mul a b cap policy = (do
      let flag ← fitsFlag mul a b cap
      let op := Build.primitive (.binary (if mul then .mul else .add) .size) #[a,b]
      match policy with
      | .reject => do Build.check flag; op
      | .clamp => Build.choose .size flag op (pure cap)) := by
  cases mul <;> cases policy <;> rfl

private def supportedSize (mul : Bool) (x y : Nat) := if mul then x*y else x+y

private theorem checkArithmetic {P : Assertion} (stable : Stable P) (mul : Bool) (a b cap : VarId) (x y lim : Nat)
    (lhs : ∀ M s regs m, P M s regs m → WordAt a (fun _ => x) M s regs m)
    (rhs : ∀ M s regs m, P M s regs m → WordAt b (fun _ => y) M s regs m)
    (limit : ∀ M s regs m, P M s regs m → WordAt cap (fun _ => lim) M s regs m ∧ lim < 2 ^ M.width.bits) :
    Computes (fitsFlag mul a b cap) P (fun _ => if supportedSize mul x y ≤ lim then 1 else 0) := by
  cases mul with
  | false =>
    let delta (w : SizeWidth) := (lim + 2^w.bits - x) % 2^w.bits
    apply Computes.bind stable (cmpSize false a cap _ _ lhs (fun M s r m h => (limit M s r m h).1))
    intro le
    have d := Computes.binary (P := fun M s r m => P M s r m ∧ WordAt le (fun _ => if decide (x≤lim) then 1 else 0) M s r m)
      (.binary .sub .size) (by intros _ _ eq; cases eq) cap a (fun _ => lim) (fun _ => x) delta
      (fun M s r m h => (limit M s r m h.1).1) (fun M s r m h => lhs M s r m h.1) (fun _ _ _ _ _ => rfl)
    apply Computes.bind (stable.and (Operand.stable _ _)) d
    intro rem
    apply Computes.bind ((stable.and (Operand.stable _ _)).and (Operand.stable _ _))
      (cmpSize false b rem _ _ (fun M s regs m h => rhs M s regs m h.1.1) (fun _ _ _ _ h => h.2))
    intro good
    apply Computes.binary (.binary .and .flag) (by intros _ _ eq; cases eq) le good
      (fun _ => if decide (x≤lim) then 1 else 0) (fun w => if decide (y≤delta w) then 1 else 0) _
      (fun _ _ _ _ h => h.1.1.2) (fun _ _ _ _ h => h.2)
    intro M s regs m h
    change Except.ok (Eval.Value.word ((if decide (x≤lim) then 1 else 0) &&& (if decide (y≤delta M.width) then 1 else 0)),m) = _
    by_cases small : x≤lim
    · have value : delta M.width = lim-x := sub_exact small (limit M s regs m h.1.1.1).2
      by_cases good : x+y≤lim
      · simp [small,value,show y≤lim-x by omega,supportedSize,good]
      · simp [small,value,show ¬y≤lim-x by omega,supportedSize,good]
    · simp [small,supportedSize,show ¬x+y≤lim by omega]
  | true =>
    apply Computes.bind stable (Computes.literal .size 0 P)
    intro z
    have isZero := Computes.binary (P := fun M s r m => P M s r m ∧ WordAt z (fun _ => 0) M s r m)
      (.cmp .eq .size) (by intros _ _ eq; cases eq) b z (fun _ => y) (fun _ => 0) (fun _ => if y == 0 then 1 else 0)
      (fun M s r m h => rhs M s r m h.1) (fun _ _ _ _ h => h.2) (fun _ _ _ _ _ => rfl)
    apply Computes.bind (stable.and (Operand.stable _ _)) isZero
    intro zero
    have bounds := Computes.quotient ((stable.and (Operand.stable _ _)).and (Operand.stable zero (fun _ _ raw => raw = .word (if y == 0 then 1 else 0)))) .size (.inl rfl) false cap b z lim y 0
      (fun M s r m h => (limit M s r m h.1.1).1) (fun M s r m h => rhs M s r m h.1.1) (fun _ _ _ _ h => h.1.2)
    apply Computes.bind ((stable.and (Operand.stable _ _)).and (Operand.stable _ _)) bounds
    intro maxA
    let quotient (_ : SizeWidth) := if y=0 then 0 else lim/y
    apply Computes.bind (((stable.and (WordAt.stable z (fun _ => 0))).and (WordAt.stable zero (fun _ => if y == 0 then 1 else 0))).and (WordAt.stable maxA quotient))
      (cmpSize false a maxA (fun _ => x) quotient (fun M s regs m h => lhs M s regs m h.1.1.1) (fun _ _ _ _ h => h.2))
    intro le
    apply Computes.binary (.binary .or .flag) (by intros _ _ eq; cases eq) zero le
      (fun _ => if y == 0 then 1 else 0) (fun _ => if decide (x ≤ (if y=0 then 0 else lim/y)) then 1 else 0) _
      (fun _ _ _ _ h => h.1.1.2) (fun _ _ _ _ h => h.2)
    intro M s regs m _
    change Except.ok (Eval.Value.word ((if y == 0 then 1 else 0) ||| (if decide (x ≤ (if y=0 then 0 else lim/y)) then 1 else 0)),m) = _
    by_cases no : y = 0
    · subst y; by_cases h : x=0 <;> simp [h,supportedSize]
    · by_cases order : x*y≤lim <;> simp [no,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero no),supportedSize,order]

private def limited (p : Cde.SizeOverflow) (x n : Nat) : Except Semantics.Fault Nat :=
  match p with
  | .reject => if x≤n then .ok x else .error .outOfBounds
  | .clamp => .ok (min x n)

private theorem boundedSize {P : Assertion} (stable : Stable P) (mul : Bool) (policy : Cde.SizeOverflow)
    (a b cap : VarId) (x y lim : Nat) (level : Nat) (places : Nat → Nat)
    (lhs : ∀ M s regs m, P M s regs m → WordAt a (fun _ => x) M s regs m)
    (rhs : ∀ M s regs m, P M s regs m → WordAt b (fun _ => y) M s regs m)
    (limit : ∀ M s regs m, P M s regs m → WordAt cap (fun _ => lim) M s regs m ∧ lim < 2 ^ M.width.bits) :
    Reads (limited policy (supportedSize mul x y) lim) (LLVMCde.bounded mul a b cap policy) P (Holds (env := env) level places .index) := by
  let value := supportedSize mul x y
  let operation := Build.primitive (.binary (if mul then .mul else .add) .size) #[a,b]
  have ok := checkArithmetic stable mul a b cap x y lim lhs rhs limit
  have whenFits {F : Assertion} (kept : Stable F) (old : ∀ M s r m, F M s r m → P M s r m) (fit : value≤lim) :
      Reads (.ok value) operation F (Holds (env := env) level places .index) := by
    have compute := Computes.binary (P := F) (.binary (if mul then .mul else .add) .size) (by intros _ _ h; cases h)
      a b (fun _ => x) (fun _ => y) (fun _ => value) (fun M s r m h => lhs M s r m (old M s r m h))
      (fun M s r m h => rhs M s r m (old M s r m h)) (fun M s r m h => by
        have width : value < 2^M.width.bits := Nat.lt_of_le_of_lt fit (limit M s r m (old M s r m h)).2
        cases mul <;> change Except.ok (Eval.Value.word (value % 2^M.width.bits),m) = _ <;> rw [Nat.mod_eq_of_lt width])
    exact Computes.value (env := env) (t := .index) (n := level) (slots := places) value compute
      (fun M s r m _ h _ => ValueRep.index.mpr ⟨rfl,Nat.lt_of_le_of_lt fit (limit M s r m (old M s r m h)).2⟩) kept
  rw [boundedForm]
  cases policy with
  | reject =>
    change Reads _ (fitsFlag mul a b cap >>= fun flag => Build.check flag >>= fun _ => operation) P _
    apply checked stable (decide (value≤lim)) _ (by simpa using ok) (.primitive _ _)
    · intro yes
      have fit := of_decide_eq_true yes
      simpa only [limited,show supportedSize mul x y ≤ lim from fit,↓reduceIte] using whenFits stable (fun _ _ _ _ h => h) fit
    · intro h; simp [limited,show ¬supportedSize mul x y ≤ lim from of_decide_eq_false h]
  | clamp =>
    change Reads (.ok (min value lim)) (fitsFlag mul a b cap >>= fun flag => Build.choose .size flag operation (pure cap)) P _
    apply Computes.thenReads stable ok
    intro flag
    let F : Assertion := fun M s regs m => P M s regs m ∧ WordAt flag (fun _ => if value ≤ lim then 1 else 0) M s regs m
    have kept : Stable F := stable.and (Operand.stable _ _)
    have choose := Reads.choose kept (ValueRep env level places .index) .size (decide (value≤lim)) flag
      (fun _ _ _ _ h => by simpa using (WordAt.read (x := fun _ => if value≤lim then 1 else 0) h.2))
      (ls := Build.BodyAction.primitive (.binary (if mul then .mul else .add) .size) #[a,b]) (rs := Build.BodyAction.pure cap)
      (left := .ok (min value lim)) (right := .ok (min value lim))
      (fun yes => by
        have le := of_decide_eq_true yes
        rw [Nat.min_eq_left le]
        exact whenFits kept (fun _ _ _ _ h => h.1) le)
      (fun no => by
        have le := Nat.le_of_not_ge (of_decide_eq_false no)
        rw [Nat.min_eq_right le]
        apply Reads.pure _ cap
        intro M s regs m h
        obtain ⟨word,fit⟩ := limit M s regs m h.1
        exact ⟨word.1,_,word.read,ValueRep.index.mpr ⟨rfl,fit⟩⟩)
    simpa only [ite_self] using choose

private theorem boundedOperation {a c e : (Src env).Exp σ .index} {b d f : Dst.Exp σ .index}
    (l : Expression R a b) (r : Expression R c d) (cap : Expression R e f) (mul : Bool) (policy : Cde.SizeOverflow) :
    Expression R (if mul then (Src env).sizeOps.mul a c e policy else (Src env).sizeOps.add a c e policy)
      (if mul then Dst.sizeOps.mul b d f policy else Dst.sizeOps.add b d f policy) := by
  let emit := do LLVMCde.bounded mul (←LLVMCde.expressionAction b) (←LLVMCde.expressionAction d) (←LLVMCde.expressionAction f) policy
  have output : LLVMCde.expressionAction (if mul then Dst.sizeOps.mul b d f policy else Dst.sizeOps.add b d f policy) = emit := by cases mul <;> rfl
  have tail (v w q : VarId) : Build.BodyAction (LLVMCde.bounded mul v w q policy) := by
    rw [boundedForm]
    cases policy with
    | clamp => exact .bind (flagShape mul v w q) fun flag => .choose _ flag (.primitive _ _) (.pure _)
    | reject => exact .bind (flagShape mul v w q) fun flag => .bind (.check flag) fun _ => .primitive _ _
  have input (st : σ.denoteIn env) :
      (if mul then (Src env).sizeOps.mul a c e policy else (Src env).sizeOps.add a c e policy) st =
      (do let x ← a st; let y ← c st; limited policy (supportedSize mul x y) (←e st)) := by cases mul <;> cases policy <;> rfl
  constructor
  · rw [output]; exact .bind l.state fun v => .bind r.state fun w => .bind cap.state (tail v w)
  · intro n slots st
    rw [input,output]
    apply Reads.binary (Environment.stable R n slots st) (fun _ v => Operand.stable v _) (l.reads n slots st) (r.reads n slots st)
      (fun v w => .bind cap.state (tail v w))
    intro x v y w
    have stable := ((Environment.stable R n slots st).and (Operand.stable v (ValueRep env n slots .index x))).and
      (Operand.stable w (ValueRep env n slots .index y))
    apply Reads.bind stable ((cap.reads n slots st).consequence (fun _ _ _ _ h => h.1.1) (fun _ _ _ _ _ _ h => h)) (tail v w)
    intro lim q
    exact boundedSize (stable.and (Operand.stable _ _)) mul policy v w q x y lim n slots
      (fun _ _ _ _ h => (Holds.index_word h.1.1.2).1) (fun _ _ _ _ h => (Holds.index_word h.1.2).1)
      (fun _ _ _ _ h => Holds.index_word h.2)

theorem Expression.sizeAdd {a c e : (Src env).Exp σ .index} {b d f : Dst.Exp σ .index}
    (l : Expression R a b) (r : Expression R c d) (cap : Expression R e f) (p : Cde.SizeOverflow) :
    Expression R ((Src env).sizeOps.add a c e p) (Dst.sizeOps.add b d f p) := boundedOperation l r cap false p

theorem Expression.sizeMul {a c e : (Src env).Exp σ .index} {b d f : Dst.Exp σ .index}
    (l : Expression R a b) (r : Expression R c d) (cap : Expression R e f) (p : Cde.SizeOverflow) :
    Expression R ((Src env).sizeOps.mul a c e p) (Dst.sizeOps.mul b d f p) := boundedOperation l r cap true p

end LeanGen.LLVM.Preservation
