import LeanGen.VerifiedCCde.Preservation.Entry
import LeanGen.VerifiedCCde.Correctness
import LeanGen.Semantics.Proc
import VerifiedCCLogic.Rules

/-! A compositional preservation proof for pure UInt64 expressions. The return statement
is taken from the generated translation unit and runs under VerifiedCC's C step relation. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Arithmetic
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

abbrev Body := (C : Cde) → C.Exp .empty .u64 → C.Exp .empty .u64

def eval (f : Body) (env : Cde.Dim.Env) (x : UInt64) : Except Semantics.Fault UInt64 :=
  f (Semantics.backendWith env) (fun _ => .ok x) ()

def gen (f : Body) (arg : Expr) : Build Expr := (f backend ⟨pure arg⟩).run

/-- A pure word expression preserves the builder context and denotes the same unsigned
integer in every C state in which the input has its required value. -/
def Preserves (f : Body) : Prop :=
  ∀ (arg : Expr) (ctx : Context), arg.ty = word →
    ∃ e, gen f arg ctx = .ok (e, ctx) ∧ e.ty = word ∧
      ∀ (env : Cde.Dim.Env) (x : UInt64), ∃ v, eval f env x = .ok v ∧
        ∀ (X : Ctx) (m : Mem), pureVal X m arg = some (x.toNat : Int) →
          pureVal X m e = some (v.toNat : Int)

theorem input : Preserves (fun _ x => x) :=
  fun e _ t => ⟨e, rfl, t, fun _ x => ⟨x, rfl, fun _ _ h => h⟩⟩

theorem constant (v : UInt64) : Preserves (fun C _ => C.lit v) := by
  intro _ _ _
  refine ⟨literal v.toNat, ?_, rfl, fun _ _ => ⟨v, rfl, ?_⟩⟩
  · change Except.ok (cast (scalar .u64) (literal (Cde.Scalar.u64.toBits v)), _) = _
    rw [Cde.Scalar.toBits_u64]
    rfl
  · intro _ _ _
    rw [show literal v.toNat = .mk (.intConst v.toNat) word .rvalue loc by rfl, pureVal]

private theorem arith_eval (op : ArithOp) (X : Ctx) (m : Mem) {a b : Expr} {x y : UInt64}
    (ta : a.ty = word) (tb : b.ty = word)
    (va : pureVal X m a = some (x.toNat : Int)) (vb : pureVal X m b = some (y.toNat : Int)) :
    pureVal X m (arith op a b) = intArith op false 64 x.toNat y.toNat := by
  unfold arith cast
  rw [ta, tb]
  change pureVal X m (.mk (.arith op (.unsigned 64) a b false) word .rvalue loc) = _
  rw [pureVal, ta, tb, va, vb]
  rfl

private theorem combine (f g : Body) (hf : Preserves f) (hg : Preserves g)
    (fn : Body) (op : ArithOp) (operation : UInt64 → UInt64 → UInt64)
    (lower : ∀ a, gen fn a = (do
      let x ← gen f a
      let y ← gen g a
      pure (arith op x y)))
    (source : ∀ env a, eval fn env a = (do
      let x ← eval f env a
      let y ← eval g env a
      pure (operation x y)))
    (arith_ok : ∀ x y : UInt64, intArith op false 64 x.toNat y.toNat =
      some ((operation x y).toNat : Int)) : Preserves fn := by
  intro arg ctx ty
  obtain ⟨a, ga, ta, sa⟩ := hf arg ctx ty
  obtain ⟨b, gb, tb, sb⟩ := hg arg ctx ty
  refine ⟨arith op a b, ?_, rfl, ?_⟩
  · rw [lower]
    simp only [StateT.bind, bind, ga, gb, Except.bind, pure, Except.pure, StateT.pure]
  intro env v
  obtain ⟨x, ea, va⟩ := sa env v
  obtain ⟨y, eb, vb⟩ := sb env v
  refine ⟨operation x y, ?_, ?_⟩
  · rw [source, ea, eb]
    rfl
  · intro X m h
    exact (arith_eval op X m ta tb (va X m h) (vb X m h)).trans (arith_ok x y)

theorem add {f g : Body} (hf : Preserves f) (hg : Preserves g) :
    Preserves (fun C a => C.add (f C a) (g C a)) := by
  apply combine f g hf hg _ .add (· + ·) (by intro; rfl) (by intros; rfl)
  intro x y
  rw [intArith_add_unsigned, UInt64.toNat_add, Int.natCast_emod, Int.natCast_add]
  rfl

theorem mul {f g : Body} (hf : Preserves f) (hg : Preserves g) :
    Preserves (fun C a => C.mul (f C a) (g C a)) := by
  apply combine f g hf hg _ .mul (· * ·) (by intro; rfl) (by intros; rfl)
  intro x y
  rw [intArith_mul_unsigned, UInt64.toNat_mul, Int.natCast_emod, Int.natCast_mul]
  rfl

theorem sub {f g : Body} (hf : Preserves f) (hg : Preserves g) :
    Preserves (fun C a => C.sub (f C a) (g C a)) := by
  apply combine f g hf hg _ .sub (· - ·) (by intro; rfl) (by intros; rfl)
  intro x y
  rw [intArith_sub_unsigned, UInt64.toNat_sub, Int.natCast_emod]
  congr 1
  have := y.toNat_lt_size
  change y.toNat < 2 ^ 64 at this
  rw [Int.natCast_add, Int.natCast_sub (Nat.le_of_lt this), Int.natCast_pow]
  omega

theorem neg {f : Body} (hf : Preserves f) :
    Preserves (fun C a => C.neg (f C a)) := by
  intro arg ctx ty
  obtain ⟨e, ge, t, sem⟩ := sub (constant 0) hf arg ctx ty
  refine ⟨e, ?_, t, ?_⟩
  · exact ge
  intro env x
  obtain ⟨v, ev, val⟩ := sem env x
  refine ⟨v, ?_, val⟩
  change (do let y ← eval f env x; pure (0 - y)) = .ok v at ev
  change Except.map (fun y : UInt64 => -y) (eval f env x) = .ok v
  cases h : eval f env x <;> rw [h] at ev
  · contradiction
  · simpa [Except.map, pure, Except.pure, bind, Except.bind] using ev

theorem bit_and {f g : Body} (hf : Preserves f) (hg : Preserves g) :
    Preserves (fun C a => C.logAnd (f C a) (g C a)) := by
  apply combine f g hf hg _ .bitAnd (· &&& ·) (by intro; rfl) (by intros; rfl)
  intro x y
  simp [intArith, UInt64.toNat_and, BitVec.ofInt_natCast, BitVec.toNat_and]

theorem bit_or {f g : Body} (hf : Preserves f) (hg : Preserves g) :
    Preserves (fun C a => C.logOr (f C a) (g C a)) := by
  apply combine f g hf hg _ .bitOr (· ||| ·) (by intro; rfl) (by intros; rfl)
  intro x y
  simp [intArith, UInt64.toNat_or, BitVec.ofInt_natCast, BitVec.toNat_or]

theorem bit_xor {f g : Body} (hf : Preserves f) (hg : Preserves g) :
    Preserves (fun C a => C.logXor (f C a) (g C a)) := by
  apply combine f g hf hg _ .bitXor (· ^^^ ·) (by intro; rfl) (by intros; rfl)
  intro x y
  simp [intArith, UInt64.toNat_xor, BitVec.ofInt_natCast, BitVec.toNat_xor]

private theorem masked_count {X : Ctx} {m : Mem} {b : Expr} {y : UInt64}
    (tb : b.ty = word) (vb : pureVal X m b = some (y.toNat : Int)) :
    pureVal X m (arith .bitAnd b (literal 63)) = some ((y &&& 63).toNat : Int) := by
  have v : pureVal X m (literal 63) = some ((63 : UInt64).toNat : Int) := by
    change pureVal X m (.mk (.intConst 63) word .rvalue loc) = _
    rw [pureVal]
    rfl
  rw [arith_eval _ X m tb rfl vb v]
  simp [intArith, UInt64.toNat_and, BitVec.ofInt_natCast, BitVec.toNat_and]

private theorem mask_eq (y : UInt64) : (y &&& 63).toNat = y.toNat % 64 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod y.toNat 6

theorem shift_left {f g : Body} (hf : Preserves f) (hg : Preserves g) :
    Preserves (fun C a => C.shiftLeft (f C a) (g C a)) := by
  intro arg ctx ty
  obtain ⟨a, ga, ta, sa⟩ := hf arg ctx ty
  obtain ⟨b, gb, tb, sb⟩ := hg arg ctx ty
  refine ⟨arith .shl a (arith .bitAnd b (literal 63)), ?_, rfl, ?_⟩
  · change ((do
      let z ← (do
        let x ← (do convert .u64 .u64 (← gen f arg))
        let y ← (do convert .u64 .u64 (← gen g arg))
        pure (arith .shl x (arith .bitAnd y (literal 63))))
      convert .u64 .u64 z) : Build Expr) ctx = _
    have same (z : Expr) : convert .u64 .u64 z = pure z := rfl
    simp only [same, StateT.bind, bind, ga, gb, Except.bind, pure, Except.pure, StateT.pure]
  intro env v
  obtain ⟨x, ea, va⟩ := sa env v
  obtain ⟨y, eb, vb⟩ := sb env v
  refine ⟨x <<< y, ?_, ?_⟩
  · change (Except.map id (do
      let x ← Except.map id (eval f env v)
      let y ← Except.map id (eval g env v)
      pure (x <<< y))) = _
    rw [ea, eb]
    rfl
  · intro X m h
    rw [arith_eval _ X m ta rfl (va X m h) (masked_count tb (vb X m h)), mask_eq, UInt64.toNat_shiftLeft,
      Nat.shiftLeft_eq, Int.natCast_emod (x.toNat * _) _, Int.natCast_mul, Int.natCast_pow]
    simp only [intArith, Int.toNat_natCast]
    split
    · omega
    · rfl

theorem shift_right {f g : Body} (hf : Preserves f) (hg : Preserves g) :
    Preserves (fun C a => C.shiftRight (f C a) (g C a)) := by
  intro arg ctx ty
  obtain ⟨a, ga, ta, sa⟩ := hf arg ctx ty
  obtain ⟨b, gb, tb, sb⟩ := hg arg ctx ty
  refine ⟨arith .shr a (arith .bitAnd b (literal 63)), ?_, rfl, ?_⟩
  · change ((do
      let z ← (do
        let x ← (do convert .u64 .u64 (← gen f arg))
        let y ← (do convert .u64 .u64 (← gen g arg))
        pure (arith .shr x (arith .bitAnd y (literal 63))))
      convert .u64 .u64 z) : Build Expr) ctx = _
    have same (z : Expr) : convert .u64 .u64 z = pure z := rfl
    simp only [same, StateT.bind, bind, ga, gb, Except.bind, pure, Except.pure, StateT.pure]
  intro env v
  obtain ⟨x, ea, va⟩ := sa env v
  obtain ⟨y, eb, vb⟩ := sb env v
  refine ⟨x >>> y, ?_, ?_⟩
  · change (Except.map id (do
      let x ← Except.map id (eval f env v)
      let y ← Except.map id (eval g env v)
      pure (x >>> y))) = _
    rw [ea, eb]
    rfl
  · intro X m h
    rw [arith_eval _ X m ta rfl (va X m h) (masked_count tb (vb X m h)), mask_eq, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow, Int.natCast_ediv, Int.natCast_pow]
    simp only [intArith, Int.toNat_natCast]
    split
    · omega
    · rfl

/-- A syntactic certificate. Membership mentions only Cde operations and is
independent of both interpreters. -/
inductive Supported : Body → Prop where
  | input : Supported (fun _ x => x)
  | constant (x : UInt64) : Supported (fun C _ => C.lit x)
  | neg {f : Body} : Supported f → Supported (fun C x => C.neg (f C x))
  | add {f g : Body} : Supported f → Supported g → Supported (fun C x => C.add (f C x) (g C x))
  | sub {f g : Body} : Supported f → Supported g → Supported (fun C x => C.sub (f C x) (g C x))
  | mul {f g : Body} : Supported f → Supported g → Supported (fun C x => C.mul (f C x) (g C x))
  | bitAnd {f g : Body} : Supported f → Supported g → Supported (fun C x => C.logAnd (f C x) (g C x))
  | bitOr {f g : Body} : Supported f → Supported g → Supported (fun C x => C.logOr (f C x) (g C x))
  | bitXor {f g : Body} : Supported f → Supported g → Supported (fun C x => C.logXor (f C x) (g C x))
  | shl {f g : Body} : Supported f → Supported g → Supported (fun C x => C.shiftLeft (f C x) (g C x))
  | shr {f g : Body} : Supported f → Supported g → Supported (fun C x => C.shiftRight (f C x) (g C x))

theorem preserves {f : Body} (h : Supported f) : Preserves f := by
  induction h with
  | input => exact input
  | constant v => exact constant v
  | neg _ x => exact neg x
  | add _ _ x y => exact add x y
  | sub _ _ x y => exact sub x y
  | mul _ _ x y => exact mul x y
  | bitAnd _ _ x y => exact bit_and x y
  | bitOr _ _ x y => exact bit_or x y
  | bitXor _ _ x y => exact bit_xor x y
  | shl _ _ x y => exact shift_left x y
  | shr _ _ x y => exact shift_right x y

def unary (f : Body) (C : CdeTop.Operations) : C.Proc [.base .u64] .u64 :=
  C.argBase "x" fun x => C.procBody (C.ret (f C x))

private def param : Param where
  var := { name := "a0", type := word, align := 8, loc }
  incoming := word

private def start : Context := { params := #[param] }

def argument := read (varExpr param.var)

private def bodyOf (e : Expr) : FunctionBody where
  params := #[param]
  locals := #[]
  body := .block #[] #[.ret (some e)]

private theorem kernel_run (name : String) (p : CdeTop.Kernel [.base .u64] .u64)
    {f : Body} (form : p.build = unary f) {e : Expr} (he : gen f argument start = .ok (e, start)) :
    (kernel name p).run {} =
      .ok ((), { start with block.statements := #[.ret (some e)] }) := by
  change (p.build target.toOperations).run {} = _
  rw [form]
  change ((gen f argument >>= fun z => emit (.ret (some z))) start) = _
  simp only [StateT.bind, bind, he, Except.bind]
  rfl

private theorem compiled_body (name : String) (p : CdeTop.Kernel [.base .u64] .u64)
    {f : Body} (form : p.build = unary f) {e : Expr} (he : gen f argument start = .ok (e, start))
    {u : Checked} (h : compileKernel name p = .ok u) :
    u.ast.functions = #[declaration name (.mk word [word] false true) (some (bodyOf e))] := by
  obtain ⟨c, run, ast⟩ := Preservation.compileKernel_body h
  have generated := kernel_run name p form he
  change (p target).run {} = _ at generated
  rw [generated] at run
  cases run
  rw [ast]
  rfl

private def dims (x : UInt64) : Cde.Dim.Env :=
  fun i => (CdeTop.ProcArgs.sizes [.base .u64] x)[i]?.getD 0

private theorem eval_result (p : CdeTop.Kernel [.base .u64] .u64) {f : Body} (form : p.build = unary f)
    {x v : UInt64} (h : eval f (dims x) x = .ok v) : Semantics.evalKernel p x = .ok v := by
  let env := dims x
  change (p.build (Semantics.kernelOperations env) 0 x) = .ok v
  rw [form]
  change (Except.map Prod.fst (do let y ← eval f env x; pure (y, ()))) = _
  rw [h]; rfl

/-- Agreement at the C function body boundary. The argument has been bound by the caller.
All C executions return the Lean result silently, without changing memory. -/
def Agrees (name : String) (p : CdeTop.Kernel [.base .u64] .u64) (u : Checked) : Prop :=
  ∃ body : FunctionBody,
    u.ast.functions = #[declaration name (.mk word [word] false true) (some body)] ∧
    ∀ x : UInt64, ∃ v, Semantics.evalKernel p x = .ok v ∧
      ∀ (a : Act) (m : Mem) (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) (b : Nat),
        a.body = body → a.locals "a0" = some b → cellVal m b 8 false 8 = some (x.toNat : Int) →
        Exec u.source E log
          (fun s => s = .ret (.int v.toNat) (.seq [] (.endBlock [] k)) a stk m)
          (.stmt body.body k a stk m)

/-- Correctness of the actual compiler for unary bodies built from the proved operations. -/
theorem compileKernel_correct {f : Body} (hf : Supported f)
    {p : CdeTop.Kernel [.base .u64] .u64} (form : p.build = unary f)
    {name : String} {u : Checked} (compiled : compileKernel name p = .ok u) :
    Agrees name p u := by
  obtain ⟨e, he, _, heval⟩ := preserves hf argument start rfl
  refine ⟨bodyOf e, compiled_body name p form he compiled, ?_⟩
  intro x
  obtain ⟨v, eval_v, val_v⟩ := heval (dims x) x
  refine ⟨v, eval_result p form eval_v, ?_⟩
  intro a m E log k stk b body bound cell
  have hd : declVol ⟨u.source, a⟩ (.local "a0") = false := by
    simp [declVol, Act.localVar, body, bodyOf, param, word]
    rfl
  have hr : readVal ⟨u.source, a⟩ m (.local "a0") word = cellVal m b 8 false 8 :=
    readVal_eq rfl hd bound rfl
  have arg : pureVal ⟨u.source, a⟩ m argument = some (x.toNat : Int) := by
    unfold argument read varExpr value lval param
    rw [pureVal]
    exact hr.trans cell
  apply exec_block .nil
  exact exec_nullSeq (exec_ret (val_v _ _ arg) (.done rfl))

end LeanGen.VerifiedCCde.Arithmetic
