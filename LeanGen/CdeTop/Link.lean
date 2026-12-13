import LeanGen.CdeTop
import LeanGen.NativeABI

/-! Procedure identity is the object body up to renaming its binders, including the
definitions of its callees. Recording runs alongside a final interpreter. It never
executes a kernel, and its result is independent of the native code generator. -/

set_option autoImplicit false

namespace LeanGen.CdeTop.Link

inductive Term where
  | op (name : String)
  | external (name : String)
  | var (level : Nat)
  | number (value : Nat)
  | ty (type : Cde.Ty)
  | dim (dimension : Cde.Dim)
  | app (fn arg : Term)
  | reference (name : String) (params : List Param) (result : Cde.Scalar) (body : Term)
  deriving BEq, ReflBEq

structure Definition where
  name : String
  params : List Param
  result : Cde.Scalar
  body : Term
  deriving BEq, ReflBEq

structure Symbol (S : List Param → Cde.Scalar → Type) (ps : List Param) (r : Cde.Scalar) where
  private mk ::
  definition : Definition
  value : S ps r

/-- Validate the dependencies and return a level above every variable in this body.
Referenced procedures have already been checked in their own scopes. -/
private def Term.validate (contains : Definition → Bool) (owner : String) (arrays : Nat) :
    Term → Except String Nat
  | .reference n ps r b => do
    unless contains ⟨n, ps, r, b⟩ do
      throw s!"Procedure '{owner}' calls '{n}' outside its module"
    return 0
  | .app f x => do return max (← f.validate contains owner arrays) (← x.validate contains owner arrays)
  | .external name => throw s!"Procedure '{owner}' uses unbound external argument '{name}'"
  | .dim (.param i) => do
    unless i < arrays do throw s!"Unbound procedure dimension {i} in '{owner}'"
    return 0
  | .var level => pure (level + 1)
  | _ => pure 0

private def Term.closedFrom (base : Nat) : Term → Bool
  | .var level => base ≤ level
  | .app f x => f.closedFrom base && x.closedFrom base
  | _ => true

def contains {S : List Param → Cde.Scalar → Type}
    (scope : Array (Entry (Symbol S))) (defn : Definition) : Bool :=
  scope.any fun e => e.name == defn.name && e.symbol.definition == defn

theorem contains_empty (S : List Param → Cde.Scalar → Type) :
    @contains S #[] = fun _ => false := by funext key; simp [contains]

structure Scope where
  level : Nat := 0
  arrays : Nat := 0

def Scope.next (s : Scope) : Scope := {s with level := s.level + 1}

/-- The two projections interpret the same HOAS binders. Only the identity traversal
needs to inspect a binder before the target supplies its actual argument. -/
structure Recorded (α : Type) where
  private mk ::
  describe : Scope → Term
  lower : Scope → α

variable {α β γ δ : Type}

private def atom (key : Term) (value : α) : Recorded α := ⟨fun _ => key, fun _ => value⟩

/-- The value supplied by the target when a recorded binder is opened. -/
def bound (level : Nat) (value : α) : Recorded α := atom (.var level) value

/-- A raw ABI argument has a name in its entry point and no binder in a named procedure. -/
def external (name : String) (value : α) : Recorded α := atom (.external name) value

def unary (op : Term) (f : α → β) (a : Recorded α) : Recorded β :=
  ⟨fun s => op.app (a.describe s), fun s => f (a.lower s)⟩

def binary (op : Term) (f : α → β → γ) (a : Recorded α) (b : Recorded β) : Recorded γ :=
  ⟨fun s => (op.app (a.describe s)).app (b.describe s), fun s => f (a.lower s) (b.lower s)⟩

private def ternary (op : Term) (f : α → β → γ → δ) (a : Recorded α) (b : Recorded β)
    (c : Recorded γ) : Recorded δ :=
  ⟨fun s => ((op.app (a.describe s)).app (b.describe s)).app (c.describe s),
   fun s => f (a.lower s) (b.lower s) (c.lower s)⟩

private def binder (op : Term) (placeholder : Scope → α) (bind : (α → β) → γ)
    (body : Recorded α → Recorded β) : Recorded γ :=
  ⟨fun s => op.app ((body (bound s.level (placeholder s))).describe s.next),
   fun s => bind fun v => (body (bound s.level v)).lower s.next⟩

private def numeric (k : Cde.Scalar) {E : Cde.Ty → Type} (n : Cde.Num E k) :
    Cde.Num (fun t => Recorded (E t)) k :=
  let op name := (Term.op name).app (.ty (.scalar k))
  { lit := fun x => atom ((op "lit").app (.number (k.toBits x))) (n.lit x)
    neg := unary (op "neg") n.neg
    add := binary (op "add") n.add
    sub := binary (op "sub") n.sub
    mul := binary (op "mul") n.mul
    div := binary (op "div") n.div
    equal := binary (op "equal") n.equal
    lt := binary (op "lt") n.lt
    gt := binary (op "gt") n.gt }

private def sizes {E : Cde.Ty → Type} (ops : Cde.SizeOps E) : Cde.SizeOps (fun t => Recorded (E t)) :=
  let bounded name (o : Cde.SizeOverflow) :=
    (Term.op name).app (.op (match o with | .reject => "reject" | .clamp => "clamp"))
  { add := fun x y l o => ternary (bounded "sizeAdd" o) (fun a b c => ops.add a b c o) x y l
    distance := binary (.op "distance") ops.distance
    mul := fun x y l o => ternary (bounded "sizeMul" o) (fun a b c => ops.mul a b c o) x y l
    div := binary (.op "sizeDiv") ops.div
    mod := binary (.op "sizeMod") ops.mod
    lt := binary (.op "sizeLt") ops.lt
    equal := binary (.op "sizeEq") ops.equal
    ofByte := unary (.op "ofByte") ops.ofByte
    toUInt64 := unary (.op "toUInt64") ops.toUInt64 }

/-- Record initializer leaves in declaration order and arrays in row-major order. -/
def initializer {E : Cde.Ty → Type} {t : Cde.Ty} :
    Cde.Initializer (fun u => Recorded (E u)) t → Recorded (Cde.Initializer E t)
  | @Cde.Initializer.value _ _ h x => unary (.op "value") (@Cde.Initializer.value _ _ h) x
  | @Cde.Initializer.last _ _ _ h x => unary (.op "last") (@Cde.Initializer.last _ _ _ h) (initializer x)
  | @Cde.Initializer.cons _ _ _ _ _ _ h x xs => binary (.op "cons") (@Cde.Initializer.cons _ _ _ _ _ _ h) (initializer x) (initializer xs)
  | .array xs =>
    let items := Vector.ofFn fun i => initializer (xs i)
    ⟨fun s => items.foldl (fun tree e => tree.app (e.describe s)) (.op "array"),
     fun s => .array fun i => items[i].lower s⟩

/-- Stand-ins for bound variables during structural inspection. Their target
projection is never executed by the identity interpreter. -/
structure Variables (C : Cde) where
  input : {σ : Cde.Region} → {t : Cde.Ty} → [Cde.IsBase t] → C.Exp σ t
  address : {σ τ : Cde.Region} → {t : Cde.Ty} → {r : Cde.Region} → C.Exp σ t → C.Exp τ (.ptr t r)

abbrev backend (C : Cde) (vars : Variables C) : Cde where
  Exp σ t := Recorded (C.Exp σ t)
  Stm σ t := Recorded (C.Stm σ t)
  num k {σ} := numeric k (C.num k (σ := σ))
  sizeOps {σ} := sizes (C.sizeOps (σ := σ))
  convert src dst := unary (((.op "convert" : Term).app (.ty (.scalar src))).app (.ty (.scalar dst)))
    (C.convert src dst)
  mod {_ k} := binary ((.op "mod" : Term).app (.ty (.scalar (.int k)))) C.mod
  math {_ k} _ op :=
    let name := match op with
      | .sin => "sin" | .cos => "cos" | .atan => "atan" | .atan2 => "atan2" | .rem => "rem"
      | .exp => "exp" | .log => "log"
    binary (((.op "math" : Term).app (.ty (.scalar k))).app (.op name)) (C.math op)
  bitwise {_ k} op :=
    let name := match op with
      | .and => "logAnd" | .or => "logOr" | .xor => "logXor"
      | .shl => "shl" | .shr => "shr" | .sar => "sar"
    binary (((.op "bitwise" : Term).app (.ty (.scalar (.int k)))).app (.op name)) (C.bitwise op)
  and := binary (.op "and") C.and
  or := binary (.op "or") C.or
  cond := ternary (.op "cond") C.cond
  check := binary (.op "check") C.check
  dim n := atom (.dim n) (C.dim n)
  fin {_ n} i := atom (((.op "fin" : Term).app (.dim (.fixed n))).app (.number i.val)) (C.fin i)
  checkFin n := unary ((.op "checkFin" : Term).app (.dim n)) (C.checkFin n)
  forFin n := binder ((.op "forFin" : Term).app (.dim n)) (fun _ => vars.input) (C.forFin n)
  arrayGet' := binary (.op "arrayGet") C.arrayGet'
  borrow p := unary (.op "borrow") C.borrow p
  load p := unary (.op "load") C.load p
  store p x := binary (.op "store") C.store p x
  fieldAddr {_ t _ _} p f :=
    unary (.app (.app (.op "fieldAddr") (.ty t)) (.number f.index)) (fun ptr => C.fieldAddr ptr f) p
  elementAddr p i := binary (.op "elementAddr") C.elementAddr p i
  unit := atom (.op "unit") C.unit
  seq := binary (.op "seq") C.seq
  if_ := ternary (.op "if") C.if_
  letL x body := ⟨fun s => ((.op "let" : Term).app (x.describe s)).app
      ((body (atom (.var s.level) (x.lower s))).describe s.next),
    fun s => C.letL (x.lower s) fun v => (body (atom (.var s.level) v)).lower s.next⟩
  newRef x body := ⟨fun s => ((.op "newRef" : Term).app (x.describe s)).app
      ((body (atom (.var s.level) (vars.address (x.lower s)))).describe s.next),
    fun s => C.newRef (x.lower s) fun v => (body (atom (.var s.level) v)).lower s.next⟩
  newStorage {_ t _} _ _ _ xs body :=
    let init := initializer xs
    ⟨fun s => ((.app (.op "newStorage") (.ty t) : Term).app (init.describe s)).app
        ((body (atom (.var s.level) vars.input)).describe s.next),
     fun s => C.newStorage (init.lower s) fun v => (body (atom (.var s.level) v)).lower s.next⟩
  weaken x := unary (.op "weaken") C.weaken x
  for_ lo hi body := ⟨fun s => (((.op "for" : Term).app (lo.describe s)).app (hi.describe s)).app
      ((body (atom (.var s.level) vars.input)).describe s.next),
    fun s => C.for_ (lo.lower s) (hi.lower s) fun v => (body (atom (.var s.level) v)).lower s.next⟩
  while_ := binary (.op "while") C.while_
  ret x := unary (.op "ret") C.ret x

/-- Record each scalar argument and each array argument's dimension at the call site. -/
def call {E : Cde.Ty → Type} {r : Cde.Scalar} (ps : List Param)
    (f : Recorded (Call E r ps)) : Call (fun t => Recorded (E t)) r ps :=
  match ps with
  | [] => f
  | .base _ :: rest => fun x => call rest
      ⟨fun s => (f.describe s).app (x.describe s), fun s => f.lower s (x.lower s)⟩
  | .array _ :: rest => fun {n} x => call rest
      ⟨fun s => ((f.describe s).app (.dim n)).app (x.describe s), fun s => f.lower s (x.lower s)⟩

abbrev Bind (C : CdeTop) := {ps : List Param} → {r : Cde.Scalar} →
  Array (Entry (Symbol C.Symbol)) → Definition → C.Proc ps r → Except String (C.Symbol ps r)

/-- Validate the name, dependencies, dimensions, and lexical scope before interpreting a body. -/
def validate (registered : Definition → Bool) (name : String) (ps : List Param) (r : Cde.Scalar)
    (describe : Scope → Term) : Except String Unit := do
  NativeABI.validateProcedure name (isNullaryInt32 := ps.isEmpty && r == .i32)
  let base ← (describe {}).validate registered name (ps.countP fun | .array _ => true | _ => false)
  -- Move the procedure's own binders above all observed levels. A value captured
  -- from an outer builder keeps its original level, even when both formals had level zero.
  if base != 0 && !(describe { level := base }).closedFrom base then
    throw s!"Procedure '{name}' captures a variable from an outer scope"

/-- Check dependencies at each module boundary, including a nested standalone link. -/
def bind {C : CdeTop} (interpret : Bind C) {ps : List Param} {r : Cde.Scalar}
    (scope : Array (Entry (Symbol C.Symbol))) (name : String) (proc : Recorded (C.Proc ps r)) :
    Except String (Symbol C.Symbol ps r) := do
  validate (contains scope) name ps r proc.describe
  let defn := { name, params := ps, result := r, body := proc.describe {} : Definition }
  return ⟨defn, ← interpret scope defn (proc.lower {})⟩

theorem validate_of_bind {C : CdeTop} {interpret : Bind C} {ps : List Param} {r : Cde.Scalar}
    {scope : Array (Entry (Symbol C.Symbol))} {name : String} {proc : Recorded (C.Proc ps r)}
    {symbol : Symbol C.Symbol ps r} (linked : bind (C := C) @interpret scope name proc = .ok symbol) :
    validate (contains scope) name ps r proc.describe = .ok () := by
  obtain ⟨⟨⟩, checked, _⟩ := exists_of_bind_eq_ok linked
  exact checked

theorem definition_of_bind {C : CdeTop} {interpret : Bind C} {ps : List Param} {r : Cde.Scalar}
    {scope : Array (Entry (Symbol C.Symbol))} {name : String} {proc : Recorded (C.Proc ps r)}
    {symbol : Symbol C.Symbol ps r} (linked : bind (C := C) @interpret scope name proc = .ok symbol) :
    symbol.definition = ⟨name,ps,r,proc.describe {}⟩ := by
  unfold bind at linked
  obtain ⟨_,_,rest⟩ := exists_of_bind_eq_ok linked
  obtain ⟨_,_,same⟩ := exists_of_bind_eq_ok rest
  cases same
  rfl

theorem bind_of_validate {C : CdeTop} {interpret : Bind C} {ps : List Param} {r : Cde.Scalar}
    {scope : Array (Entry (Symbol C.Symbol))} {name : String} {proc : Recorded (C.Proc ps r)}
    {v : C.Symbol ps r} (checked : validate (contains scope) name ps r proc.describe = .ok ())
    (implemented : interpret scope ⟨name, ps, r, proc.describe {}⟩ (proc.lower {}) = .ok v) :
    ∃ sym, bind (C := C) @interpret scope name proc = .ok sym ∧ sym.value = v ∧ sym.definition.name = name := by
  unfold bind
  rw [checked]
  simp only [implemented, pure, Except.pure]
  exact ⟨_, rfl, rfl, rfl⟩

/-- On a successful link the symbol contains precisely the target interpretation of this body. -/
theorem bind_value_of_ok {C : CdeTop} {interpret : Bind C} {ps : List Param} {r : Cde.Scalar}
    {scope : Array (Entry (Symbol C.Symbol))} {name : String} {proc : Recorded (C.Proc ps r)}
    {symbol : Symbol C.Symbol ps r} (linked : bind (C := C) @interpret scope name proc = .ok symbol) :
    interpret scope ⟨name, ps, r, proc.describe {}⟩ (proc.lower {}) = .ok symbol.value := by
  unfold bind at linked
  obtain ⟨_, _, checked⟩ := exists_of_bind_eq_ok linked
  obtain ⟨v, h, out⟩ := exists_of_bind_eq_ok checked
  cases out
  exact h

abbrev top (C : CdeTop) (vars : Variables C.toCde) (interpret : Bind C) : CdeTop where
  toCde := backend C.toCde vars
  Proc ps r w := Recorded (C.Proc ps r w)
  Symbol := Symbol C.Symbol
  procBody stmt := unary (.op "body") C.procBody stmt
  argBase hint next := binder (.op "argBase") (fun _ => vars.input) (C.argBase hint) next
  argArray mode hint := match mode with
    | .read => fun {_ _} next => ⟨fun s =>
        (.op "argArray" : Term).app ((next (n := .param s.arrays) (bound s.level vars.input)).describe
          {level := s.level + 1, arrays := s.arrays + 1}),
      fun s => C.argArray .read hint fun x => (next (bound s.level x)).lower
        {level := s.level + 1, arrays := s.arrays + 1}⟩
    | .write => fun body => ⟨fun s =>
        let p := vars.address (σ := .empty) vars.input
        (.op "argArray.write" : Term).app ((body (n := .param s.arrays)
          (.here (bound s.level p))).describe {level := s.level + 1, arrays := s.arrays + 1}),
      fun s => C.argArray .write hint fun x =>
        (body ⟨x.home, x.path, bound s.level x.pointer⟩).lower
          {level := s.level + 1, arrays := s.arrays + 1}⟩
  bindProc := bind (C := C) @interpret
  registered scope name f := name == f.definition.name && contains scope f.definition
  call {ps _ _} f := call ps (atom (.reference f.definition.name f.definition.params f.definition.result
    f.definition.body) (C.call f.value))

theorem registered_singleton {B : CdeTop} {vars : Variables B.toCde} {link : Bind B}
    {ps : List Param} {r : Cde.Scalar} (f : Symbol B.Symbol ps r) :
    (top B vars @link).registered #[⟨f.definition.name, f⟩] f.definition.name f = true := by
  change (_ && contains _ _) = true
  simp [contains]

end LeanGen.CdeTop.Link
