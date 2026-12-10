import LeanGen.LLVM.Lower

/-! Executable semantics of the kernel fragment of Lean IR. Calls and jumps consume a
shared step budget. Raw memory uses allocation identity and byte offsets. -/

set_option autoImplicit false

namespace LeanGen.LLVM.Eval
open Lean.IR (Arg FnBody IRType Param VarId)

/-- Scalar words carry their exact bits, including signed zeros and NaN payloads. -/
inductive Value where
  | word (bits : Nat)
  | ptr (allocation byteOffset : Nat)
  | unit
  deriving BEq, Repr, Inhabited

inductive Fault where
  | aborted
  | outOfFuel
  | invalid (reason : String)
  | undefinedBehavior (reason : String)
  deriving BEq, Repr, Inhabited

structure Allocation where
  element : NativeType
  cells : Array (Option Value)
  writable : Bool := true
  deriving Inhabited

abbrev Memory := Array Allocation

def Allocation.input (element : NativeType) (values : Array Value) (writable := false) : Allocation :=
  ⟨element, values.map some, writable⟩

/-- The read-only buffer passed to a kernel on an array of 64-bit words. -/
def Allocation.uint64Input (xs : Array UInt64) : Allocation :=
  .input (.scalar .u64) (xs.map fun x => .word x.toNat)

abbrev Result := Except Fault
abbrev EvalM := StateT Memory Result

private def signed (width n : Nat) : Int :=
  if n < 2 ^ (width - 1) then n else (n : Int) - 2 ^ width

private theorem signed_bits {n : Nat} (x : BitVec n) (pos : 0 < n) : signed n x.toNat = x.toInt := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [signed,Nat.pow_succ,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int]
  by_cases lo : x.toNat < 2^k <;> simp [lo,show (2*x.toNat < 2^k*2) ↔ x.toNat < 2^k by omega,Int.pow_succ]

private def bit (p : Bool) : Value := .word (if p then 1 else 0)

private def intBin (op : Binary) (width a b : Nat) : Result Value := do
  let m := 2 ^ width
  let n ← match op with
    | .add => pure ((a + b) % m)
    | .sub => pure ((a + m - b) % m)
    | .mul => pure ((a * b) % m)
    | .and => pure (a &&& b)
    | .or => pure (a ||| b)
    | .udiv | .urem | .sdiv => do
      if b == 0 then throw (.undefinedBehavior "integer division by zero")
      else if op == .udiv then pure (a / b)
      else if op == .urem then pure (a % b)
      else if a == 2 ^ (width - 1) && b == m - 1 then
        throw (.undefinedBehavior "signed division overflow")
      else pure (((signed width a).tdiv (signed width b)) % (m : Int)).toNat
    | _ => throw (.invalid "expected an integer operator")
  return .word n

private def floatBin {α : Type} [Add α] [Sub α] [Mul α] [Div α]
    (op : Binary) (a b : α) : Result α :=
  match op with
  | .fadd => .ok (a + b) | .fsub => .ok (a - b) | .fmul => .ok (a * b) | .fdiv => .ok (a / b)
  | _ => .error (.invalid "expected a floating-point operator")

private def floatCmp {α : Type} [BEq α] [LT α] [DecidableLT α]
    (op : Compare) (a b : α) : Result Value :=
  match op with
  | .oeq => .ok (bit (a == b)) | .olt => .ok (bit (a < b)) | .ogt => .ok (bit (b < a))
  | _ => .error (.invalid "expected an ordered floating-point comparison")

private def compareWords (w : SizeWidth) (t : NativeType) (op : Compare) (a b : Nat) : Result Value :=
  match t with
  | .scalar .f32 => floatCmp op (Float32.ofBits a.toUInt32) (Float32.ofBits b.toUInt32)
  | .scalar .f64 => floatCmp op (Float.ofBits a.toUInt64) (Float.ofBits b.toUInt64)
  | _ => match op with
    | .eq => .ok (bit (a == b))
    | .ult => .ok (bit (a < b)) | .ule => .ok (bit (a ≤ b)) | .ugt => .ok (bit (b < a))
    | .slt => .ok (bit (signed (t.width w) a < signed (t.width w) b))
    | .sgt => .ok (bit (signed (t.width w) b < signed (t.width w) a))
    | _ => .error (.invalid "expected an integer comparison")

private def scalar (w : SizeWidth) : NativeType → Result Cde.Scalar
  | .scalar k => pure k
  | .size => pure (if w == .w32 then .u32 else .u64)
  | _ => throw (.invalid "expected a numeric type")

private def cell (w : SizeWidth) (mem : Memory) (t : NativeType) (id offset : Nat) :
    Result (Allocation × Nat) := do
  let some alloc := mem[id]? | throw (.undefinedBehavior "unknown allocation")
  let bytes := t.width w / 8
  unless t.sameStorage alloc.element && bytes != 0 && offset % bytes == 0 do
    throw (.undefinedBehavior "incompatible memory access")
  let index := offset / bytes
  unless index < alloc.cells.size do throw (.undefinedBehavior "out-of-bounds memory access")
  return (alloc, index)

/-- Execute one native primitive against the frame's memory. -/
def primitive (w : SizeWidth) (op : Prim) (args : List Value) : EvalM Value := do
  match op, args with
  | .binary op (.scalar .f32), [.word a, .word b] =>
    let v ← liftM (floatBin op (Float32.ofBits a.toUInt32) (Float32.ofBits b.toUInt32))
    return .word v.toBits.toNat
  | .binary op (.scalar .f64), [.word a, .word b] =>
    let v ← liftM (floatBin op (Float.ofBits a.toUInt64) (Float.ofBits b.toUInt64))
    return .word v.toBits.toNat
  | .binary op t, [.word a, .word b] => liftM (intBin op (t.width w) a b)
  | .cmp op t, [.word a, .word b] => liftM (compareWords w t op a b)
  | .convert src dst, [.word a] =>
    let src ← liftM (scalar w src)
    let dst ← liftM (scalar w dst)
    return .word (dst.toBits (src.convert dst (src.ofBits a)))
  | .bitsToFloat _, [.word a] => return .word a
  | .fneg t, [.word a] => return .word (a ^^^ 2 ^ (t.width w - 1))
  | .alloc t n, [] =>
    unless t.allocationFits w n do throw (.invalid "local allocation exceeds target object size")
    let mem ← get
    set (mem.push ⟨t, Array.replicate n none, true⟩)
    return .ptr mem.size 0
  | .offset t, [.ptr id offset, .word i] =>
    return .ptr id ((offset + i * (t.width w / 8)) % 2 ^ w.bits)
  | .load t, [.ptr id offset] =>
    let (a, i) ← liftM (cell w (← get) t id offset)
    let some v := a.cells[i]?.join | throw (.undefinedBehavior "uninitialized load")
    return v
  | .store t, [.ptr id offset, x] =>
    let mem ← get
    let (a, i) ← liftM (cell w mem t id offset)
    unless a.writable do throw (.undefinedBehavior "write to read-only allocation")
    set (mem.set! id { a with cells := a.cells.set! i (some x) })
    return .unit
  | .abort, [] => throw .aborted
  | _, _ => throw (.invalid "invalid primitive arguments")

/-- The guarded unsigned operations only enter a division instruction with a nonzero divisor. -/
theorem unsigned_div {w : SizeWidth} {t : NativeType} (kind : t = .size ∨ ∃ k, t = .scalar (.int k))
    (a b : Nat) (nz : b ≠ 0) (m : Memory) :
    (primitive w (.binary .udiv t) [.word a,.word b]).run m = .ok (.word (a/b),m) := by
  rcases kind with rfl | ⟨k,rfl⟩ <;> simp [primitive,intBin,nz,liftM,monadLift,MonadLift.monadLift,StateT.lift,
    StateT.run,bind,Except.bind,pure,Except.pure] <;> rfl

theorem unsigned_rem {w : SizeWidth} {t : NativeType} (kind : t = .size ∨ ∃ k, t = .scalar (.int k))
    (a b : Nat) (nz : b ≠ 0) (m : Memory) :
    (primitive w (.binary .urem t) [.word a,.word b]).run m = .ok (.word (a%b),m) := by
  rcases kind with rfl | ⟨k,rfl⟩ <;> simp [primitive,intBin,nz,liftM,monadLift,MonadLift.monadLift,StateT.lift,
    StateT.run,bind,Except.bind,pure,Except.pure] <;> rfl

/-- Signed comparisons interpret canonical words as two's-complement values. -/
theorem signed_lt (w : SizeWidth) (k : Cde.IntType) (a b : BitVec k.width) (m : Memory) :
    (primitive w (.cmp .slt (.scalar (.int k))) [.word a.toNat,.word b.toNat]).run m =
      .ok (.word (if a.toInt < b.toInt then 1 else 0),m) := by
  have pos : 0 < k.width := by cases k <;> decide
  change Except.ok (Value.word (if decide (signed k.width a.toNat < signed k.width b.toNat) then 1 else 0),m) = _
  rw [signed_bits a pos,signed_bits b pos]
  simp

theorem signed_gt (w : SizeWidth) (k : Cde.IntType) (a b : BitVec k.width) (m : Memory) :
    (primitive w (.cmp .sgt (.scalar (.int k))) [.word a.toNat,.word b.toNat]).run m =
      .ok (.word (if b.toInt < a.toInt then 1 else 0),m) := signed_lt w k b a m

/-- The non-overflowing signed division instruction agrees with two's-complement division. -/
theorem signed_div (w : SizeWidth) (k : Cde.IntType) (a b : BitVec k.width) (m : Memory)
    (nz : b.toNat ≠ 0) (normal : ¬ (a.toNat = 2^(k.width-1) ∧ b.toNat = 2^k.width-1)) :
    (primitive w (.binary .sdiv (.scalar (.int k))) [.word a.toNat,.word b.toNat]).run m =
      .ok (.word (a.sdiv b).toNat,m) := by
  have pos : 0 < k.width := by cases k <;> decide
  have normalBits : a ≠ BitVec.intMin k.width ∨ b ≠ -1#k.width := by
    by_cases min : a = BitVec.intMin k.width
    · exact .inr (fun neg => normal ⟨min ▸ BitVec.toNat_intMin_of_pos pos,by simp [neg,BitVec.neg_one_eq_allOnes]⟩)
    · exact .inl min
  have quo := BitVec.toInt_sdiv_of_ne_or_ne a b normalBits
  have normalize : (((signed k.width a.toNat).tdiv (signed k.width b.toNat)) % ((2^k.width : Nat) : Int)).toNat =
      (a.sdiv b).toNat := by
    rw [signed_bits a pos,signed_bits b pos,← quo,Int.natCast_pow,Int.cast_ofNat_Int,BitVec.toInt_emod_two_pow,Int.toNat_natCast]
  rw [Int.natCast_pow,Int.cast_ofNat_Int] at normalize
  simp [show (Binary.sdiv == .udiv) = false by decide,show (Binary.sdiv == .urem) = false by decide,
    primitive,intBin,NativeType.width,Cde.Scalar.width,nz,normal,liftM,monadLift,MonadLift.monadLift,
    StateT.lift,StateT.run,bind,Except.bind,pure,Except.pure,normalize]

private theorem cell_at {w : SizeWidth} {t : NativeType} {m : Memory} {a : Allocation} {id i : Nat}
    (allocated : m[id]? = some a) (typed : t.sameStorage a.element = true)
    (bytes : 0 < t.width w / 8) (valid : i < a.cells.size) :
    cell w m t id (i * (t.width w / 8)) = .ok (a, i) := by
  simp [cell, allocated, typed, Nat.ne_of_gt bytes, Nat.mul_div_cancel _ bytes, valid]
  rfl

/-- Read any initialized cell at its byte offset, leaving the full heap unchanged. -/
theorem load_cell {w : SizeWidth} {t : NativeType} {m : Memory} {a : Allocation} {id i : Nat} {v : Value}
    (allocated : m[id]? = some a) (typed : t.sameStorage a.element = true)
    (bytes : 0 < t.width w / 8) (valid : i < a.cells.size) (stored : a.cells[i]?.join = some v) :
    (primitive w (.load t) [.ptr id (i * (t.width w / 8))]).run m = .ok (v, m) := by
  change ((do
    let (a, j) ← liftM (cell w m t id (i * (t.width w / 8)))
    let some v := a.cells[j]?.join | throw (.undefinedBehavior "uninitialized load")
    pure v : EvalM Value).run m) = _
  rw [cell_at allocated typed bytes valid]
  simp [StateT.run, liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.bind, bind, pure,
    Except.bind, Except.pure, StateT.pure, stored]

/-- Store through an address. The only modified cell is the one selected by that address. -/
theorem store_cell {w : SizeWidth} {t : NativeType} {m : Memory} {a : Allocation} {id i : Nat}
    (allocated : m[id]? = some a) (typed : t.sameStorage a.element = true)
    (bytes : 0 < t.width w / 8) (valid : i < a.cells.size) (writable : a.writable = true) (v : Value) :
    (primitive w (.store t) [.ptr id (i * (t.width w / 8)), v]).run m =
      .ok (.unit, m.set! id { a with cells := a.cells.set! i (some v) }) := by
  change ((do
    let mem ← get
    let (a, j) ← liftM (cell w mem t id (i * (t.width w / 8)))
    unless a.writable do throw (.undefinedBehavior "write to read-only allocation")
    set (mem.set! id { a with cells := a.cells.set! j (some v) })
    return .unit : EvalM Value).run m) = _
  have read : (getThe Memory : EvalM Memory) m = .ok (m, m) := rfl
  simp [StateT.run, get, read, cell_at allocated typed bytes valid, writable, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, StateT.bind, bind, pure, Except.bind, Except.pure,
    MonadStateOf.set, StateT.set, StateT.pure]

/-- Reading a cell at its byte offset recovers the corresponding input value. -/
theorem load_input (w : SizeWidth) (t : NativeType) (values : Array Value) (mem : Memory)
    {id i : Nat} {writable : Bool} (allocation : mem[id]? = some (.input t values writable))
    (hi : i < values.size) (bytes : 0 < t.width w / 8) :
    (primitive w (.load t) [.ptr id (i * (t.width w / 8))]).run mem = .ok (values[i], mem) := by
  apply load_cell allocation ((NativeType.sameStorage_iff ..).2 rfl) bytes
  · simpa [Allocation.input] using hi
  · simp [Allocation.input, Array.getElem?_eq_getElem hi]

abbrev Registers := Array (Option Value)

def lookup (regs : Registers) : Arg → Result Value
  | .var x => match regs[x.idx]?.join with
    | some v => .ok v
    | none => .error (.invalid "unbound variable")
  | .erased => throw (.invalid "erased native argument")

private abbrev writeParam (regs : Registers) (entry : Param × Value) : Result Registers :=
  if h : entry.1.x.idx < regs.size then .ok (regs.set entry.1.x.idx (some entry.2) h)
  else .error (.invalid "invalid parameter ID")

private def bindArgs (regs : Registers) (ps : Array Param) (args : Array Value) : Result Registers :=
  if ps.size == args.size then (ps.zip args).foldlM writeParam regs
  else .error (.invalid "arity mismatch")

private theorem bind_positions (entries : List (Param × Value)) (start : Nat) (regs : Registers)
    (numbered : ∀ i (hi : i < entries.length), entries[i].1.x.idx = start+i)
    (room : start+entries.length ≤ regs.size) :
    ∃ out, entries.foldlM writeParam regs = .ok out ∧ out.size = regs.size ∧
      (∀ i, i < start → out[i]? = regs[i]?) ∧
      (∀ i (hi : i < entries.length), out[start+i]? = some (some entries[i].2)) := by
  induction entries generalizing regs start with
  | nil => exact ⟨regs, rfl, rfl, fun _ _ => rfl, by simp⟩
  | cons e tail ih =>
    have id : e.1.x.idx = start := by
      have zero := numbered 0 (by simp)
      change e.1.x.idx = start+0 at zero
      exact zero
    have fit : start < regs.size := by simp at room; omega
    let updated := regs.set start (some e.2) fit
    have step : writeParam regs e = .ok updated := by simp [writeParam, id, fit, updated]
    have next (i : Nat) (hi : i < tail.length) : tail[i].1.x.idx = start+1+i := by
      have successor := numbered (i+1) (by simp [hi])
      change tail[i].1.x.idx = start+(i+1) at successor
      exact successor.trans (show start+(i+1) = start+1+i by omega)
    have space : start+1+tail.length ≤ updated.size := by simp [updated]; simp at room; omega
    obtain ⟨out, ran, size, outer, loaded⟩ := ih (start+1) updated next space
    refine ⟨out, by rw [List.foldlM_cons, step]; exact ran, by simpa [updated] using size, ?_, ?_⟩
    · intro i hi
      rw [outer i (by omega)]
      simp [updated, Nat.ne_of_gt hi]
    · intro i hi
      cases i with
      | zero => simp [outer start (Nat.lt_succ_self _), updated]
      | succ i => simpa [Nat.add_assoc, Nat.add_comm 1 i] using loaded i (by simpa using hi)

/-- State at an instruction boundary, including the active join points. -/
structure Frame where
  function : Function
  body : FnBody
  regs : Registers
  joins : Array (Option (Array Param × FnBody))
  /-- Caller-owned allocations survive a return. -/
  base : Nat

/-- Enter a declaration with its raw ABI arguments and the caller's heap boundary. -/
def enter (f : Function) (args : Array Value) (base : Nat) : Result Frame := do
  let .fdecl _ ps _ body info := f.decl | throw (.invalid "expected a kernel definition")
  let regs ← bindArgs (Array.replicate info.maxVar none) ps args
  return ⟨f, body, regs, Array.replicate info.maxJp none, base⟩

private def find (p : Program) (name : Lean.Name) : Result Function :=
  match p.find? (·.decl.name == name) with
  | some f => .ok f
  | none => .error (.invalid s!"unknown kernel {name}")

private def assign (frame : Frame) (x : VarId) (value : Value) : Result Frame := do
  if h : x.idx < frame.regs.size then
    return { frame with regs := frame.regs.set x.idx (some value) h }
  throw (.invalid "invalid variable ID")

private def literal (w : SizeWidth) (ty : IRType) (n : Nat) : Result Value :=
  if literalFits w ty n then .ok (.word n) else .error (.invalid "invalid integer literal")

abbrev Stack := List (VarId × Frame)

private def boolBranches : Array Lean.IR.Alt → Result (FnBody × FnBody)
  | ⟨[.ctor info no, .default yes]⟩ =>
    if info.cidx == 0 then .ok (no, yes) else .error (.invalid "expected Boolean alternatives")
  | _ => .error (.invalid "unsupported Lean IR statement")

/-- Each step executes one Lean IR statement, including a function call or a back edge. -/
def run (w : SizeWidth) (p : Program) :
    Nat → Frame → Stack → Memory → Result (Value × Memory)
  | 0, _, _, _ => .error .outOfFuel
  | fuel + 1, frame, stack, mem => do
    match frame.body with
    | .vdecl x ty e k =>
      let next := { frame with body := k }
      match e with
      | .lit (.num n) => run w p fuel (← assign next x (← literal w ty n)) stack mem
      | .fap name args =>
        let values ← args.mapM (lookup frame.regs)
        if let some i := primIndex? frame.function.decl.name name then
          let some op := frame.function.primitives[i]? | throw (.invalid "unknown primitive")
          let (value, mem) ← (primitive w op values.toList).run mem
          run w p fuel (← assign next x value) stack mem
        else
          let callee ← enter (← find p name) values mem.size
          run w p fuel callee ((x, next) :: stack) mem
      | _ => throw (.invalid "unsupported Lean IR expression")
    | .jdecl j ps target k =>
      if h : j.idx < frame.joins.size then
        let joins := frame.joins.set j.idx (some (ps, target)) h
        run w p fuel { frame with body := k, joins } stack mem
      else throw (.invalid "invalid join ID")
    | .jmp j args =>
      let some (ps, target) := frame.joins[j.idx]?.join | throw (.invalid "unbound join")
      let regs ← bindArgs frame.regs ps (← args.mapM (lookup frame.regs))
      run w p fuel { frame with body := target, regs } stack mem
    | .case _ x .uint8 alts =>
      let (no, yes) ← boolBranches alts
      let .word n ← lookup frame.regs (.var x) | throw (.invalid "expected a Boolean")
      run w p fuel { frame with body := if n == 0 then no else yes } stack mem
    | .ret a =>
      let result ← lookup frame.regs a
      let mem := mem.shrink frame.base
      match stack with
      | [] => return (result, mem)
      | (x, caller) :: more => run w p fuel (← assign caller x result) more mem
    | .unreachable => throw (.undefinedBehavior "reached unreachable")
    | _ => throw (.invalid "unsupported Lean IR statement")

/-- Continue after a successful primitive application. Its signature table, operands and
effect are independent proof obligations at a symbolic instruction boundary. -/
theorem run_primitive {w : SizeWidth} {p : Program} {fuel : Nat} {f : Frame}
    {stack : List (VarId × Frame)} {mem mem' : Memory} {x : VarId} {ty : IRType} {i : Nat}
    {args : Array Arg} {k : FnBody} {op : Prim} {values : Array Value} {v : Value}
    (instruction : f.body = .vdecl x ty (.fap (primName f.function.decl.name i) args) k)
    (operator : f.function.primitives[i]? = some op)
    (operands : args.mapM (lookup f.regs) = .ok values)
    (effect : (primitive w op values.toList).run mem = .ok (v, mem'))
    (bound : x.idx < f.regs.size) :
    run w p (fuel + 1) f stack mem =
      run w p fuel { f with body := k, regs := f.regs.set x.idx (some v) bound } stack mem' := by
  rw [run, instruction]
  simp [operands, primIndex?, primName, operator, effect, assign, bound, bind, Except.bind, pure, Except.pure]

/-- Bind an in-range numeric literal to its destination register. -/
theorem run_literal {w : SizeWidth} {p : Program} {fuel : Nat} {f : Frame}
    {stack : List (VarId × Frame)} {mem : Memory} {x : VarId} {ty : IRType} {n : Nat} {k : FnBody}
    (instruction : f.body = .vdecl x ty (.lit (.num n)) k)
    (fits : literalFits w ty n = true) (bound : x.idx < f.regs.size) :
    run w p (fuel + 1) f stack mem =
      run w p fuel { f with body := k, regs := f.regs.set x.idx (some (.word n)) bound } stack mem := by
  rw [run, instruction]
  simp [literal, fits, assign, bound, bind, Except.bind, pure, Except.pure]

/-- Take the zero or nonzero edge of a Boolean case. -/
theorem run_case {w : SizeWidth} {p : Program} {fuel : Nat} {f : Frame}
    {stack : List (VarId × Frame)} {mem : Memory} {name : Lean.Name} {x : VarId}
    {info : Lean.IR.CtorInfo} {no yes : FnBody} {n : Nat}
    (instruction : f.body = .case name x .uint8 #[.ctor info no, .default yes])
    (tag : info.cidx = 0) (test : lookup f.regs (.var x) = .ok (.word n)) :
    run w p (fuel + 1) f stack mem =
      run w p fuel { f with body := if n == 0 then no else yes } stack mem := by
  have branches : boolBranches #[.ctor info no, .default yes] = .ok (no, yes) := by
    change (if info.cidx == 0 then _ else _) = _
    simp [tag]
  rw [run, instruction]
  simp [branches, test, bind, Except.bind]

/-- Installing a join point preserves the registers and heap. -/
theorem run_join {w : SizeWidth} {p : Program} {fuel : Nat} {f : Frame} {stack : Stack}
    {mem : Memory} {j : Lean.IR.JoinPointId} {params : Array Param} {target k : FnBody}
    (instruction : f.body = .jdecl j params target k) (room : j.idx < f.joins.size) :
    run w p (fuel + 1) f stack mem = run w p fuel
      { f with body := k, joins := f.joins.set j.idx (some (params, target)) room } stack mem := by
  rw [run, instruction]
  simp [room]

/-- A jump to a parameterless join transfers control without changing the registers. -/
theorem run_jump_empty {w : SizeWidth} {p : Program} {fuel : Nat} {f : Frame} {stack : Stack}
    {mem : Memory} {j : Lean.IR.JoinPointId} {target : FnBody} (instruction : f.body = .jmp j #[])
    (bound : f.joins[j.idx]?.join = some (#[], target)) :
    run w p (fuel + 1) f stack mem = run w p fuel { f with body := target } stack mem := by
  have args : (#[] : Array Arg).mapM (lookup f.regs) = .ok #[] := by rfl'
  have registers : bindArgs f.regs #[] #[] = .ok f.regs := by rfl'
  rw [run, instruction]
  simp [bound, args, registers, bind, Except.bind]

/-- A unary join copies the incoming operand into its parameter. Choice expressions and
counted-loop headers both use this instruction. The source register is read before the write. -/
theorem run_jump_value {w : SizeWidth} {p : Program} {fuel : Nat} {f : Frame} {stack : Stack}
    {mem : Memory} {j : Lean.IR.JoinPointId} {target : FnBody} {a : Arg} {v : Value} {param : Param}
    (instruction : f.body = .jmp j #[a]) (bound : f.joins[j.idx]?.join = some (#[param], target))
    (read : lookup f.regs a = .ok v) (room : param.x.idx < f.regs.size) :
    run w p (fuel+1) f stack mem =
      run w p fuel { f with body := target, regs := f.regs.set param.x.idx (some v) room } stack mem := by
  have args : #[a].mapM (lookup f.regs) = .ok #[v] := by
    change [a].toArray.mapM (lookup f.regs) = _
    simp [read, bind, Except.bind, pure, Except.pure]
    rfl
  have regs : bindArgs f.regs #[param] #[v] = .ok (f.regs.set param.x.idx (some v) room) := by
    simp [bindArgs, writeParam, room, bind, Except.bind, pure, Except.pure]
  rw [run, instruction]
  simp [bound, args, regs, bind, Except.bind]

/-- The abort emitted by a failed Cde bounds check is a terminal IR fault. -/
theorem run_abort {w : SizeWidth} {p : Program} {fuel : Nat} {f : Frame} {stack : Stack} {mem : Memory}
    {x : VarId} {i : Nat} {k : FnBody}
    (instruction : f.body = .vdecl x .void (.fap (primName f.function.decl.name i) #[]) k)
    (operator : f.function.primitives[i]? = some .abort) :
    run w p (fuel + 1) f stack mem = .error .aborted := by
  rw [run, instruction]
  simp [primIndex?, primName, operator, bind, Except.bind]
  rfl

def fits (w : SizeWidth) (t : NativeType) (v : Value) : Bool :=
  match t, v with
  | .ptr, .ptr .. | .unit, .unit => true
  | .ptr, _ | .unit, _ => false
  | _, .word n => n < 2 ^ (t.width w)
  | _, _ => false

/-- Evaluate a named declaration on raw ABI arguments. The returned memory contains the
caller's allocations, including writes through aliases. Exhausting fuel bounds the observation. -/
def execute (p : Program) (name : Lean.Name) (args : Array Value) (fuel : Nat)
    (memory : Memory := #[]) (w := SizeWidth.host) : Result (Value × Memory) := do
  let f ← find p name
  if (f.signature.args.zip args).all (fun (t, v) => fits w t v) then
    run w p fuel (← enter f args memory.size) [] memory
  else throw (.invalid "argument does not fit its native type")

private def ExtendsRun {α : Type} (earlier later : Result α) : Prop :=
  earlier = .error .outOfFuel ∨ earlier = later

private theorem extendsRun_bind {α β : Type} {a : Result α} {f g : α → Result β}
    (next : ∀ x, ExtendsRun (f x) (g x)) : ExtendsRun (a >>= f) (a >>= g) := by
  cases a with
  | error _ => exact Or.inr rfl
  | ok x => exact next x

private theorem run_extends (w : SizeWidth) (p : Program) (fuel spare : Nat)
    (f : Frame) (stack : Stack) (m : Memory) :
    ExtendsRun (run w p fuel f stack m) (run w p (spare + fuel) f stack m) := by
  induction fuel generalizing f stack m with
  | zero => exact Or.inl rfl
  | succ fuel ih =>
    change ExtendsRun (run w p (fuel + 1) f stack m) (run w p ((spare + fuel) + 1) f stack m)
    conv => arg 1; rw [run]
    conv => arg 2; rw [run]
    repeat' first
      | exact Or.inr rfl
      | exact ih _ _ _
      | apply extendsRun_bind
      | intro _
      | split

/-- If the machine exhausts a budget at an instruction boundary, every smaller budget
at that same boundary also runs out. -/
theorem run_outOfFuel_of_le {w : SizeWidth} {p : Program} {fuel bound : Nat}
    {f : Frame} {stack : Stack} {m : Memory} (le : fuel ≤ bound)
    (exhausted : run w p bound f stack m = .error .outOfFuel) :
    run w p fuel f stack m = .error .outOfFuel := by
  have extended := run_extends w p fuel (bound - fuel) f stack m
  rw [Nat.sub_add_cancel le, exhausted] at extended
  exact extended.elim id id

/-- Once a program returns a value or a program fault, additional machine steps preserve the
entire observation, including the returned memory. This also covers calls and back edges. -/
theorem execute_add_fuel {p : Program} {name : Lean.Name} {args : Array Value} {fuel : Nat}
    {m : Memory} {w : SizeWidth} {out : Result (Value × Memory)}
    (ran : execute p name args fuel m w = out) (finished : out ≠ .error .outOfFuel) (spare : Nat) :
    execute p name args (spare + fuel) m w = out := by
  have extended : ExtendsRun (execute p name args fuel m w) (execute p name args (spare + fuel) m w) := by
    unfold execute
    apply extendsRun_bind
    intro f
    split
    · apply extendsRun_bind
      intro frame
      exact run_extends w p fuel spare frame [] m
    · exact Or.inr rfl
  rcases extended with exhausted | same
  · exact (finished (ran.symm.trans exhausted)).elim
  · exact same.symm.trans ran

/-- Two terminating executions from the same inputs have a unique result at any fuel budgets. -/
theorem execute_ok_unique {p : Program} {name : Lean.Name} {args : Array Value} {first second : Nat}
    {m : Memory} {w : SizeWidth} {a b : Value × Memory}
    (left : execute p name args first m w = .ok a) (right : execute p name args second m w = .ok b) :
    a = b := by
  have h₁ := execute_add_fuel left (by simp) second
  have h₂ := execute_add_fuel right (by simp) first
  rw [Nat.add_comm second first] at h₁
  exact Except.ok.inj (h₁.symm.trans h₂)

/-- The actual ABI entry binds any number of consecutive native SSA formals in order.
This includes both formals of each array argument. All remaining registers and joins have room
for the declaration's instructions. -/
theorem enter_parameters {name : Lean.Name} {f : Function} {body : FnBody} {ps : Array Param}
    {info : Lean.IR.DeclInfo} {result : IRType} {args : Array Value}
    (decl : f.decl = .fdecl name ps result body info)
    (arity : ps.size = args.size) (numbered : ∀ i (hi : i < ps.size), ps[i].x.idx = i)
    (room : args.size ≤ info.maxVar) (base : Nat) : ∃ regs : Registers, regs.size = info.maxVar ∧
      (∀ i (hi : i < args.size), regs[i]? = some (some args[i])) ∧
      enter f args base = .ok ⟨f, body, regs, Array.replicate info.maxJp none, base⟩ := by
  let entries := (ps.zip args).toList
  have count : entries.length = args.size := by simp [entries, arity]
  have ids (i : Nat) (hi : i < entries.length) : entries[i].1.x.idx = 0+i := by
    simpa [entries] using numbered i (by omega)
  obtain ⟨regs, initialized, size, _, values⟩ := bind_positions entries 0 (Array.replicate info.maxVar none) ids (by simp [count, room])
  have bound : bindArgs (Array.replicate info.maxVar none) ps args = .ok regs := by
    change (ps.zip args).toList.foldlM writeParam _ = _ at initialized
    rw [Array.foldlM_toList] at initialized
    simpa only [bindArgs, beq_iff_eq.mpr arity, ite_true] using initialized
  refine ⟨regs, by simpa using size, ?_, ?_⟩
  · intro i hi
    simpa [entries] using values i (by omega)
  · simp only [enter, decl, bound, bind, Except.bind, pure, Except.pure]

theorem execute_parameters {p : Program} {name : Lean.Name} {f : Function} {body : FnBody} {ps : Array Param}
    {info : Lean.IR.DeclInfo} {result : IRType} {args : Array Value} {w : SizeWidth}
    (found : p.find? (·.decl.name == name) = some f) (decl : f.decl = .fdecl name ps result body info)
    (arity : ps.size = args.size) (numbered : ∀ i (hi : i < ps.size), ps[i].x.idx = i)
    (room : args.size ≤ info.maxVar) (valid : (f.signature.args.zip args).all (fun (t, v) => fits w t v) = true)
    (mem : Memory) : ∃ regs : Registers, regs.size = info.maxVar ∧
      (∀ i (hi : i < args.size), regs[i]? = some (some args[i])) ∧ ∀ fuel,
      execute p name args fuel mem w = run w p fuel ⟨f, body, regs, Array.replicate info.maxJp none, mem.size⟩ [] mem := by
  obtain ⟨regs, size, values, entered⟩ := enter_parameters decl arity numbered room mem.size
  exact ⟨regs, size, values, fun _ => by
    simp only [execute, find, found, bind, Except.bind, valid, ite_true, entered]⟩

/-- Enter a scalar function with the argument in SSA variable zero. The result type and
the caller's heap are independent of the argument type. -/
theorem execute_unary_scalar {p : Program} {name : Lean.Name} {f : Function} {body : FnBody}
    {info : Lean.IR.DeclInfo} {k : Cde.Scalar} {result : IRType} {bits : Nat}
    (found : p.find? (·.decl.name == name) = some f)
    (decl : f.decl = .fdecl name #[⟨⟨0⟩, false, (NativeType.scalar k).ir⟩] result body info)
    (signature : f.signature.args = #[.scalar k]) (room : 0 < info.maxVar)
    (width : bits < 2 ^ k.width) (fuel : Nat) (w : SizeWidth) (mem : Memory) :
    execute p name #[.word bits] fuel mem w =
      run w p fuel ⟨f, body, (Array.replicate info.maxVar none).set! 0 (some (.word bits)),
        Array.replicate info.maxJp none, mem.size⟩ [] mem := by
  have valid : fits w (.scalar k) (.word bits) = true := decide_eq_true width
  have bound : bindArgs (Array.replicate info.maxVar none)
      #[⟨⟨0⟩, false, (NativeType.scalar k).ir⟩] #[.word bits] =
      .ok ((Array.replicate info.maxVar none).set! 0 (some (.word bits))) := by
    unfold bindArgs
    simp [writeParam, room, Array.set!, Array.setIfInBounds, bind, Except.bind, pure, Except.pure]
  simp [execute, find, found, signature, valid, enter, decl, bound, bind, Except.bind, pure, Except.pure]

/-- Entry state for a unary word kernel whose argument is SSA variable zero. -/
theorem execute_unary_word {p : Program} {name : Lean.Name} {f : Function} {body : FnBody} {info : Lean.IR.DeclInfo}
    (found : p.find? (·.decl.name == name) = some f)
    (decl : f.decl = .fdecl name #[⟨⟨0⟩, false, .uint64⟩] .uint64 body info)
    (signature : f.signature.args = #[.scalar .u64]) (room : 0 < info.maxVar)
    (x : UInt64) (fuel : Nat) (w : SizeWidth) :
    execute p name #[.word x.toNat] fuel #[] w =
      run w p fuel ⟨f, body, (Array.replicate info.maxVar none).set! 0 (some (.word x.toNat)),
        Array.replicate info.maxJp none, 0⟩ [] #[] :=
  execute_unary_scalar (k := .u64) found decl signature room x.toNat_lt_size fuel w #[]

theorem run_return {w : SizeWidth} {p : Program} {f : Frame} {a : Arg} {v : Value} (m : Memory) (fuel : Nat)
    (read : lookup f.regs a = .ok v) :
    run w p (fuel + 1) {f with body := .ret a} [] m = .ok (v, m.shrink f.base) := by
  rw [run]
  simp [read, bind, Except.bind, pure, Except.pure]

/-- A named application suspends the caller at its continuation and enters the resolved
declaration with the existing heap. -/
theorem run_call {w : SizeWidth} {p : Program} {f callee : Frame} {stack : Stack} {m : Memory}
    {dst : VarId} {ty : IRType} {name : Lean.Name} {args : Array Arg} {k : FnBody}
    {values : Array Value} {fn : Function} (pc : f.body = .vdecl dst ty (.fap name args) k)
    (named : primIndex? f.function.decl.name name = none)
    (read : args.mapM (lookup f.regs) = .ok values)
    (found : p.find? (·.decl.name == name) = some fn)
    (entered : enter fn values m.size = .ok callee) (fuel : Nat) :
    run w p (fuel+1) f stack m =
      run w p fuel callee ((dst, {f with body := k}) :: stack) m := by
  rw [run, pc]
  simp [read, named, find, found, entered, bind, Except.bind]

/-- Returning to another procedure restores the caller's registers, writes the result at
the call destination, and discards the callee's local allocations. -/
theorem run_return_to {w : SizeWidth} {p : Program} {f caller : Frame} {stack : Stack}
    {dst : VarId} {m : Memory} {a : Arg} {v : Value} (pc : f.body = .ret a)
    (read : lookup f.regs a = .ok v) (room : dst.idx < caller.regs.size) (fuel : Nat) :
    run w p (fuel+1) f ((dst, caller) :: stack) m =
      run w p fuel {caller with regs := caller.regs.set dst.idx (some v) room} stack (m.shrink f.base) := by
  rw [run, pc]
  simp [read, assign, room, bind, Except.bind, pure, Except.pure]

theorem execute_of_enter {w : SizeWidth} {p : Program} {name : Lean.Name} {f : Function}
    {args : Array Value} {m : Memory} {frame : Frame} (found : p.find? (·.decl.name == name) = some f)
    (valid : (f.signature.args.zip args).all (fun (t, v) => fits w t v) = true)
    (entered : enter f args m.size = .ok frame) (fuel : Nat) :
    execute p name args fuel m w = run w p fuel frame [] m := by
  simp only [execute, find, found, bind, Except.bind, valid, ite_true, entered]

end LeanGen.LLVM.Eval

namespace LeanGen.LLVM
open Lean.IR (Param IRType FnBody Arg)

private theorem lower_name (w : SizeWidth) (f : Function) : (f.lower w).decl.name = f.decl.name := by
  cases f with | mk d sig prims calls => cases d <;> rfl

private theorem lower_signature (w : SizeWidth) (f : Function) : (f.lower w).signature = f.signature := by
  cases f with | mk d sig prims calls => cases d <;> rfl

private theorem lower_primitives (w : SizeWidth) (f : Function) : (f.lower w).primitives = f.primitives := by
  cases f with | mk d sig prims calls => cases d <;> rfl

private theorem lower_literal (w : SizeWidth) (t : IRType) (n : Nat) :
    Eval.literal w (w.lowerType t) n = Eval.literal w t n := by
  cases t <;> cases w <;> rfl

namespace Eval

private def lowerJoin (w : SizeWidth) (j : Array Param × FnBody) : Array Param × FnBody :=
  (j.1.map w.lowerParam, w.lowerBody j.2)

private def lowerFrame (w : SizeWidth) (f : Frame) : Frame :=
  { f with function := f.function.lower w, body := w.lowerBody f.body,
           joins := f.joins.map (Option.map (lowerJoin w)) }

private def lowerStack (w : SizeWidth) (s : Stack) : Stack := s.map (Prod.map id (lowerFrame w))

private theorem bind_lower (w : SizeWidth) (regs : Registers) (ps : Array Param) (args : Array Value) :
    bindArgs regs (ps.map w.lowerParam) args = bindArgs regs ps args := by
  simp only [bindArgs, Array.size_map, Array.zip_map_left, Array.foldlM_map, Array.size_zip]
  rfl

private theorem enter_lower (w : SizeWidth) (f : Function) (args : Array Value) (base : Nat) :
    enter (f.lower w) args base = (enter f args base).map (lowerFrame w) := by
  cases f with | mk d sig ps cs =>
    cases d with
    | extern => rfl
    | fdecl n xs rt b info =>
      simp only [enter, Function.lower, bind_lower]
      cases bindArgs (Array.replicate info.maxVar none) xs args <;>
        simp [lowerFrame, Function.lower, bind, Except.bind, pure, Except.pure, Except.map]

private theorem find_lower (w : SizeWidth) (p : Program) (n : Lean.Name) :
    find (p.lower w) n = (find p n).map (·.lower w) := by
  simp only [find, Program.lower, Array.find?_map, Function.comp_def, lower_name]
  cases p.find? (·.decl.name == n) <;> rfl

private theorem assign_lower (w : SizeWidth) (f : Frame) (x : Lean.IR.VarId) (v : Value) :
    assign (lowerFrame w f) x v = (assign f x v).map (lowerFrame w) := by
  by_cases h : x.idx < f.regs.size <;> simp [assign, lowerFrame, h, Except.map, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

private theorem map_bind_lower {α β γ : Type} (m : Result α) (f : α → β) (g : β → Result γ) :
    (m.map f >>= g) = (m >>= fun a => g (f a)) := by cases m <;> rfl

private theorem lower_run (w : SizeWidth) (p : Program) (fuel : Nat) (f : Frame)
    (stack : Stack) (mem : Memory) :
    run w (p.lower w) fuel (lowerFrame w f) (lowerStack w stack) mem = run w p fuel f stack mem := by
  induction fuel generalizing f stack mem with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨fn, b, regs, js, base⟩ := f
    rw [run, run]
    cases b with
    | vdecl x ty e k =>
      simp only [lowerFrame, SizeWidth.lowerBody, lower_name, lower_primitives]
      let next : Frame := ⟨fn, k, regs, js, base⟩
      have cont (v : Value) (m : Memory) :
          (assign (lowerFrame w next) x v >>= fun f => run w (p.lower w) fuel f (lowerStack w stack) m) =
          (assign next x v >>= fun f => run w p fuel f stack m) := by
        rw [assign_lower, map_bind_lower]
        cases assign next x v <;> first | rfl | exact ih _ _ _
      cases e <;> try rfl
      case lit l =>
        cases l <;> try rfl
        simp only [lower_literal]
        cases literal w ty _ <;> first | rfl | exact cont _ _
      case fap name args =>
        simp only [bind, Except.bind]
        cases args.mapM (lookup regs) with
        | error => rfl
        | ok vals =>
          dsimp only
          cases primIndex? fn.decl.name name with
          | some i =>
            dsimp only
            cases fn.primitives[i]? with
            | none => rfl
            | some op =>
              dsimp only
              cases (primitive w op vals.toList).run mem with
              | error => rfl
              | ok pair => rcases pair with ⟨v,m⟩; exact cont v m
          | none =>
            rw [find_lower]
            cases find p name with
            | error => rfl
            | ok callee =>
              simp only [Except.map]
              rw [enter_lower]
              cases enter callee vals mem.size with
              | error => rfl
              | ok frame => exact ih frame ((x,next) :: stack) mem
    | jdecl j ps target k =>
      simp only [lowerFrame, SizeWidth.lowerBody, Array.size_map]
      split
      · have step := ih ⟨fn, k, regs, js.set j.idx (some (ps,target)) (by assumption), base⟩ stack mem
        simp only [lowerFrame] at step
        rw [Array.map_set] at step
        exact step
      · rfl
    | jmp j args =>
      simp only [lowerFrame, SizeWidth.lowerBody, Array.getElem?_map]
      cases js[j.idx]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some val =>
          rcases val with ⟨ps, b⟩
          simp only [Option.map_some, Option.join_some, lowerJoin, bind_lower, bind, Except.bind]
          cases args.mapM (lookup regs) with
          | error => rfl
          | ok vals =>
            dsimp only
            cases bindArgs regs ps vals with
            | error => rfl
            | ok regs' => exact ih ⟨fn,b,regs',js,base⟩ stack mem
    | ret a =>
      simp only [lowerFrame, SizeWidth.lowerBody]
      cases lookup regs a with
      | error => rfl
      | ok v =>
        cases stack with
        | nil => rfl
        | cons s rest =>
          rcases s with ⟨x, caller⟩
          simp only [lowerStack, List.map_cons, Prod.map, id_eq, assign_lower, bind, Except.bind]
          cases assign caller x v <;> first | rfl | exact ih _ rest _
    | «case» tid x t alts =>
      cases t <;> try solve | simp only [lowerFrame, SizeWidth.lowerBody]
      case uint8 =>
        rcases alts with ⟨alts⟩
        match alts with
        | [.ctor info no, .default yes] =>
          simp only [lowerFrame, SizeWidth.lowerBody, boolBranches]
          by_cases tag : info.cidx == 0 <;> simp only [tag, ↓reduceIte, Bool.false_eq_true, bind, Except.bind]
          cases lookup regs (.var x) with
          | error => rfl
          | ok value =>
            cases value with
            | word n =>
              by_cases z : n == 0 <;> simp only [z, ↓reduceIte, Bool.false_eq_true] <;> exact ih ⟨_,_,_,_,_⟩ _ _
            | _ => rfl
        | [] | [_] | _ :: _ :: _ :: _ | [.default _, _] | [.ctor .., .ctor ..] =>
          simp only [lowerFrame, SizeWidth.lowerBody, boolBranches, bind, Except.bind]
    | _ => simp only [lowerFrame, SizeWidth.lowerBody]

/-- The declarations passed to Lean's LLVM function-body emitter have the same execution
as the compiled kernel for every input, initial heap, target width and step budget. -/
theorem execute_lower (p : Program) (w : SizeWidth) (name : Lean.Name) (args : Array Value)
    (fuel : Nat) (mem : Memory) :
    execute (p.lower w) name args fuel mem w = execute p name args fuel mem w := by
  unfold execute
  rw [find_lower, map_bind_lower]
  cases find p name with
  | error => rfl
  | ok f =>
    simp only [lower_signature, bind, Except.bind]
    split
    · rw [enter_lower]
      cases enter f args mem.size <;> first | rfl | exact lower_run w p fuel _ [] mem
    · rfl

end Eval
end LeanGen.LLVM
