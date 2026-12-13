module

public import Kraken.X64.PrintATT
public import Kraken.X64.Semantics
public import LeanGen.Kraken.X64.Plan

/-! System V AMD64 lowering for Kraken. Scratch values and the adapter's payload
live in saved registers. All kernel slots stay at fixed offsets from rsp, including
when a callee receives its last two arguments on the stack. -/

set_option autoImplicit false

namespace LeanGen.X64

@[expose] public def Word.reg : Word → Reg64
  | .arg0 => .rdi | .arg1 => .rsi | .arg2 => .rdx | .arg3 => .rcx
  | .arg4 => .r8 | .arg5 => .r9 | .arg6 => .r10 | .arg7 => .r11
  | .lhs => .rax | .rhs => .r12 | .tmp => .r13
  | .selector => .r14 | .payload => .r15 | .stack => .rsp

@[expose] public def Size.width : Size → Width
  | .byte => .W8 | .half => .W16 | .word => .W32 | .double => .W64

@[expose] public def Comparison.code : Comparison → CondCode
  | .eq => .z | .below => .c | .above => .a | .atMost => .be | .lt => .l | .gt => .g

@[expose] public def op (o : Operation .W64) : Directive := .instr (.regular .W64 .W64 o)
@[expose] public def reg (r : Word) : Reg .W64 := .low r.reg .W64
@[expose] public def mem (base : Word) (off : Nat) : AddrExpr :=
  ⟨some (.reg base.reg), none, .int64 (.ofNat off)⟩

@[expose] public def rel (name : String) : RelRegOrMem :=
  .rel (.sub (.label name) .after_current_instruction)

-- After the return address and five pushes, rsp is 16-byte aligned.
private def enter (arity : Nat) : Program :=
  [op (.push (.reg .rbp)), op (.mov (.reg .rbp) (.reg .rsp)),
   op (.push (.reg .r12)), op (.push (.reg .r13)),
   op (.push (.reg .r14)), op (.push (.reg .r15))] ++
  (if arity ≥ 7 then
    [op (.mov (.reg .r10) (.mem ⟨some (.reg .rbp), none, .int64 16⟩))] else []) ++
  (if arity ≥ 8 then
    [op (.mov (.reg .r11) (.mem ⟨some (.reg .rbp), none, .int64 24⟩))] else [])

private def leave : Program :=
  [op (.lea .rsp ⟨some (.reg .rbp), none, .int64 (-32)⟩),
   op (.pop (.reg .r15)), op (.pop (.reg .r14)), op (.pop (.reg .r13)),
   op (.pop (.reg .r12)), op (.pop (.reg .rbp))]

@[expose] public def call (name : String) (arity : Nat) : Program :=
  let invoke := op (.call (rel name))
  let result := op (.mov (.reg .rdi) (.reg .rax))
  if arity ≤ 6 then [invoke, result]
  else
    -- Reserve a padding word above argument seven when there is no eighth argument.
    let high : Operand .W64 := if arity == 8 then .reg .r11 else .imm (.int64 0)
    [op (.push high), op (.push (.reg .r10)), invoke,
     op (.add (.reg .rsp) (.imm (.int64 16))), result]

/-- x86 division traps on zero and on signed minimum divided by -1.
Return zero for a zero divisor, keep the dividend for remainder by zero,
and implement division by -1 with wrapping negation. The saved register r13
preserves argument three without an extra stack slot. -/
@[expose] public def divide (id : Nat) (signed remainder : Bool) : Program :=
  let done := s!".L_lean_gen_div_{id}_done"
  let run := s!".L_lean_gen_div_{id}_run"
  let nonzero := s!".L_lean_gen_div_{id}_nonzero"
  let test := op (.test (.reg .r12) (.reg .r12))
  let guardZero := if remainder then [test, op (.jcc .z done)] else
    [test, op (.jcc .nz nonzero), op (.xor (.reg .rax) (.reg .rax)),
     op (.jmp (rel done)), .label nonzero]
  let div := if signed then
    [op (.cmp (.reg .r12) (.imm (.int64 (-1)))), op (.jcc .nz run),
     (if remainder then op (.xor (.reg .rax) (.reg .rax)) else op (.neg (.reg .rax))),
     op (.jmp (rel done)), .label run,
     op (.mov (.reg .r13) (.reg .rdx)), op (.mov (.reg .rdx) (.reg .rax)),
     op (.sar (.reg .rdx) (.imm8 (.int64 63))), op (.idiv (.reg .r12))]
    else [op (.mov (.reg .r13) (.reg .rdx)), op (.xor (.reg .rdx) (.reg .rdx)), op (.div (.reg .r12))]
  guardZero ++ div ++
    (if remainder then [op (.mov (.reg .rax) (.reg .rdx))] else []) ++
    [op (.mov (.reg .rdx) (.reg .r13)), .label done]

-- A write to a 32-bit register clears the high half of its 64-bit register.
@[expose] public def widen (dst : Word) (w : Width) (signed : Bool) (x : RegOrMem w) : Directive :=
  if signed then op (.movsx (.reg (reg dst)) x)
  else match w, x with
    | .W32, x => .instr (.regular .W64 .W32 (.mov (.reg (.low dst.reg .W32)) (.regOrMem x)))
    | .W64, x => op (.mov (.reg (reg dst)) (.regOrMem x))
    | _, x => op (.movzx (.reg (reg dst)) x)

-- Variable shifts take the count in CL. Preserve the fourth System V argument.
@[expose] public def shift (inst : Operation .W64) : Program :=
  [op (.mov (.reg .r13) (.reg .rcx)), op (.mov (.reg .rcx) (.reg .r12)),
   op inst, op (.mov (.reg .rcx) (.reg .r13))]

/-- The index makes labels in division sequences unique across a whole module. -/
public def lowerStep (id : Nat) : Step → Program
  | .label name => [.label name]
  | .enter arity => enter arity
  | .leave => leave
  | .ret => [op (.mov (.reg .rax) (.reg .rdi)), op .ret]
  | .call name arity => call name arity
  | .jump name => [op (.jmp (rel name))]
  | .branchZero r zero name =>
    [op (.test (.reg (reg r)) (.reg (reg r))), op (.jcc (if zero then .z else .nz) name)]
  | .branchAtLeast name =>
    [op (.cmp (.reg .rax) (.reg .r12)), op (.jcc .nc name)]
  | .compare cond =>
    [op (.cmp (.reg .rax) (.reg .r12)),
     .instr (.regular .W64 .W8 (.setcc cond.code (.reg .al))),
     op (.movzx (.reg .rax) (.reg .al))]
  | .literal dst bits => [op (.mov (.reg (reg dst)) (.imm (.int64 (.ofNat bits))))]
  | .extend dst size signed => [widen dst size.width signed (.reg (.low dst.reg size.width))]
  | .load size dst base off => [widen dst size.width false (.mem (mem base off))]
  | .store size src base off =>
    [.instr (.regular .W64 size.width
      (.mov (.mem (mem base off)) (.reg (.low src.reg size.width))))]
  | .offset dst base bytes =>
    [op (.lea (reg dst) ⟨some (.reg base.reg), none, .int64 (.ofInt bytes)⟩)]
  | .index dst base idx scale =>
    [op (.lea (reg dst) ⟨some (.reg base.reg), some ⟨idx.reg, scale.width⟩, .int64 0⟩)]
  | .addImm sub word32 n =>
    let w := if word32 then Width.W32 else Width.W64
    let dst : Dst w := .reg (.low .rax w)
    let src := Operand.imm (w := w) (.int64 (.ofNat n))
    [.instr (.regular .W64 w (if sub then .sub dst src else .add dst src))]
  | .add32 => [.instr (.regular .W64 .W32 (.add (.reg .eax) (.reg .r12d)))]
  | .sub32 => [.instr (.regular .W64 .W32 (.sub (.reg .eax) (.reg .r12d)))]
  | .mul32 => [.instr (.regular .W64 .W32 (.imul none (.reg .eax) (.reg .r12d)))]
  | .and32 => [.instr (.regular .W64 .W32 (.and (.reg .eax) (.reg .r12d)))]
  | .or32 => [.instr (.regular .W64 .W32 (.or (.reg .eax) (.reg .r12d)))]
  | .xor32 => [.instr (.regular .W64 .W32 (.xor (.reg .eax) (.reg .r12d)))]
  | .sub dst src => [op (.sub (.reg (reg dst)) (.reg (reg src)))]
  | .mul dst src => [op (.imul none (.reg (reg dst)) (.reg (reg src)))]
  | .bitAnd => [op (.and (.reg .rax) (.reg .r12))]
  | .bitOr => [op (.or (.reg .rax) (.reg .r12))]
  | .bitXor => [op (.xor (.reg .rax) (.reg .r12))]
  | .shl => shift (.shl (.reg .rax) .cl)
  | .shr => shift (.shr (.reg .rax) .cl)
  | .sar => shift (.sar (.reg .rax) .cl)
  | .udiv => divide id false false
  | .sdiv => divide id true false
  | .urem => divide id false true
  | .srem => divide id true true

/-- Produce the same typed Kraken program for semantic execution and printing. -/
public def lower (plan : Plan) : Program :=
  (plan.mapIdx lowerStep).toList.flatten

end LeanGen.X64
