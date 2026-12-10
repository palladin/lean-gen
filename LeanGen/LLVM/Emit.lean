import LeanGen.LLVM.IR

/-! Serialize the native fragment of Lean IR as LLVM assembly. Join parameters become phi
nodes with one incoming value per predecessor. All kernel effects remain in their own blocks. -/
set_option autoImplicit false

namespace LeanGen.LLVM
open Lean.IR (Arg VarId Param FnBody IRType)

private def irType (w : SizeWidth) : IRType → Except String String
  | .uint8 => pure "i8" | .uint16 => pure "i16" | .uint32 => pure "i32" | .uint64 => pure "i64"
  | .usize => pure s!"i{w.bits}" | .float32 => pure "float" | .float => pure "double"
  | .object => pure "ptr" | .void => pure "void"
  | ty => throw s!"Unsupported native Lean IR type {repr ty}"

private def ty (w : SizeWidth) (t : NativeType) := irType w t.ir

/-- The native size width and target triple used for the module's ABI. -/
structure Target where
  width : SizeWidth
  triple : String

def Target.host : Target := ⟨SizeWidth.host, System.Platform.target⟩

private def extension (target : Target) : NativeType → String
  | .scalar (.int k) => Id.run do
    let arch := (target.triple.splitOn "-").head!
    let arm64 := arch.startsWith "aarch64" || arch.startsWith "arm64"
    let windows := target.triple.contains "windows" || target.triple.contains "mingw"
    if (arm64 && !target.triple.contains "apple") || (arch == "x86_64" && windows) then return ""
    if arch == "riscv64" && k.width == 32 then return "signext "
    let wide := arch.startsWith "powerpc64" || arch == "s390x"
    if k.width < 32 || (wide && k.width == 32) then
      return if k.isSigned then "signext " else "zeroext "
    return ""
  | _ => ""

private def argument (target : Target) (t : NativeType) (v : String) : Except String String := do
  return s!"{← ty target.width t} {extension target t}{v}"

private def var (x : VarId) := s!"%v{x.idx}"
private def arg : Arg → Except String String
  | .var x => pure (var x)
  | .erased => throw "Erased argument in native kernel"

private def binaryName : Binary → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .udiv => "udiv" | .sdiv => "sdiv"
  | .urem => "urem" | .and => "and" | .or => "or" | .fadd => "fadd" | .fsub => "fsub"
  | .fmul => "fmul" | .fdiv => "fdiv"

private def cmpName : Compare → String
  | .eq => "icmp eq" | .ult => "icmp ult" | .ule => "icmp ule" | .ugt => "icmp ugt"
  | .slt => "icmp slt" | .sgt => "icmp sgt" | .oeq => "fcmp oeq" | .olt => "fcmp olt"
  | .ogt => "fcmp ogt"

private def isFloat : NativeType → Bool
  | .scalar .f32 | .scalar .f64 => true
  | _ => false

private def isSigned : NativeType → Bool
  | .scalar (.int k) => k.isSigned
  | _ => false

private def saturatingName (signed : Bool) (outBits inBits : Nat) :=
  s!"llvm.fpto{if signed then "si" else "ui"}.sat.i{outBits}.f{inBits}"

private def conversion (w : SizeWidth) (src dst : NativeType) (x : String) : Except String String := do
  let a ← ty w src
  let b ← ty w dst
  if a == b then return s!"select i1 true, {a} {x}, {a} {x}"
  if isFloat src && !isFloat dst then
    let name := saturatingName (isSigned dst) (dst.width w) (src.width w)
    return s!"call {b} @{name}({a} {x})"
  let op := if isFloat src then (if src.width w < dst.width w then "fpext" else "fptrunc")
    else if isFloat dst then (if isSigned src then "sitofp" else "uitofp")
    else if dst.width w < src.width w then "trunc" else if isSigned src then "sext" else "zext"
  return s!"{op} {a} {x} to {b}"

private def primitive (w : SizeWidth) (out : String) (op : Prim) (args : List String) :
    Except String String := do
  match op, args with
  | .binary op t, [a, b] => return s!"{out} = {binaryName op} {← ty w t} {a}, {b}"
  | .cmp op t, [a, b] => return s!"{out}.test = {cmpName op} {← ty w t} {a}, {b}\n  {out} = zext i1 {out}.test to i8"
  | .convert src dst, [x] => return s!"{out} = {← conversion w src dst x}"
  | .bitsToFloat k, [x] => return s!"{out} = bitcast i{k.width} {x} to {← ty w (.scalar k)}"
  | .fneg t, [x] => return s!"{out} = fneg {← ty w t} {x}"
  | .alloc e n, [] =>
    unless e.allocationFits w n do throw "Local allocation exceeds the target object size"
    return s!"{out} = alloca {← ty w e}, i{w.bits} {n}"
  | .offset e, [p, i] => return s!"{out} = getelementptr {← ty w e}, ptr {p}, i{w.bits} {i}"
  | .load t, [p] => return s!"{out} = load {← ty w t}, ptr {p}"
  | .store t, [p, x] => return s!"store {← ty w t} {x}, ptr {p}"
  | .abort, [] => return "call void @abort()"
  | _, _ => throw "Invalid native primitive arguments"

private def instruction (target : Target) (symbol : Lean.Name → Lean.Name) (f : Function) (x : VarId) (t : IRType) :
    Lean.IR.Expr → Except String String
  | .lit (.num n) => do
    unless literalFits target.width t n do throw s!"Invalid integer literal {n} for {repr t}"
    return s!"{var x} = add {← irType target.width t} 0, {n}"
  | .fap name args => do
    let args ← args.mapM arg
    if let some i := primIndex? f.decl.name name then
      let some op := f.primitives[i]? | throw s!"Unknown kernel primitive {i}"
      unless op.result.matchesIR t do throw "Primitive result type mismatch"
      return ← primitive target.width (var x) op args.toList
    let some sig := f.callees.find? name | throw s!"Missing signature for {name}"
    unless sig.args.size == args.size do throw s!"Arity mismatch calling {name}"
    unless sig.result.matchesIR t do throw s!"Result type mismatch calling {name}"
    let actuals ← (sig.args.zip args).mapM fun (a, v) => argument target a v
    let result := extension target sig.result ++ (← ty target.width sig.result)
    return s!"{var x} = call {result} @{symbol name}({String.intercalate ", " actuals.toList})"
  | _ => throw "Unsupported expression in native Lean IR"

private structure Block where
  label : String
  params : Array Param
  lines : Array String

private structure CFG where
  blocks : Array Block := #[]
  incoming : Std.HashMap String (Array (String × Array Arg)) := {}
  next : Nat := 0

private abbrev Collect := StateT CFG (Except String)

private def finishBlock (label : String) (params : Array Param) (lines : Array String)
    (last : String) : Collect Unit :=
  modify fun s => { s with blocks := s.blocks.push ⟨label, params, lines.push last⟩ }

private def collect (target : Target) (symbol : Lean.Name → Lean.Name) (f : Function) (label : String) (params : Array Param)
    (lines : Array String) : FnBody → Collect Unit
  | .vdecl x t e k => do collect target symbol f label params (lines.push (← liftM (instruction target symbol f x t e))) k
  | .jdecl j ps body k => do
    collect target symbol f label params lines k
    collect target symbol f s!"j{j.idx}" ps #[] body
  | .jmp j args => do
    let dst := s!"j{j.idx}"
    modify fun s =>
      let edges := (s.incoming[dst]?.getD #[]).push (label, args)
      { s with incoming := s.incoming.insert dst edges }
    finishBlock label params lines s!"br label %{dst}"
  | .case _ x .uint8 ⟨[.ctor info no, .default yes]⟩ => do
    unless info.cidx == 0 do throw "Expected a Boolean case"
    let n ← modifyGet fun s => (s.next, { s with next := s.next + 1 })
    let yesLabel := s!"then{n}"
    let noLabel := s!"else{n}"
    finishBlock label params lines s!"switch i8 {var x}, label %{yesLabel} [ i8 0, label %{noLabel} ]"
    collect target symbol f yesLabel #[] #[] yes
    collect target symbol f noLabel #[] #[] no
  | .ret a => do finishBlock label params lines s!"ret {← liftM (ty target.width f.signature.result)} {← liftM (arg a)}"
  | .unreachable => finishBlock label params lines "unreachable"
  | _ => throw "Unsupported statement in native Lean IR"
termination_by body => sizeOf body

private def renderBlock (w : SizeWidth) (cfg : CFG) (b : Block) : Except String String := do
  let edges := cfg.incoming[b.label]?.getD #[]
  let mut lines := #[]
  for (p, i) in b.params.zipIdx do
    if edges.isEmpty then throw s!"Missing predecessors for {b.label}"
    let operands ← edges.mapM fun (pred, args) => do
      let some x := args[i]? | throw s!"Missing join argument for {b.label}"
      return s!"[ {← arg x}, %{pred} ]"
    lines := lines.push s!"{var p.x} = phi {← irType w p.ty} {String.intercalate ", " operands.toList}"
  return b.label ++ ":\n  " ++ String.intercalate "\n  " (lines ++ b.lines).toList

/-- Render one definition in an LLVM assembly module. -/
def Function.toLLVM (f : Function) (target := Target.host) (symbol : Lean.Name → Lean.Name := id) :
    Except String String := do
  let .fdecl name ps resultTy body _ := f.decl | throw "Expected a kernel definition"
  unless ps.size == f.signature.args.size && (ps.zip f.signature.args).all (fun (p, t) => t.matchesIR p.ty) &&
      f.signature.result.matchesIR resultTy do
    throw s!"Native signature mismatch for {name}"
  let (_, cfg) ← (collect target symbol f "entry" #[] #[] body).run {}
  let blocks ← cfg.blocks.mapM (renderBlock target.width cfg)
  let params ← (f.signature.args.zip ps).mapM fun (t, p) => argument target t (var p.x)
  let result := extension target f.signature.result ++ (← ty target.width f.signature.result)
  return s!"define {result} @{symbol name}({String.intercalate ", " params.toList}) sanitize_address \{\n" ++
    String.intercalate "\n" blocks.toList ++ "\n}\n"

def preamble : String := Id.run do
  let mut lines := #["declare void @abort() noreturn"]
  for signed in [true, false] do
    for dst in [8, 16, 32, 64] do
      for src in [32, 64] do
        let t := if src == 32 then "float" else "double"
        lines := lines.push s!"declare i{dst} @{saturatingName signed dst src}({t})"
  return String.intercalate "\n" lines.toList ++ "\n\n"

def Program.definitions (p : Program) (target := Target.host) (symbol : Lean.Name → Lean.Name := id) :
    Except String String := do
  return String.intercalate "\n" (← p.mapM (·.toLLVM target symbol)).toList

/-- Complete LLVM assembly. A host runner may give a kernel entry a distinct link name. -/
def Program.toLLVM (p : Program) (target := Target.host) (symbol : Lean.Name → Lean.Name := id) :
    Except String String := do
  unless target.triple.toList.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.') do
    throw "Invalid target triple"
  let mut symbols : Lean.NameMap Signature := {}
  let mut linkNames : Lean.NameSet := {}
  for f in p do
    let linkName := symbol f.decl.name
    if linkNames.contains linkName then throw s!"Duplicate definition {linkName}"
    linkNames := linkNames.insert linkName
    symbols := symbols.insert f.decl.name f.signature
  for f in p do
    for (name, signature) in f.callees do
      unless symbols.find? name == some signature do
        throw s!"Missing or incompatible definition of {name} called by {f.decl.name}"
  let header := if target.triple.isEmpty then "" else s!"target triple = \"{target.triple}\"\n\n"
  return header ++ preamble ++ (← definitions p target symbol)

/-- Literal widths and allocation byte extents accepted by the target printer. -/
def WidthsOK (w : SizeWidth) (f : Function) (ty : IRType) : Lean.IR.Expr → Prop
  | .lit (.num n) => literalFits w ty n = true
  | .fap name _ => ∀ i elem n, primIndex? f.decl.name name = some i →
      f.primitives[i]? = some (.alloc elem n) → elem.allocationFits w n = true
  | _ => True

/-- The target check covers the body of every join and both arms of every branch,
including instructions on paths that a particular input never takes. -/
inductive WidthsChecked (w : SizeWidth) (f : Function) : FnBody → Prop where
  | vdecl {x t e k} : WidthsOK w f t e → WidthsChecked w f k → WidthsChecked w f (.vdecl x t e k)
  | jdecl {j ps body k} : WidthsChecked w f body → WidthsChecked w f k → WidthsChecked w f (.jdecl j ps body k)
  | branch {tid x info no yes} : WidthsChecked w f no → WidthsChecked w f yes →
      WidthsChecked w f (.case tid x .uint8 #[.ctor info no,.default yes])
  | jmp {j args} : WidthsChecked w f (.jmp j args)
  | ret {a} : WidthsChecked w f (.ret a)
  | unreachable : WidthsChecked w f .unreachable

private theorem emit_bind {α β : Type} {s : Except String α} {k : α → Except String β} {v}
    (ok : (s >>= k) = .ok v) : ∃ x, s = .ok x ∧ k x = .ok v := by
  cases h : s with
  | error e => rw [h] at ok; cases ok
  | ok x => rw [h] at ok; exact ⟨x, rfl, ok⟩

private theorem emit_state_bind {α β : Type} {s : Collect α} {k : α → Collect β} {v start final}
    (ok : (s >>= k).run start = .ok (v,final)) : ∃ x mid, s.run start = .ok (x,mid) ∧ (k x).run mid = .ok (v,final) := by
  change (s.run start >>= _) = _ at ok
  obtain ⟨⟨x,mid⟩, h, out⟩ := emit_bind ok
  exact ⟨x, mid, h, out⟩

private theorem emit_lift_ok {α : Type} {m : Except String α} {before after : CFG} {v : α}
    (h : (liftM m : Collect α).run before = .ok (v,after)) : m = .ok v := by
  cases eq : m with
  | error e => rw [eq] at h; cases h
  | ok x => rw [eq] at h; cases h; rfl

private theorem allocation_width {w : SizeWidth} {out text : String} {elem : NativeType} {n : Nat} {xs : List String}
    (ok : primitive w out (.alloc elem n) xs = .ok text) : elem.allocationFits w n = true := by
  cases xs with
  | nil =>
    by_cases valid : elem.allocationFits w n = true
    · exact valid
    · simp [primitive, valid, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  | cons x tail => cases tail with
    | nil => cases ok
    | cons y rest => cases rest <;> cases ok

private theorem instruction_width {target : Target} {symbol : Lean.Name → Lean.Name} {f : Function} {x : VarId} {t : IRType}
    {e : Lean.IR.Expr} {text : String} (ok : instruction target symbol f x t e = .ok text) : WidthsOK target.width f t e := by
  cases e with
  | lit val => cases val with
    | num n =>
      change literalFits target.width t n = true
      by_cases good : literalFits target.width t n = true
      · exact good
      · simp [instruction, good, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
    | str _ => trivial
  | fap name args =>
    intro i elem n resolved allocated
    rw [instruction] at ok
    obtain ⟨xs, _, rest⟩ := emit_bind ok
    simp only [resolved, allocated] at rest
    cases h : (Prim.alloc elem n).result.matchesIR t with
    | false => simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at rest
    | true =>
      simp only [h, ↓reduceIte] at rest
      exact allocation_width rest
  | _ => trivial

private theorem collect_widths (target : Target) (symbol : Lean.Name → Lean.Name) (f : Function) (label : String)
    (params : Array Param) (lines : Array String) (body : FnBody) :
    ∀ start finish, (collect target symbol f label params lines body).run start = .ok ((),finish) →
      WidthsChecked target.width f body := by
  induction label, params, lines, body using collect.induct target symbol f with
  | case1 label ps lines x t e k tail =>
    intro start finish ok
    rw [collect.eq_1] at ok
    obtain ⟨txt, mid, line, after⟩ := emit_state_bind ok
    exact .vdecl (instruction_width (emit_lift_ok line)) (tail txt mid finish after)
  | case2 label params lines j ps body k cont branch =>
    intro start finish ok
    rw [collect.eq_2] at ok
    obtain ⟨u, mid, hc, hb⟩ := emit_state_bind ok
    cases u
    exact .jdecl (branch mid finish hb) (cont start mid hc)
  | case3 => intros; exact .jmp
  | case4 label ps lines tid x info no yes tag left right =>
    intro start finish ok
    rw [collect.eq_4] at ok
    simp only [tag, ↓reduceIte] at ok
    obtain ⟨n, labels, _, printed⟩ := emit_state_bind ok
    obtain ⟨_, split, _, printed⟩ := emit_state_bind printed
    obtain ⟨_, mid, hy, hn⟩ := emit_state_bind printed
    exact .branch (right n mid finish hn) (left n split mid hy)
  | case5 label ps lines tid x info no yes tag left right =>
    intro start finish ok
    rw [collect.eq_4] at ok
    simp only [tag] at ok
    cases ok
  | case6 => intros; exact .ret
  | case7 => intros; exact .unreachable
  | case8 label ps lines other a b c d e g =>
    intro start finish ok
    rw [collect.eq_7 _ _ _ _ _ _ _ a b c d e g] at ok
    cases ok

/-- Width validation of a serialized function applies to every instruction in its declaration. -/
theorem WidthsChecked.of_function {target : Target} {symbol : Lean.Name → Lean.Name} {f : Function}
    {name : Lean.Name} {ps : Array Param} {r : IRType} {body : FnBody} {info : Lean.IR.DeclInfo} {out : String}
    (decl : f.decl = .fdecl name ps r body info) (printed : f.toLLVM target symbol = .ok out) : WidthsChecked target.width f body := by
  unfold Function.toLLVM at printed
  rw [decl] at printed
  dsimp only at printed
  split at printed <;> try solve | cases printed
  obtain ⟨⟨_, cfg⟩, got, _⟩ := emit_bind printed
  exact collect_widths target symbol f _ _ _ _ _ cfg got

private theorem emitted_member {α β : Type} (emit : α → Except String β) {f : α} {fs : List α}
    {out : List β} (member : f ∈ fs) (all : fs.mapM emit = .ok out) : ∃ t, emit f = .ok t := by
  induction fs generalizing out with
  | nil => cases member
  | cons g gs ih =>
    rw [List.mapM_cons] at all
    obtain ⟨t, head, rest⟩ := emit_bind all
    obtain ⟨_, tail, _⟩ := emit_bind rest
    rcases List.mem_cons.mp member with rfl | inTail
    · exact ⟨t, head⟩
    · exact ih inTail tail

/-- Every declaration in a target-accepted module has its literal and allocation widths
checked, including instructions inside unselected branches. -/
theorem WidthsChecked.of_member {p : Program} {target : Target} {f : Function} {name : Lean.Name} {ps : Array Param}
    {r : IRType} {body : FnBody} {info : Lean.IR.DeclInfo} (decl : f.decl = .fdecl name ps r body info)
    (member : f ∈ p) (accepted : (p.toLLVM target).isOk = true) : WidthsChecked target.width f body := by
  cases done' : p.toLLVM target with
  | error msg => rw [done'] at accepted; cases accepted
  | ok text =>
    unfold Program.toLLVM at done'
    dsimp only at done'
    split at done' <;> try solve | cases done'
    obtain ⟨_, _, rest⟩ := emit_bind done'
    obtain ⟨_, _, rest⟩ := emit_bind rest
    obtain ⟨defs, emitted, _⟩ := emit_bind rest
    unfold Program.definitions at emitted
    obtain ⟨texts, all, _⟩ := emit_bind emitted
    have list : p.toList.mapM (·.toLLVM target) = .ok texts.toList := by
      rw [← Array.toList_mapM, all]; rfl
    obtain ⟨_, printed⟩ := emitted_member _ (Array.mem_toList_iff.mpr member) list
    exact WidthsChecked.of_function decl printed

theorem WidthsChecked.of_singleton {target : Target} {f : Function} {name : Lean.Name} {ps : Array Param}
    {r : IRType} {body : FnBody} {info : Lean.IR.DeclInfo} (decl : f.decl = .fdecl name ps r body info)
    (accepted : (Program.toLLVM #[f] target).isOk = true) : WidthsChecked target.width f body :=
  WidthsChecked.of_member decl (by simp) accepted

end LeanGen.LLVM
