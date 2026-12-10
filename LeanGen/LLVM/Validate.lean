import LeanGen.LLVM.Lower

/-! Validate the typed native fragment before passing any declarations to LLVM. -/

set_option autoImplicit false

namespace LeanGen.LLVM
open Lean.IR (Arg VarId Param FnBody IRType)

/-- Native pointer width and target triple for the module's ABI. -/
structure Target where
  width : SizeWidth
  triple : String

def Target.host : Target := ⟨SizeWidth.host, System.Platform.target⟩

def Prim.args : Prim → Array NativeType
  | .binary _ t | .cmp _ t => #[t, t]
  | .convert t _ | .fneg t => #[t]
  | .bitsToFloat .f32 => #[.scalar .u32]
  | .bitsToFloat _ => #[.scalar .u64]
  | .offset _ => #[.ptr, .size]
  | .load _ => #[.ptr]
  | .store t => #[.ptr, t]
  | .alloc .. | .abort => #[]

def NativeType.isFloat : NativeType → Bool
  | .scalar .f32 | .scalar .f64 => true
  | _ => false

private def integer : NativeType → Bool
  | .scalar (.int _) | .size | .flag => true
  | _ => false

private def numeric : NativeType → Bool
  | .scalar _ | .size => true
  | _ => false

private def Prim.wellTyped : Prim → Bool
  | .binary op t => match op with
    | .fadd | .fsub | .fmul | .fdiv => t.isFloat
    | _ => integer t
  | .cmp op t => match op with
    | .oeq | .olt | .ogt => t.isFloat
    | _ => integer t
  | .fneg t => t.isFloat
  | .convert a b => numeric a && numeric b
  | .bitsToFloat k => (NativeType.scalar k).isFloat
  | .alloc t _ | .offset t | .load t | .store t => t != .unit
  | .abort => true

/-- Literal widths and allocation byte extents accepted for a given target. -/
def WidthsOK (w : SizeWidth) (f : Function) (ty : IRType) : Lean.IR.Expr → Prop
  | .lit (.num n) => literalFits w ty n = true
  | .fap name _ => ∀ i elem n, primIndex? f.decl.name name = some i →
      f.primitives[i]? = some (.alloc elem n) → elem.allocationFits w n = true
  | _ => True

inductive WidthsChecked (w : SizeWidth) (f : Function) : FnBody → Prop where
  | vdecl {x t e k} : WidthsOK w f t e → WidthsChecked w f k → WidthsChecked w f (.vdecl x t e k)
  | jdecl {j ps body k} : WidthsChecked w f body → WidthsChecked w f k → WidthsChecked w f (.jdecl j ps body k)
  | branch {tid x info no yes} : WidthsChecked w f no → WidthsChecked w f yes →
      WidthsChecked w f (.case tid x .uint8 #[.ctor info no,.default yes])
  | jmp {j args} : WidthsChecked w f (.jmp j args)
  | ret {a} : WidthsChecked w f (.ret a)
  | unreachable : WidthsChecked w f .unreachable

private def primitiveFits (w : SizeWidth) : Option Prim → Bool
  | some (.alloc t n) => t.allocationFits w n
  | _ => true

private def checkWidth (w : SizeWidth) (f : Function) (ty : IRType) (e : Lean.IR.Expr) :
    Option (PLift (WidthsOK w f ty e)) :=
  match e with
  | .lit (.num n) => if h : literalFits w ty n then some ⟨h⟩ else none
  | .fap name _ => Id.run do
    match h : primIndex? f.decl.name name with
    | none => return some ⟨by intro i elem n hi; simp [h] at hi⟩
    | some i =>
      if fits : primitiveFits w f.primitives[i]? then
        return some ⟨by
          intro j t k hj ht
          obtain rfl := Option.some.inj (h.symm.trans hj)
          simpa only [ht, primitiveFits] using fits⟩
      else return none
  | _ => none

private def checkWidths (w : SizeWidth) (f : Function) (b : FnBody) :
    Option (PLift (WidthsChecked w f b)) :=
  match b with
  | .vdecl _ t e k => do return ⟨.vdecl (← checkWidth w f t e).down (← checkWidths w f k).down⟩
  | .jdecl _ _ b k => do return ⟨.jdecl (← checkWidths w f b).down (← checkWidths w f k).down⟩
  | .case _ _ .uint8 ⟨[.ctor _ no, .default yes]⟩ => do
    return ⟨.branch (← checkWidths w f no).down (← checkWidths w f yes).down⟩
  | .jmp .. => some ⟨.jmp⟩
  | .ret .. => some ⟨.ret⟩
  | .unreachable => some ⟨.unreachable⟩
  | _ => none
termination_by sizeOf b

/-- Check literal widths and stack allocation extents throughout this declaration. -/
def Function.widthsFit (f : Function) (w : SizeWidth) : Bool :=
  match f.decl with
  | .fdecl _ _ _ b _ => (checkWidths w f b).isSome
  | _ => false

private abbrev Vars := Std.HashMap VarId IRType
private abbrev Joins := Std.HashMap Lean.IR.JoinPointId (Array Param)

private def argType (vs : Vars) : Arg → Except String IRType
  | .var x => vs[x]?.elim (throw s!"Unbound native operand {x}") pure
  | .erased => throw "Erased native operand"

private def checkArgs (vs : Vars) (args : Array Arg) (types : Array IRType) : Except String Unit := do
  unless (← args.mapM (argType vs)) == types do throw "Native operand types or arity disagree"

private structure IDs where
  vars : Std.HashSet Nat := {}
  joins : Std.HashSet Nat := {}

private abbrev Check := StateT IDs (Except String)

private def addVar (info : Lean.IR.DeclInfo) (vs : Vars) (x : VarId) (t : IRType) : Check Vars := do
  let s ← get
  unless x.idx < info.maxVar && !s.vars.contains x.idx do throw s!"Invalid or duplicate native variable {x}"
  match t with
  | .uint8 | .uint16 | .uint32 | .uint64 | .usize | .float32 | .float | .object | .void => pure ()
  | _ => throw s!"Unsupported native type {repr t}"
  set { s with vars := s.vars.insert x.idx }
  return vs.insert x t

private def addParams (info : Lean.IR.DeclInfo) (vs : Vars) (ps : Array Param) : Check Vars :=
  ps.foldlM (init := vs) fun vars p => addVar info vars p.x p.ty

private def checkBody (f : Function) (bounds : Lean.IR.DeclInfo) (vs : Vars) (js : Joins) :
    FnBody → Check Unit
  | .vdecl x t e k => do
    match e with
    | .lit (.num _) => pure ()
    | .fap n args =>
      let sig ← match primIndex? f.decl.name n with
        | some i => do
          let some p := f.primitives[i]? | throw s!"Unknown primitive {n}"
          pure (⟨p.args, p.result⟩ : Signature)
        | none => (f.callees.find? n).elim (throw s!"Missing signature for {n}") pure
      unless sig.result.matchesIR t do throw s!"Incorrect result type for {n}"
      checkArgs vs args (sig.args.map NativeType.ir)
    | _ => throw "Unsupported native expression"
    checkBody f bounds (← addVar bounds vs x t) js k
  | .jdecl j ps b k => do
    -- Upstream writes join arguments in order. Cde joins carry at most one value.
    unless ps.size ≤ 1 do throw "A kernel join can carry at most one value"
    let ids ← get
    unless j.idx < bounds.maxJp && !ids.joins.contains j.idx do throw s!"Invalid or duplicate native join {j}"
    set { ids with joins := ids.joins.insert j.idx }
    let js := js.insert j ps
    checkBody f bounds (← addParams bounds vs ps) js b
    checkBody f bounds vs js k
  | .case _ x .uint8 ⟨[.ctor info no, .default yes]⟩ => do
    unless info.cidx == 0 && (← argType vs (.var x)) == .uint8 do throw "Invalid Boolean branch"
    checkBody f bounds vs js no
    checkBody f bounds vs js yes
  | .jmp j args => do
    let some ps := js[j]? | throw s!"Unbound native join {j}"
    checkArgs vs args (ps.map (·.ty))
  | .ret a => do
    unless f.signature.result.matchesIR (← argType vs a) do throw "Incorrect native return type"
  | .unreachable => pure ()
  | _ => throw "Unsupported native statement"
termination_by b => sizeOf b

/-- Target acceptance is pure and can be used in proofs without invoking a toolchain. -/
def Program.check (p : Program) (target := Target.host) (symbol : Lean.Name → Lean.Name := id) :
    Except String Unit := do
  unless p.all (·.widthsFit target.width) do throw "Unsupported body or target width exceeded"
  unless target.triple.toList.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.') do
    throw "Invalid target triple"
  let mut names : Lean.NameMap Signature := {}
  let mut links : Lean.NameSet := {}
  for f in p do
    let name := f.decl.name
    let dest := symbol name
    if links.contains dest || names.contains name then throw s!"Duplicate definition {dest}"
    links := links.insert dest
    names := names.insert name f.signature
  for f in p do
    for (name, sig) in f.callees do
      unless names.find? name == some sig do throw s!"Missing or incompatible definition {name}"
    let .fdecl name ps ret b info := f.decl | throw "Expected a native function"
    unless ps.map (·.ty) == f.signature.args.map NativeType.ir && f.signature.result.matchesIR ret do
      throw s!"Native signature mismatch for {name}"
    unless f.primitives.all Prim.wellTyped do throw s!"Ill-typed native primitive in {name}"
    let body : Check Unit := do checkBody f info (← addParams info {} ps) {} b
    body.run' {}

theorem Function.widthsFit_of_member {p : Program} {target : Target} {f : Function} (member : f ∈ p)
    (accepted : (p.check target).isOk = true) : f.widthsFit target.width = true := by
  have all : p.all (·.widthsFit target.width) := by
    cases h : p.all (·.widthsFit target.width) with
    | true => rfl
    | false => simp [Program.check, h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool] at accepted
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
  exact Array.all_eq_true.mp all i hi

theorem WidthsChecked.of_widthsFit {w : SizeWidth} {f : Function} {name : Lean.Name}
    {ps : Array Param} {r : IRType} {body : FnBody} {info : Lean.IR.DeclInfo}
    (decl : f.decl = .fdecl name ps r body info) (fits : f.widthsFit w = true) : WidthsChecked w f body := by
  simp only [Function.widthsFit, decl] at fits
  exact ((checkWidths w _ body).get fits).down

theorem WidthsChecked.of_member {p : Program} {target : Target} {f : Function} {name : Lean.Name}
    {ps : Array Param} {r : IRType} {body : FnBody} {info : Lean.IR.DeclInfo}
    (decl : f.decl = .fdecl name ps r body info) (member : f ∈ p)
    (accepted : (p.check target).isOk = true) : WidthsChecked target.width f body :=
  .of_widthsFit decl (Function.widthsFit_of_member member accepted)

theorem WidthsChecked.of_singleton {target : Target} {f : Function} {name : Lean.Name}
    {ps : Array Param} {r : IRType} {body : FnBody} {info : Lean.IR.DeclInfo}
    (decl : f.decl = .fdecl name ps r body info) (accepted : (Program.check #[f] target).isOk = true) :
    WidthsChecked target.width f body := WidthsChecked.of_member decl (by simp) accepted

end LeanGen.LLVM
