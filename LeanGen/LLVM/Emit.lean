import Lean.Compiler.IR.EmitLLVM
import Std.Sync.Mutex
import LeanGen.LLVM.Request
import LeanGen.LLVM.Toolchain

/-! Lean emits the control flow, locals and calls. LLVM materializes the typed kernel
primitives at their call sites and writes the verified module as bitcode or assembly. -/

set_option autoImplicit false

namespace LeanGen.LLVM
open Lean (Name)
open Lean.IR

private def abiExtension (target : Target) : NativeType → Char
  | .scalar (.int k) => Id.run do
    let arch := (target.triple.splitOn "-").head!
    let arm64 := arch.startsWith "aarch64" || arch.startsWith "arm64"
    let windows := target.triple.contains "windows" || target.triple.contains "mingw"
    if (arm64 && !target.triple.contains "apple") || (arch == "x86_64" && windows) then return '-'
    if arch == "riscv64" && k.width == 32 then return 's'
    let wide := arch.startsWith "powerpc64" || arch == "s390x"
    if k.width < 32 || (wide && k.width == 32) then return if k.isSigned then 's' else 'z'
    return '-'
  | _ => '-'

private def storageName (w : SizeWidth) : NativeType → String
  | .scalar .f32 => "f32" | .scalar .f64 => "f64" | .ptr => "ptr"
  | t => s!"i{t.width w}"

private def signed : NativeType → Bool
  | .scalar (.int k) => k.isSigned
  | _ => false

private def conversion (w : SizeWidth) (a b : NativeType) : String :=
  if storageName w a == storageName w b then "identity"
  else if a.isFloat && b.isFloat then if a.width w < b.width w then "fpext" else "fptrunc"
  else if a.isFloat then if signed b then "fptosi.sat" else "fptoui.sat"
  else if b.isFloat then if signed a then "sitofp" else "uitofp"
  else if b.width w < a.width w then "trunc" else if signed a then "sext" else "zext"

private def Prim.opcode (w : SizeWidth) : Prim → String
  | .binary op _ => match op with
    | .add => "add" | .sub => "sub" | .mul => "mul" | .udiv => "udiv" | .sdiv => "sdiv"
    | .urem => "urem" | .and => "and" | .or => "or" | .fadd => "fadd" | .fsub => "fsub"
    | .fmul => "fmul" | .fdiv => "fdiv"
  | .cmp op _ => match op with
    | .eq => "icmp.eq" | .ult => "icmp.ult" | .ule => "icmp.ule" | .ugt => "icmp.ugt"
    | .slt => "icmp.slt" | .sgt => "icmp.sgt" | .oeq => "fcmp.oeq" | .olt => "fcmp.olt"
    | .ogt => "fcmp.ogt"
  | .convert a b => conversion w a b
  | .bitsToFloat _ => "bitcast" | .fneg _ => "fneg"
  | .alloc .. => "alloc" | .offset _ => "offset" | .load _ => "load" | .store _ => "store"
  | .abort => "abort"

private def attributeFn {ctx : Lean.LLVM.Context} (fn : Lean.LLVM.Value ctx) (k v : String) :
    BaseIO Unit := do
  Lean.LLVM.addAttributeAtIndex fn .AttributeFunctionIndex (← Lean.LLVM.createStringAttribute k v)

private def addExtern (env : Lean.Environment) (name : Name) (link : String) (ps : Array Param)
    (r : IRType) : Lean.Environment :=
  Lean.IR.declMapExt.addEntry env (.extern name ps r { entries := [.standard `all link] })

private def externParams (w : SizeWidth) (types : Array NativeType) : Array Param :=
  types.zipIdx.map fun (t, i) => ⟨⟨i⟩, false, w.lowerType t.ir⟩

private def llvmFunction {ctx : Lean.LLVM.Context} (m : Lean.LLVM.Module ctx) (name : String)
    (ps : Array Param) (r : IRType) : EmitLLVM.M ctx (Lean.LLVM.Value ctx) := do
  let ty ← Lean.LLVM.functionType (← EmitLLVM.toLLVMType r) (← ps.mapM (EmitLLVM.toLLVMType ·.ty))
  Lean.LLVM.addFunction m name ty

/-- The upstream bindings expose module disposal. Reuse their context and builder across
emissions and release each module before another task enters the context. -/
private structure Session where
  ctx : Lean.LLVM.Context
  builder : Lean.LLVM.Builder ctx

private initialize session : Std.Mutex (Option Session) ← Std.Mutex.new none

private def buildModule {ctx : Lean.LLVM.Context} (m : Lean.LLVM.Module ctx) (builder : Lean.LLVM.Builder ctx)
    (p : Program)
    (target : Target) (symbol : Name → Name) : EmitLLVM.M ctx Unit := do
  let w := target.width
  let mut env ← EmitLLVM.getEnv
  let mut functions : Lean.NameMap (Lean.LLVM.Value ctx) := {}
  for (f, i) in p.zipIdx do
    let .fdecl n ps r _ _ := f.decl | throw "Expected a kernel function"
    let link := s!"cde.kernel.{i}"
    let fn ← llvmFunction m link ps r
    functions := functions.insert n fn
    env := addExtern env n link ps r
    attributeFn fn "cde.export" (symbol n).toString
    let abi := f.signature.args.toList.map (abiExtension target)
    attributeFn fn "cde.abi" (String.ofList (abiExtension target f.signature.result :: abi))
    for (op, j) in f.primitives.zipIdx do
      let ps := externParams w op.args
      let ret := w.lowerType op.result.ir
      let link := s!"cde.prim.{i}.{j}"
      env := addExtern env (primName n j) link ps ret
      let prim ← llvmFunction m link ps ret
      attributeFn prim "cde.op" (op.opcode w)
      match op with
      | .alloc elem n =>
        attributeFn prim "cde.element" (storageName w elem)
        attributeFn prim "cde.count" (toString n)
      | .offset elem => attributeFn prim "cde.element" (storageName w elem)
      | _ => pure ()
  for f in p do
    let .fdecl n ps _ b _ := f.decl | throw "Expected a kernel function"
    let some fn := functions.find? n | throw s!"Missing kernel {n}"
    let bb ← Lean.LLVM.appendBasicBlockInContext ctx fn "entry"
    Lean.LLVM.positionBuilderAtEnd builder bb
    let (_, jpMap) := Lean.IR.mkVarJPMaps f.decl
    withReader (fun c => { c with env, jpMap, mainParams := ps }) do
      set ({ var2val := {}, jp2bb := {} } : EmitLLVM.State ctx)
      EmitLLVM.emitFnArgs builder false fn ps
      EmitLLVM.emitFnBody builder b

private def writeModule (p : Program) (path : System.FilePath) (target : Target)
    (symbol : Name → Name) (dispatch : Array Name) (format : String) : IO Unit := do
  IO.ofExcept (p.check target symbol)
  unless Lean.Internal.hasLLVMBackend () do
    return ← IO.FS.withTempDir fun dir => do
      let input := dir / "request.json"
      let request ← IO.ofExcept (Request.pack p target symbol dispatch)
      IO.FS.writeFile input (Lean.toJson request).compress
      runLLVM `LeanGen.LLVM.Worker [input.toString, path.toString, format]
  IO.FS.withTempDir fun tmp => do
    let raw := tmp / "kernels.bc"
    session.atomically do
      let current ← get
      let s ← match current with
        | some s => pure s
        | none => do
          let ctx ← Lean.LLVM.createContext
          let s : Session := ⟨ctx, ← Lean.LLVM.createBuilderInContext ctx⟩
          set (some s)
          pure s
      let m ← Lean.LLVM.createModule s.ctx "Cde"
      try
        let c : EmitLLVM.Context s.ctx := { env := ← Lean.mkEmptyEnvironment, modName := `Cde, llvmmodule := m }
        let emit := buildModule m s.builder (p.lower target.width) target symbol
        let result ← (((emit.run' ⟨{}, {}⟩).run c).run : IO _)
        IO.ofExcept result
        if let some error ← Lean.LLVM.verifyModule m then throw (IO.userError error)
        Lean.LLVM.writeBitcodeToFile m raw.toString
      finally
        Lean.LLVM.clearInsertionPosition s.builder
        Lean.LLVM.disposeModule m
    let tool := (← IO.getEnv "LEAN_GEN_LLVM_TOOL").getD "lean-gen-llvm"
    let out ← IO.Process.output {cmd := tool, args := #[raw.toString, path.toString, target.triple,
      toString target.width.bits, format] ++ dispatch.map (fun n => (symbol n).toString)}
    unless out.exitCode == 0 do throw (IO.userError s!"LLVM emission failed: {out.stderr}")

/-- Write verified LLVM bitcode. A native test runner can supply an indexed table of exports. -/
def Program.writeBitcode (p : Program) (path : System.FilePath) (target := Target.host)
    (symbol : Name → Name := id) (dispatch : Array Name := #[]) : IO Unit :=
  writeModule p path target symbol dispatch "bc"

/-- Ask LLVM to print the same module used for native bitcode. -/
def Program.toLLVM (p : Program) (target := Target.host) (symbol : Name → Name := id) : IO String :=
  IO.FS.withTempDir fun dir => do
    let path := dir / "kernels.ll"
    writeModule p path target symbol #[] "ll"
    IO.FS.readFile path

/-- Execute a data-only emission request inside the matching LLVM-enabled Lean process. -/
def Request.Module.write (request : Request.Module) (path : System.FilePath) (format : String) : IO Unit := do
  unless format == "bc" || format == "ll" do throw (IO.userError "Unknown LLVM output format")
  let links := request.definitions.foldl (init := ({} : Lean.NameMap Name)) fun m f => m.insert f.name f.symbol
  writeModule (request.definitions.map (·.restore)) path request.target (fun n => (links.find? n).getD n)
    request.dispatch format

end LeanGen.LLVM
