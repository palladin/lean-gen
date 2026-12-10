// Specialize calls to the kernel's typed primitives in a module produced by Lean.
// Raw stack allocations must be inserted in the caller, including at -O0.
#include "llvm/ADT/SmallVector.h"
#include "llvm/Bitcode/BitcodeWriter.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Verifier.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/MC/TargetRegistry.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/TargetSelect.h"
#include "llvm/Support/Error.h"
#include "llvm/Target/TargetMachine.h"
#include <memory>

using namespace llvm;

static StringRef attribute(const Function &f, StringRef name) {
  return f.getFnAttribute(name).getValueAsString();
}

static Type *storage(LLVMContext &ctx, StringRef name) {
  if (name == "ptr") return PointerType::getUnqual(ctx);
  if (name == "f32") return Type::getFloatTy(ctx);
  if (name == "f64") return Type::getDoubleTy(ctx);
  for (unsigned w : {8u, 16u, 32u, 64u})
    if (name == ("i" + std::to_string(w))) return IntegerType::get(ctx, w);
  return nullptr;
}

static Value *materialize(CallInst &call, const Function &callee, const DataLayout &layout) {
  IRBuilder<> b(&call);
  StringRef op = attribute(callee, "cde.op");
  auto arg = [&](unsigned i) { return call.getArgOperand(i); };
  Type *result = call.getType();
  for (unsigned i = Instruction::BinaryOpsBegin; i < Instruction::BinaryOpsEnd; ++i)
    if (op == Instruction::getOpcodeName(i))
      return b.CreateBinOp(static_cast<Instruction::BinaryOps>(i), arg(0), arg(1));
  if (op.consume_front("icmp.") || op.consume_front("fcmp.")) {
    bool fp = arg(0)->getType()->isFloatingPointTy();
    unsigned begin = fp ? CmpInst::FIRST_FCMP_PREDICATE : CmpInst::FIRST_ICMP_PREDICATE;
    unsigned end = fp ? CmpInst::LAST_FCMP_PREDICATE : CmpInst::LAST_ICMP_PREDICATE;
    for (unsigned i = begin; i <= end; ++i) {
      auto pred = static_cast<CmpInst::Predicate>(i);
      if (op == CmpInst::getPredicateName(pred))
        return b.CreateZExt(b.CreateCmp(pred, arg(0), arg(1)), result);
    }
    return nullptr;
  }
  for (unsigned i = Instruction::CastOpsBegin; i < Instruction::CastOpsEnd; ++i)
    if (op == Instruction::getOpcodeName(i))
      return b.CreateCast(static_cast<Instruction::CastOps>(i), arg(0), result);
  if (op == "identity") return arg(0);
  if (op == "fneg") return b.CreateFNeg(arg(0));
  if (op == "fptosi.sat" || op == "fptoui.sat") {
    auto id = op == "fptosi.sat" ? Intrinsic::fptosi_sat : Intrinsic::fptoui_sat;
    return b.CreateIntrinsic(id, {result, arg(0)->getType()}, {arg(0)});
  }
  if (op == "load") return b.CreateLoad(result, arg(0));
  if (op == "store") {
    b.CreateStore(arg(1), arg(0));
    return Constant::getNullValue(result);
  }
  if (op == "abort") {
    auto fn = call.getModule()->getOrInsertFunction("abort", b.getVoidTy());
    auto *stop = b.CreateCall(fn);
    stop->setDoesNotReturn();
    return Constant::getNullValue(result);
  }
  Type *element = storage(b.getContext(), attribute(callee, "cde.element"));
  if (!element) return nullptr;
  if (op == "offset") return b.CreateGEP(element, arg(0), arg(1));
  if (op == "alloc") {
    uint64_t count;
    if (attribute(callee, "cde.count").getAsInteger(10, count)) return nullptr;
    return b.CreateAlloca(element, ConstantInt::get(b.getIntPtrTy(layout), count));
  }
  return nullptr;
}

static bool finishModule(Module &m) {
  SmallVector<Function *> discard;
  for (Function &f : m) {
    if (f.getName() == "lean_internal_panic_unreachable") {
      // Lean emits this runtime diagnostic immediately before LLVM unreachable.
      for (User *use : make_early_inc_range(f.users())) {
        auto *call = dyn_cast<CallInst>(use);
        if (!call || !isa_and_nonnull<UnreachableInst>(call->getNextNode())) return false;
        call->eraseFromParent();
      }
      discard.push_back(&f);
    } else if (f.hasFnAttribute("cde.op")) {
      for (User *use : make_early_inc_range(f.users())) {
        auto *call = dyn_cast<CallInst>(use);
        if (!call) return false;
        Value *v = materialize(*call, f, m.getDataLayout());
        if (!v) { errs() << "Invalid kernel primitive " << f.getName() << '\n'; return false; }
        call->replaceAllUsesWith(v);
        call->eraseFromParent();
      }
      discard.push_back(&f);
    }
  }
  for (Function *f : discard) f->eraseFromParent();
  for (Function &f : m) {
    if (!f.hasFnAttribute("cde.export")) continue;
    std::string name = attribute(f, "cde.export").str();
    if (m.getNamedValue(name)) { errs() << "Duplicate export " << name << '\n'; return false; }
    f.setName(name);
    StringRef abi = attribute(f, "cde.abi");
    if (abi.size() != f.arg_size() + 1) return false;
    for (unsigned i = 0; i < abi.size(); ++i) {
      if (abi[i] == '-') continue;
      auto kind = abi[i] == 's' ? Attribute::SExt : Attribute::ZExt;
      f.addAttributeAtIndex(i, Attribute::get(f.getContext(), kind));
      for (User *use : f.users())
        if (auto *c = dyn_cast<CallBase>(use); c && c->getCalledFunction() == &f)
          c->addAttributeAtIndex(i, kind);
    }
    f.removeFnAttr("cde.export");
    f.removeFnAttr("cde.abi");
    f.addFnAttr(Attribute::SanitizeAddress);
  }
  return !verifyModule(m, &errs());
}

int main(int argc, char **argv) {
  if (argc < 6) { errs() << "expected input, output, triple, pointer width and bc/ll\n"; return 1; }
  LLVMContext ctx;
  SMDiagnostic diagnostic;
  auto m = parseIRFile(argv[1], diagnostic, ctx);
  if (!m) { diagnostic.print(argv[0], errs()); return 1; }
  InitializeAllTargetInfos();
  InitializeAllTargets();
  InitializeAllTargetMCs();
  std::string triple(argv[3]), error;
  if (triple.empty()) {
    // A caller can request a target-independent module with an explicit index width.
    m->setDataLayout(StringRef(argv[4]) == "32" ? "e-p:32:32" : "e-p:64:64");
  } else {
    auto *target = TargetRegistry::lookupTarget(triple, error);
    if (!target) { errs() << error << '\n'; return 1; }
    std::unique_ptr<TargetMachine> tm(target->createTargetMachine(triple, "generic", "", {}, std::nullopt));
    if (!tm) return 1;
    m->setTargetTriple(triple);
    m->setDataLayout(tm->createDataLayout());
  }
  if (std::to_string(m->getDataLayout().getPointerSizeInBits()) != argv[4]) {
    errs() << "Target triple and requested pointer width disagree\n";
    return 1;
  }
  if (!finishModule(*m)) return 1;
  if (argc > 6) {
    SmallVector<Constant *> entries;
    for (int i = 6; i < argc; ++i) {
      auto *fn = m->getFunction(argv[i]);
      if (!fn || fn->isDeclaration()) { errs() << "Unknown dispatch entry " << argv[i] << '\n'; return 1; }
      entries.push_back(fn);
    }
    if (m->getNamedValue("lean_gen_kernels")) return 1;
    auto *type = ArrayType::get(PointerType::getUnqual(ctx), entries.size());
    new GlobalVariable(*m, type, true, GlobalValue::ExternalLinkage,
                       ConstantArray::get(type, entries), "lean_gen_kernels");
    if (verifyModule(*m, &errs())) return 1;
  }
  const StringRef format = argv[5];
  if (format != "ll" && format != "bc") return 1;
  // A concurrent emitter or a failed write cannot leave a partial module at the requested path.
  auto temp = sys::fs::TempFile::create(Twine(argv[2]) + "-%%%%%%");
  if (!temp) { logAllUnhandledErrors(temp.takeError(), errs()); return 1; }
  {
    raw_fd_ostream os(temp->FD, false);
    if (format == "ll") m->print(os, nullptr);
    else WriteBitcodeToFile(*m, os);
    os.flush();
    if (os.has_error()) {
      errs() << os.error().message() << '\n';
      os.clear_error();
      logAllUnhandledErrors(temp->discard(), errs());
      return 1;
    }
  }
  if (auto err = temp->keep(argv[2])) { logAllUnhandledErrors(std::move(err), errs()); return 1; }
  return 0;
}
