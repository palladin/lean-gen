import LeanGen.Kraken.Preservation.Sound

/-! Compiler correctness for standalone final kernels. The target semantics
uses Kraken's instructions, with explicit external steps in runner mode. -/

set_option autoImplicit false

namespace LeanGen.AArch64
open CdeTop (Kernel Param ProcArgs)
open Preservation (Agrees Image RuntimeLinked)

variable {ps : List Param} {r : Cde.Scalar} {name : String} {fs : Module}

/-- Every successfully compiled kernel agrees with its direct interpretation.
The agreement covers all valid calls, including bounds faults and divergence.
The kernel's construction supplies the induction principle for both backends. -/
theorem compileKernel_correct (p : Kernel ps r)
    (compiled : AArch64Cde.compileKernel name p = .ok fs) :
    Agrees (ps := ps) (k := r) name fs (Semantics.evalKernel p) := by
  obtain ⟨f, linked, result⟩ := Preservation.kernel_correct p compiled
  rw [runKernel_of_compileKernel compiled] at linked
  obtain rfl := Except.ok.inj linked
  rw [show Semantics.applyInputs ps (Semantics.kernelFunction p) = Semantics.evalKernel p from
    funext (Semantics.applyInputs_kernelFunction p)] at result
  exact result

/-- Compose a source-level specification proof with compiler correctness. -/
theorem compileKernel_spec (p : Kernel ps r) (spec : ProcArgs ps → r.denote)
    (compiled : AArch64Cde.compileKernel name p = .ok fs)
    (correct : ∀ xs, Semantics.evalKernel p xs = .ok (spec xs)) :
    Agrees (ps := ps) (k := r) name fs (fun xs => .ok (spec xs)) := by
  rw [← funext correct]
  exact compileKernel_correct p compiled

/-- No runtime or extra stack allowance is needed for an image with no
references to the four external symbols used by the backend. -/
theorem Preservation.RuntimeLinked.of_no_calls (m : Image)
    (abort : instr (.BL (.label "abort")) ∉ m.program)
    (cast : instr (.BL (.label "lean_gen_cast")) ∉ m.program)
    (f32 : instr (.BL (.label "lean_gen_f32")) ∉ m.program)
    (f64 : instr (.BL (.label "lean_gen_f64")) ∉ m.program) :
    RuntimeLinked m 0 where
  abort h := (abort h).elim
  cast _ h := (cast (List.mem_of_getElem? h)).elim
  f32 _ h := (f32 (List.mem_of_getElem? h)).elim
  f64 _ h := (f64 (List.mem_of_getElem? h)).elim

end LeanGen.AArch64
