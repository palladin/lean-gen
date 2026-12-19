import LeanGen.VerifiedCCde.Compiler
import LeanCFrontend.Check.Soundness
import Main.Theorems

/-! The boundary with lean-verified-c-compiler. A checked unit has an elaborated,
well-typed C tree, the upstream intake evidence and a matching target object.
The refinement here starts at C semantics. It does not assume a Cde equivalence. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open LeanCFrontend VerifiedCC VerifiedCC.Sem VerifiedCC.Target
open VerifiedCC.Main

theorem Checked.well_typed (p : Checked) : Check.WellTyped .x86_64_linux p.ast :=
  Check.checkWellTyped_sound p.typed

theorem options_valid : options.TagOk := by
  unfold VerifiedCC.Compile.Opts.TagOk
  decide +kernel

/-- After our two checks, code generation cannot fail, including instruction selection,
allocation and the assembler's own validation. -/
theorem Checked.object_exists (p : Checked) :
    ∃ obj, p.object = .ok obj :=
  compile_total.1 options p.ast options_valid ((sourceCheck_ok_iff _).mp p.accepted)

theorem Checked.assembly_exists (p : Checked) :
    ∃ text, p.assembly = .ok text := by
  obtain ⟨obj, h⟩ := p.object_exists
  refine ⟨obj.asm.print, ?_⟩
  rw [Checked.assembly, h]
  rfl

def Checked.units (p : Checked) := [(options, p.ast)]
def Checked.source (p : Checked) := srcOf .x86_64_linux p.units

/-- Machine execution of a linked object refines the open C semantics of this exact tree.
Foreign calls (including the arithmetic helpers) are governed by the environment. -/
theorem Checked.refines (p : Checked) (prof : Link.Profile) (E : C.EnvSpec)
    (bases : List (List Nat)) (foreign : List Link.Component) (envRet : Label)
    (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState)
    (linked : LinkedFrom VerifiedCC.Compile.compileObj p.units bases foreign envRet L prof)
    (wf : p.source.WF)
    (loaded : Open.LinkLoaded L st (ifaceOf .x86_64_linux p.units) s₀ prof)
    (space : ∀ x, Open.footprint L st (ifaceOf .x86_64_linux p.units) x → E.imageArea x) :
    ∃ c₀, ImageStart .x86_64_linux p.units L s₀ c₀ ∧
      RefinesBy (abiRel .x86_64_linux p.units L st)
        (Open.lts (Open.image L st (ifaceOf .x86_64_linux p.units))) (Open.init s₀)
        (C.openLTS p.source E) c₀ :=
  compile_refines prof E p.units bases foreign envRet L st s₀ linked wf loaded space

/-- A hand-written kernel must preserve all observable behavior of the linked
reference image at the same entry state, including calls to the environment. -/
def Replaces (candidate reference : Open.Image) (s₀ : MachineState) : Prop :=
  ∀ trace, Behaves (Open.lts candidate) (Open.init s₀) trace →
    Behaves (Open.lts reference) (Open.init s₀) trace

/-- A per-kernel machine proof can reuse the C compiler theorem, without mentioning
a Lean specification or the Cde interpreter. -/
theorem Checked.refines_optimized (p : Checked) (prof : Link.Profile) (E : C.EnvSpec)
    (bases : List (List Nat)) (foreign : List Link.Component) (envRet : Label)
    (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState)
    (linked : LinkedFrom VerifiedCC.Compile.compileObj p.units bases foreign envRet L prof)
    (wf : p.source.WF)
    (loaded : Open.LinkLoaded L st (ifaceOf .x86_64_linux p.units) s₀ prof)
    (space : ∀ x, Open.footprint L st (ifaceOf .x86_64_linux p.units) x → E.imageArea x)
    (candidate : Open.Image)
    (replacement : Replaces candidate (Open.image L st (ifaceOf .x86_64_linux p.units)) s₀) :
    ∃ c₀, ImageStart .x86_64_linux p.units L s₀ c₀ ∧
      RefinesBy (abiRel .x86_64_linux p.units L st)
        (Open.lts candidate) (Open.init s₀) (C.openLTS p.source E) c₀ := by
  obtain ⟨c₀, start, ref⟩ := p.refines prof E bases foreign envRet L st s₀ linked wf loaded space
  exact ⟨c₀, start, fun trace hb => ref trace (replacement trace hb)⟩

end LeanGen.VerifiedCCde
