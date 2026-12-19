import LeanGen.VerifiedCCde.Preservation.Branches

/-! VerifiedCC initialisation of a value at any ordinary subobject path. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

variable {w : World} {f : Store} {v : LocalVar} {b off al : Nat} {e : Expr}
    {α : Type} {out : Except Semantics.Fault α} {post : α → Config → Prop}
    {k : Cont} {stk : List Frame} {ty root : QualType} {c : Chunk} {z : Val}
    {bs : List AByte}

theorem DataType.notComp (h : DataType w ty c al) (i : Nat) : ty.ty ≠ .composite i := by
  rcases h.kind with ⟨_,eq⟩ | ⟨_,eq⟩ <;> simp [eq]

theorem Writable.initialise {fp : Footprint} (cell : Writable f.mem b off c al)
    (h : DataType w ty c al) (enc : Encoding c z bs)
    (after : Runs w out post (({f with mem := writeBytes f.mem b off bs} : Store).atStmt .null k stk)) :
    Runs w out post (.expr (.val z fp) (.init b off ty) k f.act stk f.mem, f.log) := by
  apply Runs.of_exec
  refine Exec.det (.initV h.access h.plain (cell.init enc)) ?_ (.done after)
  intro _ _ step
  cases step
  case initV =>
    rename_i access _ write
    rw [h.access] at access
    cases access
    exact ⟨rfl, by rw [(enc.init_inv write).2.2]⟩
  case initUB =>
    rename_i access impossible
    rw [h.access] at access
    cases access
    exact (impossible ⟨_, cell.init enc⟩).elim
  all_goals first | (exfalso; val_generic) | (exfalso; exact h.notComp _ (by assumption)) |
    (have plain := h.plain; rcases h.kind with ⟨_,eq⟩ | ⟨_,eq⟩ <;> simp_all only [Bool.false_eq_true, reduceCtorEq])

theorem Writable.initialiseStep {path : Array SubobjectStep} {rest : List InitStep}
    (cell : Writable f.mem b off c al) (h : DataType w ty c al) (enc : Encoding c z bs)
    (sub : subobject w.program.target (w.program.comps f.act.unit) root path.toList = some (off,ty))
    (bf : bfSubobject w.program.target (w.program.comps f.act.unit) root path.toList = none)
    (val : Settles ⟨w.program,f.act⟩ f.mem (isValue z) (.src e))
    (after : Runs w out post (({f with mem := writeBytes f.mem b off bs} : Store).atStmt .null
      (.initRest b root rest k) stk)) :
    Runs w out post (f.atStmt .null (.initRest b root (.store path e :: rest) k) stk) := by
  apply Runs.of_exec
  refine Exec.det (.initStore sub (fun i eq => (h.notComp i eq).elim)) ?_ ?_
  · intro _ _ step
    cases step with
    | initStore get => rw [sub] at get; cases get; exact ⟨rfl,rfl⟩
    | initStoreBF get => rw [bf] at get; cases get
  refine (val.exec notAsm_init).bind ?_
  rintro _ ⟨_, ⟨fp, rfl⟩, rfl⟩
  exact .done (cell.initialise h enc after)

theorem initNil {b : Nat} {root : QualType} (after : Runs w out post (f.atStmt .null k stk)) :
    Runs w out post (f.atStmt .null (.initRest b root [] k) stk) :=
  Runs.of_exec (Exec.det .initNil (by intro _ _ step; cases step <;> simp_all) (.done after))

theorem Automatic.initialise (slot : Automatic w f v b) (h : DataType w v.type c al)
    (enc : Encoding c z bs) (val : Settles ⟨w.program,f.act⟩ f.mem (isValue z) (.src e))
    (after : Runs w out post ((f.replace b bs).atStmt .null k stk)) :
    Runs w out post (f.atStmt (.init v.name #[.store #[] e]) k stk) := by
  apply Runs.of_exec
  refine Exec.det (.initS slot.bound slot.declared (.inl slot.basic)) ?_ ?_
  · intro _ _ step
    cases step with
    | initS bound decl => rw [slot.bound] at bound; rw [slot.declared] at decl; cases bound; cases decl; exact ⟨rfl,rfl⟩
    | initAgg _ decl agg => rw [slot.declared] at decl; cases decl; simp [slot.basic] at agg
  exact .done ((slot.cell h).initialiseStep (path := #[]) (root := v.type) (rest := []) h enc rfl
    (by simp [bfSubobject]) val (initNil (f := f.replace b bs) after))

end LeanGen.VerifiedCCde.Preservation
