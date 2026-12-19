import LeanGen.VerifiedCCde.Preservation.Evaluation
import LeanGen.VerifiedCCde.Preservation.StoreStep

/-! Runtime helpers return a word into a fresh automatic variable. Calling
one changes the import table and event log, then initializes just that cell. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {name : String} {xs : List UInt64} {result : UInt64}
    {b home : Nat} {v : LocalVar} {args : Array Expr} {k : Cont} {stk : List Frame}
    {α : Type} {out : Except Semantics.Fault α} {post : α → Config → Prop}

def Store.responded (f : Store) (w : World) (name : String) (home : Nat)
    (xs : List UInt64) (result : UInt64) : Store :=
  { f with mem := bindImport w f name helperType home
           log := f.log ++ [.extCall name (abiArgs xs)] ++ [.extRet (some (abi result)) []] }

structure Available (w : World) (f : Store) (name : String) (xs : List UInt64) (home : Nat) : Prop where
  linked : ∃ addr, Imported w f name helperType xs addr home
  returns : MayReturn w name
  allowed : ∀ r, response name (abiArgs xs) = some (.extRet (some (abi r)) []) →
    Allowed w f.act (bindImport w f name helperType home)
      (f.log ++ [.extCall name (abiArgs xs)]) name (abiArgs xs) (.extRet (some (abi r)) [])

theorem Slot.afterResponse (h : Slot w f v b 8 8) :
    Slot w (f.responded w name home xs result) v b 8 8 :=
  { h with cell := h.cell }

def Store.snapshotResult (f : Store) (w : World) (name : String) (home : Nat)
    (xs : List UInt64) (b : Nat) (result : UInt64) : Store :=
  (f.responded w name home xs result).write b 8 result.toNat

theorem Slot.snapshotResult (slot : Slot w f v b 8 8) (ty : v.type = word) :
    Word w (f.snapshotResult w name home xs b result) (read (varExpr v)) result.toBitVec := by
  have wrote := slot.afterResponse (name := name) (home := home) (xs := xs) (result := result)
    |>.written result.toNat
  rw [wrap_unsigned (n := 8) result.toNat_lt] at wrote
  exact ⟨ty, .pure wrote.read⟩

theorem Available.invoke (h : Available w f name xs home) (arguments : RuntimeArgs w f args xs)
    (select : response name (abiArgs xs) = some (.extRet (some (abi result)) []))
    (slot : Slot w f v b 8 8)
    (next : Runs w out post ((f.snapshotResult w name home xs b result).atStmt .null k stk)) :
    Runs w out post (f.atStmt (.init v.name #[.store #[] (callExpr name helperType args)]) k stk) := by
  obtain ⟨addr, imp⟩ := h.linked
  apply slot.initPrefix
  refine Reaches.thenRuns (P := Runs w out post)
    (imp.call arguments notAsm_init ?_) (fun _ done => done)
  intro fp
  apply word_response imp.target select (h.allowed _ select) h.returns
  exact (slot.afterResponse (name := name) (home := home) (xs := xs) (result := result)).initFinish next

variable {s t : Context} {a c d e : Expr} {base : Nat} {P : Assertion}

def importing (s : Context) (name : String) (ty : FunType) : Context :=
  if s.imports.any (·.name == name) then s
  else { s with imports := s.imports.push (declaration name ty) }

theorem requireFunction_eq {ty : FunType} :
    requireFunction name ty s = .ok ((), importing s name ty) := by
  change ((if s.imports.any (·.name == name) then pure ()
    else modify fun c : Context => { c with imports := c.imports.push (declaration name ty) })
      : Build Unit) s = _
  unfold importing
  split <;> rfl

def temporary (s : Context) := localVar s word 8 false

theorem helper_ok (ok : helper name a c d s = .ok (e, t)) :
    e = read (varExpr (temporary s)) ∧
    t = initialized (importing s name helperType) (temporary s) (helperExpr name a c d) := by
  obtain ⟨_, g, imported, snap⟩ := bind_ok ok
  rw [requireFunction_eq] at imported
  cases imported
  obtain ⟨n, al, rfl, rfl⟩ := snapshot_ok snap
  change Except.ok (8, importing s name helperType) = _ at al
  cases al
  unfold importing
  split <;> exact ⟨rfl, rfl⟩


theorem Keeps.helper {name : String} {home : Nat} {args : List UInt64} {r : UInt64}
    (fresh : ¬Protected base s.locals.size f b) :
    Keeps base s.locals.size f (f.snapshotResult w name home args b r) :=
  Keeps.trans (g := f.responded w name home args r) ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    (Keeps.write fresh)

/-- Linking, available automatic storage and a frame for the temporary.
These properties mention only the runtime contract and changes to the store. -/
def Service (w : World) (base : Nat) (P : Assertion) (s : Context) (name : String) : Prop :=
  ∀ f, P f → ∀ x y z, ∃ home b,
    Available w f name [x,y,z] home ∧ Slot w f (temporary s) b 8 8 ∧
    ¬Protected base s.locals.size f b ∧
    ∀ result, P (f.snapshotResult w name home [x,y,z] b result)

theorem Service.preserve {I : Assertion} (h : Service w base P s name)
    (keep : ∀ f g, I f → Keeps base s.locals.size f g → I g) :
    Service w base (fun f => P f ∧ I f) s name := by
  rintro f ⟨pre, inv⟩ x y z
  obtain ⟨home, b, imp, slot, fresh, frame⟩ := h f pre x y z
  exact ⟨home, b, imp, slot, fresh, fun r => ⟨frame r, keep _ _ inv (.helper fresh)⟩⟩

theorem Evaluation.helper {eval : α} {V : ValueRel α}
    (ok : VerifiedCCde.helper name a c d s = .ok (e, t)) (service : Service w base P s name)
    (args : ∀ f, P f → ∃ x y z r,
      RuntimeArgs w f #[cast word a, cast word c, cast word d] [x,y,z] ∧
      response name [abi x, abi y, abi z] = some (.extRet (some (abi r)) []) ∧
      ∀ g, Word w g e r.toBitVec → V g e eval) :
    Evaluation w base P s t (.ok eval) (fun g => V g e) := by
  obtain ⟨rfl, rfl⟩ := helper_ok ok
  let init := Stmt.init (temporary s).name #[.store #[] (helperExpr name a c d)]
  have len : (importing s name helperType).locals.size = s.locals.size := by
    unfold importing; split <;> rfl
  refine ⟨by simp [initialized, declared, len], [init], ?_, ?_⟩
  · simp [Appends, init, initialized, declared, importing]
    split <;> rfl
  intro f pre tail k stk
  obtain ⟨x, y, z, r, arguments, select, value⟩ := args f pre
  obtain ⟨h, b, imp, slot, fresh, frame⟩ := service f pre x y z
  apply Runs.of_exec
  refine exec_nullSeq (.done (imp.invoke (result := r) arguments select slot
    (Runs.ok ⟨_, rfl, frame r, .helper fresh, ?_⟩)))
  intro g keep
  have wrote := slot.afterResponse (name := name) (home := h) (xs := [x,y,z]) (result := r)
    |>.written r.toNat
  rw [wrap_unsigned (n := 8) r.toNat_lt] at wrote
  refine value _ ⟨rfl, .pure (keep.cell (.inr ⟨s.locals.size, ?_, rfl⟩) wrote).read⟩
  simp [initialized, declared, len]

end LeanGen.VerifiedCCde.Preservation
