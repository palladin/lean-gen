import LeanGen.VerifiedCCde.Preservation.Allocation

/-! Composition through scalar `newRef`. The emitted initializer, binder operand,
and remainder of the block are obtained from the successful Cde builder run. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C

variable {σ α : Type} {w : World} {P : Invariant σ} {k : Cde.Scalar} {b : Nat}
    {start final : Context} {v : LocalVar}

def scalarLocal (s : Context) (k : Cde.Scalar) (addressed := true) :=
  localVar s (scalar k) (bytes k) addressed

theorem scalar_declare (s : Context) (k : Cde.Scalar) (steps : Array InitStep) (addr : Bool) :
    let v := scalarLocal s k addr
    declare (scalar k) steps addr s = .ok (varExpr v, declared s v steps) := by
  cases k with
  | int i => cases i <;> rfl
  | _ => rfl

def bindRef (initial : Build Expr) (next : Expr → Build Unit) : Build Unit := do
  let e ← initial
  let cell ← declare e.ty #[.store #[] e] true
  next (address cell)

/-- Lower an initializer and compose with the body in the extended region.
The outer block has already reserved the storage for this variable. -/
theorem bindRef_segment {init : σ → Except Semantics.Fault k.denote}
    {body : k.denote × σ → Except Semantics.Fault (α × k.denote × σ)}
    {Q : Post (α × σ)} {inside : Post (α × k.denote × σ)}
    {initial : Build Expr} {next : Expr → Build Unit}
    (built : bindRef initial next start = .ok ((), final))
    (name : v = scalarLocal start k)
    (live : ∃ s f, P s f) (keep : Stable P b)
    (slot : ∀ s f, P s f → Slot w f v b (bytes k) (bytes k))
    (eval : PureValue P (fun f e => ScalarValue w f e k) init initial)
    (step : Fragment w (extended w P v b k) body (next (address (varExpr v))) inside)
    (forget : ∀ x cont stk c, inside x cont stk c → Q (x.1, x.2.2) cont stk c) :
    final.block.names = start.block.names.push v.name ∧
    ∃ code, Appends start final code ∧ Segment w P code
      (fun s => do
        let x ← init s
        let (r, _, t) ← body (x, s)
        return (r, t)) Q := by
  subst v
  obtain ⟨e, lower, val⟩ := eval start
  obtain ⟨s, f, pre⟩ := live
  obtain ⟨_, _, bits, rep, _⟩ := val s f pre
  unfold bindRef at built
  obtain ⟨_, _, first, more⟩ := bind_ok built
  rw [lower] at first
  cases first
  obtain ⟨_, _, cell, last⟩ := bind_ok more
  rw [rep.type, scalar_declare] at cell
  cases cell
  obtain ⟨names, rest, app, seg⟩ := step _ _ last
  refine ⟨names, _, (Appends.init _ _ _).trans app, ?_⟩
  exact Segment.newRef keep rfl slot val seg forget

/-- The caller's cell survives updates to a distinct local. -/
theorem Input.frame {i : Nat} {f : Store} {x : k.denote}
    (h : Input f i k x) (distinct : f.act.locals (scalarAt i k).name ≠ some b)
    (n : Nat) (z : Int) : Input (f.write b n z) i k x := by
  obtain ⟨a, bound, decl, cell⟩ := h
  have ne : a ≠ b := by intro eq; exact distinct (eq ▸ bound)
  exact ⟨a, bound, decl, (VerifiedCC.Logic.cellVal_storeMem_ne ne).trans cell⟩

theorem Input.reserveOther {i : Nat} {f : Store} {x : k.denote} {l : Cde.Scalar}
    (h : Input f i k x) (fresh : (scalarAt i k).name ≠ v.name)
    (old : f.act.locals (scalarAt i k).name ≠ some f.mem.next) :
    Input (reserve f v l) i k x := by
  obtain ⟨a, bound, decl, cell⟩ := h
  have ne : a ≠ f.mem.next := by intro eq; exact old (eq ▸ bound)
  refine ⟨a, ?_, decl, (VerifiedCC.Logic.cellVal_alloc_ne ne _ _ _).trans cell⟩
  simp [reserve, Act.bind, fresh, bound]

/-- Initial frame for a scalar local in a unary function. -/
def unaryFrame (w : World) (v : LocalVar) (b : Nat) (l k : Cde.Scalar) (x : k.denote) :
    Invariant Unit :=
  fun _ f => Slot w f v b (bytes l) (bytes l) ∧ Input f 0 k x ∧
    f.act.locals (scalarAt 0 k).name ≠ some b

theorem unaryFrame.stable {l : Cde.Scalar} {x : k.denote} :
    Stable (unaryFrame w v b l k x) b :=
  fun _ _ h n z => ⟨h.1.writeAny, h.2.1.frame h.2.2 n z, h.2.2⟩

abbrev singleArg (k : Cde.Scalar) : Context := pushParam {} (scalarAt 0 k)

/-- An initialized local, an arbitrary statement sequence, then a return. Each
successful run preserves the supplied parameter cell, including on loop exit. -/
theorem singleLocal_body {l r : Cde.Scalar} {x : k.denote} {f : Store}
    {body : l.denote × Unit → Except Semantics.Fault (r.denote × l.denote × Unit)}
    {operand : Expr} {next : Expr → Build Unit}
    (target : LP64 w) (name : v = scalarLocal (singleArg k) l)
    (built : bindRef (pure operand) next (singleArg k) = .ok ((), final))
    (input : Input f 0 k x) (old : f.act.locals (scalarAt 0 k).name ≠ some f.mem.next)
    (decl : f.act.localVar v.name = some v)
    (room : Room f v l)
    (init : l.denote) (eq : ∀ d, Input d 0 k x →
      ScalarValue w d operand l init)
    (step : let P := extended w (unaryFrame w v f.mem.next l k x) v f.mem.next l
            Fragment w P body (next (address (varExpr v))) (returned r P)) :
    BodyRuns w (functionBody final) f ((body (init, ())).map Prod.fst) r id
      (fun _ d => Input d 0 k x) := by
  let P := unaryFrame w v f.mem.next l k x
  have info : ScalarLocal f v l := ⟨decl, by rw [name]; rfl, by rw [name]; rfl⟩
  have fresh : (scalarAt 0 k).name ≠ v.name := by rw [name]; exact of_decide_eq_true rfl
  have pre : P () (reserve f v l) := by
    refine ⟨info.slot target, input.reserveOther fresh old, ?_⟩
    simp [reserve, Act.bind, fresh, old]
  have eval : PureValue P (fun d e => ScalarValue w d e l) (fun _ => .ok init)
      (pure operand) :=
    fun _ => ⟨_, rfl, fun _ d hd => ⟨_, rfl, eq d hd.2.1⟩⟩
  obtain ⟨names, code, app, seg⟩ := bindRef_segment (P := P) (Q := returned r P) built name
    ⟨_, _, pre⟩ unaryFrame.stable (fun _ _ h => h.1) eval step (fun _ _ _ _ h => returned.forget h)
  have alloc : AllocLocals w.program f.act f.mem final.block.names.toList
      (reserve f v l).act (reserve f v l).mem [f.mem.next] := by
    rw [names]
    exact info.allocate target room .nil
  have list : final.block.statements.toList = code := app
  rw [← list] at seg
  have done := Segment.function alloc pre seg Prod.fst id (fun _ d => Input d 0 k x)
    (fun _ _ h => ⟨rfl, h.2.1⟩)
  simp only [Semantics.bind_ok] at done
  cases h : body (init, ()) <;> rw [h] at done <;> exact done

end LeanGen.VerifiedCCde.Preservation
