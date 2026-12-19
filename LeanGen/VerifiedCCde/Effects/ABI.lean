import LeanGen.VerifiedCCde.Effects.Kernel
import LeanGen.VerifiedCCde.Preservation.Helper

/-! Each Cde scalar crosses the C boundary in its unsigned storage type.
Keep the actual bits until decoding so that different NaN encodings are allowed. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation LeanCFrontend.Ast VerifiedCC.C
open Cde (Scalar)

/-- Raw argument bits indexed by the same scalar list as the source expressions. -/
abbrev Packed := Args (fun k => BitVec k.width)

variable {ps : List Scalar} {w : World} {f : Store}

/-- Recover the values the handler observes from the caller's actual bits. -/
def decode : {ps : List Scalar} → Packed ps → Values ps
  | _, .nil => .nil
  | _, @Args.cons _ k _ x xs => .cons (k.ofBits x.toNat) (decode xs)

def encoded : {ps : List Scalar} → Packed ps → List AbiVal
  | _, .nil => []
  | _, .cons x xs => .mk _ x :: encoded xs

def rawValues : {ps : List Scalar} → Packed ps → List Val
  | _, .nil => []
  | _, .cons x xs => .int x.toNat :: rawValues xs

def cTypes (ps : List Scalar) := ps.map fun k => (scalar k).ty

theorem encoded_injective {a b : Packed ps} (eq : encoded a = encoded b) : a = b := by
  induction a with
  | nil => cases b; rfl
  | cons x xs ih =>
    cases b with
    | cons y ys =>
      simp only [encoded, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq] at eq
      rw [eq.1.2,ih eq.2]

private theorem layout (k : Scalar) :
    ∃ i n, (scalar k).ty = .int i ∧ k.width = 8 * n ∧
      scalarSize .x86_64_linux (.int i) = some n ∧ i ≠ .bool ∧ i.isBits = false ∧
      LeanCFrontend.Target.x86_64_linux.isSigned i = false := by
  cases k <;> try rename_i i; cases i
  all_goals first
    | exact ⟨.uchar,1,rfl,rfl,rfl,by decide,rfl,rfl⟩
    | exact ⟨.ushort,2,rfl,rfl,rfl,by decide,rfl,rfl⟩
    | exact ⟨.uint,4,rfl,rfl,rfl,by decide,rfl,rfl⟩
    | exact ⟨.ulong,8,rfl,rfl,rfl,by decide,rfl,rfl⟩

private theorem to_scalar {k : Scalar} (v : BitVec k.width) (lp : LP64 w) :
    let converts := ToAbi w.program.target (w.program.comps f.act.unit) (w.program.enums f.act.unit)
      f.mem (scalar k).ty (.int v.toNat)
    converts f.mem (.mk _ v) ∧ ∀ {m a}, converts m a → m = f.mem ∧ a = .mk _ v := by
  dsimp only
  obtain ⟨i,n,ty,width,size,_⟩ := layout k
  rw [show w.program.target = .x86_64_linux from lp,ty]
  generalize k.width = d at width v
  subst d
  have eq : BitVec.ofInt (8 * n) v.toNat = v := by simp
  constructor
  · simpa only [eq] using (ToAbi.int (cs := w.program.comps f.act.unit)
      (es := w.program.enums f.act.unit) (m := f.mem) (v := v.toNat) size)
  · intro m a h
    cases h with
    | int sz =>
      cases size.symm.trans sz
      exact ⟨rfl,by rw [eq]⟩

private theorem convert (p : Packed ps) (lp : LP64 w) :
    let converts := ToAbiList w.program.target (w.program.comps f.act.unit)
      (w.program.enums f.act.unit) f.mem ((cTypes ps).zip (rawValues p))
    converts f.mem (encoded p) ∧ ∀ {m a}, converts m a → m = f.mem ∧ a = encoded p := by
  induction p with
  | nil => exact ⟨.nil,fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | @cons k ks v rest ih =>
    obtain ⟨one,only⟩ := to_scalar (k := k) (f := f) v lp
    refine ⟨.cons one ih.1, ?_⟩
    intro m a h
    cases h with
    | cons first tail =>
      obtain ⟨rfl,rfl⟩ := only first
      obtain ⟨rfl,rfl⟩ := ih.2 tail
      exact ⟨rfl,rfl⟩

/-- The argument expressions evaluate to values that decode to the source arguments. -/
def ActualArgs (w : World) (f : Store) (es : List Expr) (xs : Values ps) : Prop :=
  ∃ p : Packed ps, decode p = xs ∧ es.map (·.ty.ty) = cTypes ps ∧
    Arguments w f (es.map RExpr.src) (rawValues p)

theorem ActualArgs.nil : ActualArgs w f [] .nil := ⟨.nil,rfl,rfl,.nil⟩

theorem ActualArgs.cons {k : Scalar} {x : k.denote} {e : Expr} {es : List Expr} {xs : Values ps}
    (head : ScalarValue w f e k x) (tail : ActualArgs w f es xs) :
    ActualArgs w f (e :: es) (.cons x xs) := by
  obtain ⟨v,bits,rfl⟩ := head
  obtain ⟨p,rfl,ty,args⟩ := tail
  exact ⟨.cons v p,rfl,by simp only [List.map_cons,ty,bits.type]; rfl,.cons bits.val args⟩

theorem ActualArgs.callArgs {es : List Expr} {xs : Values ps} (lp : LP64 w)
    (h : ActualArgs w f es xs) :
    ∃ p : Packed ps, decode p = xs ∧ CallArgs w f es.toArray (cTypes ps) (rawValues p) (encoded p) := by
  obtain ⟨p,rfl,ty,args⟩ := h
  obtain ⟨abi,only⟩ := convert (f := f) p lp
  refine ⟨p,rfl,by simpa using ty,by simpa using args,?_,?_,abi,only,?_⟩
  · clear abi only args ty
    induction p with
    | nil => simp [rawValues]
    | cons v rest ih =>
      intro x mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨_,rfl⟩
      exact ih _ later
  · intro t mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,_,ty,_⟩ := layout k
    exact ⟨i,ty⟩
  · clear abi only args ty
    induction p <;> simp_all [rawValues,encoded]

/-- A unit operation returns no ABI value. For a scalar, send its declared width. -/
def replyAbi : (r : Option Scalar) → (output r).denote → Option AbiVal
  | none, _ => none
  | some k, x => some (.mk k.width (.ofNat k.width (k.toBits x)))

/-- The C expression value that fills the pending call's hole. -/
def replyVal : (r : Option Scalar) → (output r).denote → Val
  | none, _ => .void
  | some k, x => .int (k.toBits x)

private theorem of_scalar {k : Scalar} (v : BitVec k.width) (lp : LP64 w) :
    let converts := OfAbiRet w.program (w.program.comps f.act.unit) (w.program.enums f.act.unit)
      f.mem (scalar k).ty.nonAtomic (some (.mk _ v))
    converts f.mem (.int v.toNat) ∧ ∀ {m a}, converts m a → m = f.mem ∧ a = .int v.toNat := by
  dsimp only
  obtain ⟨i,n,ty,width,size,notBool,ordinary,unsigned⟩ := layout k
  rw [ty]
  generalize k.width = d at width v
  subst d
  constructor
  · apply OfAbiRet.val
    rw [show w.program.target = .x86_64_linux from lp]
    change OfAbi _ _ _ _ (.int i) _ _ _
    simpa only [unsigned, Bool.false_eq_true, ite_false] using (OfAbi.int
      (cs := w.program.comps f.act.unit) (es := w.program.enums f.act.unit)
      (m := f.mem) (v := v) notBool ordinary size)
  · intro m a h
    cases h with
    | val h =>
      rw [show w.program.target = .x86_64_linux from lp] at h
      generalize hb : AbiVal.mk _ v = b at h
      change OfAbi _ _ _ _ (.int i) b _ _ at h
      cases h with
      | int _ _ sz =>
        cases size.symm.trans sz
        cases hb
        exact ⟨rfl,by simp [unsigned]⟩
      | bool => contradiction

theorem reply_conversion (r : Option Scalar) (x : (output r).denote) (lp : LP64 w) :
    let converts := OfAbiRet w.program (w.program.comps f.act.unit) (w.program.enums f.act.unit)
      f.mem (retType r).ty.nonAtomic (replyAbi r x)
    converts f.mem (replyVal r x) ∧ ∀ {m a}, converts m a → m = f.mem ∧ a = replyVal r x := by
  cases r with
  | none => exact ⟨.void,fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | some k =>
    have h := of_scalar (f := f) (k := k) (.ofNat k.width (k.toBits x)) lp
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (k.toBits_lt x)] at h
    exact h

end LeanGen.VerifiedCCde.Effects
