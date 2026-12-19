import LeanGen.VerifiedCCde.Preservation.Invocation
import LeanGen.VerifiedCCde.Preservation.FunctionTable

/-! Flatten the typed Cde arguments into the scalar and pointer operands of an internal C call. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Native (Actual)
open VerifiedCC.Spike (AByte)

inductive Argument where
  | num (k : Cde.Scalar) (z : Nat) (fits : z < 2 ^ k.width)
  | address (k : Cde.Scalar) (data off : Nat)

namespace Argument

def type : Argument → QualType
  | .num k .. => scalar k
  | .address k .. => ptr (scalar k)

def size : Argument → Nat
  | .num k .. => bytes k
  | .address .. => 8

def chunk : Argument → Chunk
  | .num k .. => .int (bytes k) false
  | .address .. => .ptr

def value : Argument → Val
  | .num _ z _ => .int z
  | .address _ b off => .ptr (.blk b off)

def encoded : Argument → List AByte
  | .num k z _ => (bytesOfInt (bytes k) z).map AByte.int
  | .address _ b off => (List.range 8).map (fun i => .frag (.blk b off) i)

def formalAt (a : Argument) (i : Nat) : Param :=
  { var := parameterAt i a.type a.size, incoming := a.type }

def params : Nat → List Argument → List Param
  | _, [] => []
  | i, a :: as => a.formalAt i :: params (i+1) as

theorem enc (a : Argument) : Encoding a.chunk a.value a.encoded := by
  cases a with
  | num _ _ fit => exact .integer (by rw [bytes_width]; exact fit)
  | address => exact .pointer _

end Argument

/-- The caller's memory describes the values observed through a slice,
including an interior row of a larger allocation. -/
def SliceCells (m : Mem) (data off : Nat) (k : Cde.Scalar) (xs : Array k.denote) :=
  m.isAlive data ∧ ∀ j : Fin xs.size, ∃ z, Represents k xs[j] z ∧
    Encoded m data (off + j.val * bytes k) (.int (bytes k) false) (bytes k) (.int z)

inductive Packet (m : Mem) : List Actual → List Argument → Prop where
  | nil : Packet m [] []
  | scalar {k : Cde.Scalar} {x : k.denote} {n xs as} (rep : Represents k x n) :
    Packet m xs as → Packet m (.scalar k x :: xs) (.num k n rep.1 :: as)
  | array {k : Cde.Scalar} {x : Array k.denote} {b off xs as} (fit : x.size < 2 ^ 64) :
    SliceCells m b off k x → Packet m xs as →
    Packet m (.array k x :: xs) (.num .u64 x.size fit :: .address k b off :: as)

variable {w : World} {f : Store} {args : List Actual} {as : List Argument} {es : List Expr}
    {env : Cde.Dim.Env} {s t : Context} {R S : Relation env}

theorem Passed.packet (h : Passed w f args es) :
    ∃ as, Packet f.mem args as ∧ es.map (·.ty) = as.map Argument.type ∧
      Arguments w f (es.map RExpr.src) (as.map Argument.value) := by
  induction h with
  | nil => exact ⟨[],.nil,rfl,.nil⟩
  | scalar val _ ih =>
    obtain ⟨as,tail,tys,vs⟩ := ih
    obtain ⟨bits,dt,eq⟩ := val
    refine ⟨_,.scalar ⟨bits.isLt,eq⟩ tail,?_,.cons dt.val vs⟩
    rw [List.map_cons,dt.type,tys]
    rfl
  | @array k n x a b xs es dim slice _ ih =>
    obtain ⟨as,tail,tys,vs⟩ := ih
    obtain ⟨data,off,ptr,alive,cells⟩ := slice
    obtain ⟨x,rfl⟩ := x
    refine ⟨_,.array dim.fits (b := data) (off := off) ⟨alive,?_⟩ tail,?_,
      .cons dim.val (.cons ptr.val vs)⟩
    · exact cells
    · rw [List.map_cons,List.map_cons,dim.type,ptr.type,tys]
      rfl

theorem Packet.passable (h : Packet f.mem args as) :
    ∀ v ∈ as.map Argument.value, Passable f.mem v := by
  induction h with
  | nil => simp
  | scalar rep _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | rest
    · exact fun h => nomatch h
    · exact ih _ rest
  | array fit el _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | rest
    · exact fun h => nomatch h
    rcases List.mem_cons.mp rest with rfl | rest
    · exact el.1
    · exact ih _ rest

theorem Formals.params (h : Formals env R s args S t) {m : Mem} (p : Packet m args as) :
    t.params.toList = s.params.toList ++ Argument.params s.params.size as := by
  induction h generalizing as with
  | nil => cases p; simp [Argument.params]
  | scalar _ ih =>
    cases p with
    | scalar _ tail =>
      rw [ih tail]
      simp only [pushParam,Array.size_push,Array.toList_push,List.append_assoc,List.singleton_append]
      rfl
  | array _ _ ih =>
    cases p with
    | array _ _ tail =>
      rw [ih tail]
      simp only [pushArray,pushParam,formal,Array.size_push,Array.toList_push,List.append_assoc,List.singleton_append]
      rfl

theorem Argument.incoming (as : List Argument) (i : Nat) :
    (params i as).map (·.incoming) = as.map type := by
  induction as generalizing i with
  | nil => rfl
  | cons a as ih => exact congrArg (List.cons a.type) (ih (i+1))

end LeanGen.VerifiedCCde.Preservation
