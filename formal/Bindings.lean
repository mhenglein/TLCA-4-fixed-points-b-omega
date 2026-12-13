import Statman

/-! Resolve a de Bruijn index using the binders along its full address. -/

set_option autoImplicit false
namespace TLCA4.Boehm

open LeanJudge

/-- Bound variables use levels counted from the outermost binder, starting at 0.
    Free indices are numbered relative to the original context. -/
inductive Reference where
  | special
  | free (index : Nat)
  | bound (level : Nat)
  deriving DecidableEq, Repr

def resolve (depth : Nat) : Option Nat → Reference
  | none => .special
  | some i => if i < depth then .bound (depth - 1 - i) else .free (i - depth)

/-- Read the head variable at an address, carrying all enclosing binders
    into a child. Bottom and missing nodes have no head variable. -/
def binding : (List Nat → Cell) → Nat → List Nat → Option Reference
  | tr, depth, [] =>
    match tr [] with
    | .node n y _ => some (resolve (depth + n) y)
    | _ => none
  | tr, depth, i :: p =>
    match tr [] with
    | .node n _ _ => binding (fun q => tr (i :: q)) (depth + n) p
    | _ => none

theorem unary_binding (y : Option Nat) (depth n : Nat) :
    binding (unary y) depth (List.replicate n 0) = some (resolve depth y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, binding, unary]
    exact ih

/-- Every head of the closed tree refers to the same binder at level zero. -/
theorem statman_binding (n : Nat) :
    binding (bt (Y statman)) 0 (List.replicate n 0) = some (.bound 0) := by
  rw [statman_closed]
  cases n with
  | zero => rfl
  | succ n =>
    rw [List.replicate_succ, binding, closedSpine]
    exact unary_binding (some 0) 1 n

/-- In λa. a v the child index 0 means a. Index k+1 means free variable k.
    This also tests the difference between a subtree in its original context
    and the same syntax considered as a term in an empty context. -/
theorem scope_control (i : Nat) :
    binding (bt (.lam (.app (.var 0) (.var i)))) 0 [0] =
      some (match i with | 0 => .bound 0 | k+1 => .free k) := by
  have h : Reaches (.lam (.app (.var 0) (.var i))) 1 (some 0) [.var i] :=
    ⟨_, .refl _, .lam (.app _ (.var 0))⟩
  have v : Reaches (.var i) 0 (some i) [] := ⟨_, .refl _, .var i⟩
  have sub : (fun p => bt (.lam (.app (.var 0) (.var i))) (0 :: p)) = bt (.var i) :=
    funext (fun p => child h 0 p)
  rw [binding, root h]
  change binding (fun p => bt (.lam (.app (.var 0) (.var i))) (0 :: p)) 1 [] = _
  rw [sub, binding, root v]
  cases i <;> simp [resolve]

end TLCA4.Boehm
