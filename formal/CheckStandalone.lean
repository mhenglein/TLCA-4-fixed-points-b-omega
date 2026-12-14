import Bindings
import TBeta.Corollaries
import TBeta.Restate
import TBeta.Control

set_option autoImplicit false
open LeanJudge TBeta TLCA4

-- Both modalities, all positive powers and an arbitrary open parameter term.
example (e : Bool) (t : Term) (h : Param t) (r : Nat) (hr : 0 < r) :
    ¬ Conv e (.app t .x) (xp r (.app t .x)) := open_no_fix e h hr

-- This is a witness even at two unrelated parameter indices.
example (e : Bool) : ∃ t, Param t ∧ Conv e (.app t .x)
    (.app (.var 7) (.app (.var 2) (.app t .x))) :=
  (word_criterion e [some 7, some 2]).mpr (by simp)

-- Inserting x between these same heads prevents every solution.
example (e : Bool) (t : Term) (h : Param t) :
    ¬ Conv e (.app t .x) (.app (.var 7) (.app .x (.app (.var 2) (.app t .x)))) :=
  mixed_no_fix e h (w := [some 7, none, some 2]) (by simp)

example (e : Bool) : ¬ ∃ t, Param t ∧ Conv e
    (.app (.var 2) (.app t .x)) (.app (.var 7) (.app t .x)) := by
  rw [show (∃ t, Param t ∧ Conv e (.app (.var 2) (.app t .x)) (.app (.var 7) (.app t .x))) ↔
    Compatible [some 2] [some 7] from compare_words e [some 2] [some 7]]
  simp [Compatible]

-- Check both directions at the boundary, independently of the implementation of copies.
example (e : Bool) : ∃ t, Param t ∧ Conv e (.app t .x) (.app t .x) :=
  (word_criterion e []).mpr (by simp)

example (e : Bool) (t : Term) (ht : Param t) (w : Word)
    (h : Conv e (.app t .x) (wrap w (.app t .x))) : w.count none = 0 :=
  return_count_zero ht h

example (e : Bool) : ¬ ∃ t, Param t ∧ Conv e (.app t .x)
    (wrap [none, some 7, none, some 7] (.app t .x)) :=
  fun h => (word_criterion e _).mp h (by simp)

namespace Controls
open TLCA4.Boehm

-- A genuine bottom node. The only β step of Ω = M M returns Ω itself.
private def loopTerm : Term := .app Atom.M.term Atom.M.term

private theorem loop_step {u : Term} (h : Step false loopTerm u) : u = loopTerm := by
  have stuck : ∀ {v}, ¬ Step false Atom.M.term v := by
    intro v s
    cases s with
    | root r => cases r
    | lam s =>
      cases s with
      | root r => cases r
      | appL _ s => cases s with | root r => cases r
      | appR _ s => cases s with | root r => cases r
  cases h with
  | root r => cases r; rfl
  | appL _ s | appR _ s => exact False.elim (stuck s)

private theorem loop_reds {t u : Term} (h : Reds false t u) (e : t = loopTerm) :
    u = loopTerm := by
  induction h with
  | refl => exact e
  | step s _ ih => subst e; exact ih (loop_step s)

theorem bottom_control :
    bt loopTerm [] = .bottom ∧ ∀ i p, bt loopTerm (i :: p) = .outside := by
  apply unsolvable
  rintro d y args ⟨_, r, hn⟩
  rw [loop_reds r rfl] at hn
  cases hn with | app _ b => cases b

-- λa. a x Ω. The first child is x, the second is bottom, the third is absent.
private def branch : Term := .lam (.app (.app (.var 0) .x) loopTerm)

theorem branch_control :
    bt branch [] = .node 1 (some 0) 2 ∧
    bt branch [0] = .node 0 none 0 ∧
    bt branch [1] = .bottom ∧ bt branch [2] = .outside := by
  have h : Reaches branch 1 (some 0) [.x, loopTerm] :=
    ⟨_, .refl _, .lam (.app _ (.app _ (.var 0)))⟩
  refine ⟨root h, ?_, ?_, ?_⟩
  · rw [child h]
    exact root (t := .x) (d := 0) (y := none) (args := []) ⟨_, .refl _, .x⟩
  · rw [child h]; exact bottom_control.1
  · rw [child h]; rfl

-- Check the literal terms without using the definitions of the theorem's endpoints.
example :
    let t := Term.app (Y statman) .x
    bt t = bt (.app .x t) ∧ ¬ Conv true t (.app .x t) :=
  statman_boundary none

example (n : Nat) : bt (.app (Y statman) .x) (List.replicate n 0) = .node 0 none 1 := by
  change bt (.app (Y statman) (head none)) _ = _
  rw [statman_unary, unary_depth]

example (p : List Nat) : bt (.app (Y statman) .x) (0 :: 1 :: p) = .outside := by
  change bt (.app (Y statman) (head none)) _ = _
  rw [statman_unary]
  rfl
end Controls

#print axioms TLCA4.Boehm.bt_beta
#print axioms TLCA4.Boehm.root
#print axioms TLCA4.Boehm.child
#print axioms TLCA4.Boehm.unsolvable
#print axioms TLCA4.Boehm.unary_depth
#print axioms TLCA4.Boehm.unary_iff
#print axioms TLCA4.Boehm.alive_iff
#print axioms TLCA4.Boehm.statman_unary
#print axioms TLCA4.Boehm.statman_boundary
#print axioms TLCA4.Boehm.statman_closed
#print axioms TLCA4.Boehm.statman_binding
#print axioms TLCA4.Boehm.scope_control
#print axioms Controls.bottom_control
#print axioms Controls.branch_control
#print axioms TBeta.no_fix_xr
#print axioms TBeta.no_fix_var
#print axioms TBeta.church_rosser
#print axioms TLCA4.return_count_zero
#print axioms TLCA4.copies_eq
#print axioms TLCA4.open_no_fix
#print axioms TLCA4.word_criterion
#print axioms TLCA4.compare_words
#print axioms TLCA4.distinct_depths
