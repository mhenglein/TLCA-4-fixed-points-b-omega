import Compare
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

#print axioms TBeta.no_fix_xr
#print axioms TBeta.no_fix_var
#print axioms TBeta.church_rosser
#print axioms TLCA4.open_no_fix
#print axioms TLCA4.word_criterion
#print axioms TLCA4.compare_words
#print axioms TLCA4.distinct_depths
