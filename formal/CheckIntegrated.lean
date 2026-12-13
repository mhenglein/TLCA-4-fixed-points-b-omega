import Words
import CheckStandalone

set_option autoImplicit false
open Papers.arxiv_2609_21765 TLCA4 TLCA4.Bridge TLCA4.Heads
open Relation (ReflTransGen)

-- Fix the intended signatures independently of the proof bodies.
example (x : Nat) (Y : BM Nat) (h : Y.Closed) :
    ¬ WeakEq bmBasis (Y.app (.var x)) ((CombTerm.var x).app (Y.app (.var x))) :=
  bm_not_weakEq_iterApp_var x (h x) (r := 1) (Nat.le_refl _)

example (x : Nat) (Y : BMI Nat) (h : Y.XFree x) :
    ¬ ReflTransGen (WeakRed bmiBasis) (Y.app (.var x))
      ((CombTerm.var x).app (Y.app (.var x))) :=
  Weak.bmi_directed x h (r := 1) (Nat.le_refl _)

example (V : Type) : ¬ BMIBetaEtaFixedPointProblem V := problem_5_1 V

example (x : Nat) (Y : BMI Nat) (h : Y.XFree x) (r : Nat) (hr : 1 ≤ r) :
    ¬ BetaEtaEq (.app (toLambdaBMI Y) (.fvar x))
      (toLambdaBMI ((CombTerm.var x).iterApp r (Y.app (.var x)))) :=
  no_betaEta x h hr

-- A mixed word with x in the middle, and one without it.
example : ¬ Solves (LamEq true) (0 : Nat) [7,0,2] := by
  rw [(classification (0 : Nat) [7,0,2]).2.2.2.2.2]
  simp

example : Solves (ReflTransGen (WeakRed bmBasis)) (0 : Nat) [7,2] :=
  construct 0 _ (by simp)

-- The pointwise fixed point is two contractions, with the same argument
-- on the right. This checks the spelling of M (= omega) and B directly.
example (x : Nat) : ReflTransGen (WeakRed bmiBasis)
    (nonuniformFix x) ((CombTerm.var x).app (nonuniformFix x)) :=
  .head (WeakRed.m m_mem_bmiBasis (nonuniformArg x))
    (.single (WeakRed.b b_mem_bmiBasis (.var x) (.bconst .M m_mem_bmiBasis) (nonuniformArg x)))

#print axioms Papers.arxiv_2609_21765.traceInv_eq_of_weakEq_bmi
#print axioms Papers.arxiv_2609_21765.bmi_px_trace_second_strictMono
#print axioms Papers.arxiv_2609_21765.bmi_not_weakEq_iterApp_var
#print axioms Papers.arxiv_2609_21765.bm_not_weakEq_iterApp_var
#print axioms Papers.arxiv_2609_21765.bmi_no_fixedPointCombinator
#print axioms Papers.arxiv_2609_21765.bm_no_fixedPointCombinator
#print axioms Papers.arxiv_2609_21765.nonuniformFix_reflTransGen_iterApp
#print axioms Papers.arxiv_2609_21765.statmanTerm_reduces_iterApp
#print axioms TLCA4.Bridge.encode_shift
#print axioms TLCA4.Bridge.encode_subst
#print axioms TLCA4.Bridge.project
#print axioms TLCA4.Bridge.depth_eq
#print axioms TLCA4.Bridge.no_beta
#print axioms TLCA4.Bridge.no_betaEta
#print axioms TLCA4.Bridge.bm_no_lambda
#print axioms TLCA4.Bridge.problem_5_1
#print axioms TLCA4.Weak.bm_directed
#print axioms TLCA4.Weak.bmi_directed
#print axioms TLCA4.Weak.simulate
#print axioms TLCA4.Weak.weak_to_beta
#print axioms TLCA4.Weak.beta_to_betaEta
#print axioms TLCA4.Weak.bii_gap
#print axioms TLCA4.Weak.statman_boundary
#print axioms TLCA4.Weak.statman_boehm
#print axioms TLCA4.Heads.impossible
#print axioms TLCA4.Heads.construct
#print axioms TLCA4.Heads.classification
