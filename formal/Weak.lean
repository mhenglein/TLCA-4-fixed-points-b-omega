import Bridge
import Statman

/-! Weak steps, ordinary beta steps, and a witness at the boundary. -/

set_option autoImplicit false
namespace TLCA4.Weak

open Papers.arxiv_2609_21765 Bridge
open Relation (ReflTransGen)
universe v
variable {V : Type v}

/-- The two directed nonexistence results follow from Imamura's stronger result. -/
theorem bm_directed (x : V) {t : CombTerm ↥bmBasis V} (ht : t.XFree x)
    {r : Nat} (hr : 1 ≤ r) :
    ¬ ReflTransGen (WeakRed bmBasis) (t.app (.var x))
        ((CombTerm.var x).iterApp r (t.app (.var x))) :=
  fun h => bm_not_weakEq_iterApp_var x ht hr (WeakEq.of_reflTransGen h)

theorem bmi_directed (x : V) {t : BMI V} (ht : t.XFree x) {r : Nat} (hr : 1 ≤ r) :
    ¬ ReflTransGen (WeakRed bmiBasis) (t.app (.var x))
        ((CombTerm.var x).iterApp r (t.app (.var x))) :=
  fun h => bmi_not_weakEq_iterApp_var x ht hr (WeakEq.of_reflTransGen h)

-- Contraction is defined upstream on the whole alphabet, after erasing
-- basis membership proofs. Interpret that entire alphabet for this lemma.
private def raw : CombTerm CombConst V → LambdaTerm V
  | .var y => .fvar y
  | .app a b => .app (raw a) (raw b)
  | .const .B => .combB
  | .const .I => .combI
  | .const .M => .combM
  | .const .C => .abs (.abs (.abs (.app (.app (.bvar 2) (.bvar 0)) (.bvar 1))))
  | .const .W => .abs (.abs (.app (.app (.bvar 1) (.bvar 0)) (.bvar 0)))

private theorem raw_agrees (t : BMI V) :
    raw (t.mapConst Subtype.val) = toLambdaBMI t := by
  induction t with
  | var => rfl
  | const a =>
    obtain ⟨a, ha⟩ := a
    rcases mem_bmiBasis_iff.mp ha with rfl | rfl | rfl <;> rfl
  | app _ _ ih₁ ih₂ =>
    simp only [CombTerm.mapConst_app, raw, toLambdaBMI, ih₁, ih₂]

private theorem shift_raw (t : CombTerm CombConst V) (k : Nat) :
    (raw t).shift1 k = raw t := by
  induction t with
  | var => rfl
  | const a => cases a <;> rfl
  | app _ _ ih₁ ih₂ => simp only [raw, LambdaTerm.shift1, ih₁, ih₂]

private theorem subst_raw (t : CombTerm CombConst V) (k : Nat) (s : LambdaTerm V) :
    (raw t).subst k s = raw t := by
  induction t with
  | var => rfl
  | const a => cases a <;> rfl
  | app _ _ ih₁ ih₂ => simp only [raw, LambdaTerm.subst, ih₁, ih₂]

private theorem raw_contract {s t : CombTerm CombConst V} (h : Contraction s t) :
    ReflTransGen BetaStep (raw s) (raw t) := by
  open LambdaTerm in
    cases h with
    | i => exact .single (.beta ..)
    | m => exact .single (.beta ..)
    | b a b c =>
      refine .head (.appLeft (.appLeft (.beta ..))) ?_
      simp [subst, shift_raw]
      refine .head (.appLeft (.beta ..)) ?_
      simp [subst, shift_raw, subst_raw]
      refine .head (.beta ..) ?_
      simp [subst, subst_raw, raw]
      exact .refl
    | c a b c =>
      refine .head (.appLeft (.appLeft (.beta ..))) ?_
      simp [subst, shift_raw]
      refine .head (.appLeft (.beta ..)) ?_
      simp [subst, shift_raw, subst_raw]
      refine .head (.beta ..) ?_
      simp [subst, subst_raw, raw]
      exact .refl
    | w a b =>
      refine .head (.appLeft (.beta ..)) ?_
      simp [subst, shift_raw]
      refine .head (.beta ..) ?_
      simp [subst, subst_raw, raw]
      exact .refl

theorem simulate {s t : BMI V} (h : WeakRed bmiBasis s t) :
    ReflTransGen BetaStep (toLambdaBMI s) (toLambdaBMI t) := by
  induction h with
  | root hc =>
    rw [← raw_agrees, ← raw_agrees]
    exact raw_contract hc
  | appLeft _ ih =>
    simp only [toLambdaBMI]
    exact ih.lift (fun a => LambdaTerm.app a _) (fun _ _ h => BetaStep.appLeft h)
  | appRight _ ih =>
    simp only [toLambdaBMI]
    exact ih.lift (fun a => LambdaTerm.app _ a) (fun _ _ h => BetaStep.appRight h)

theorem simulate_many {s t : BMI V} (h : ReflTransGen (WeakRed bmiBasis) s t) :
    ReflTransGen BetaStep (toLambdaBMI s) (toLambdaBMI t) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (simulate hs)

theorem weak_to_beta {s t : BMI V} (h : WeakEq bmiBasis s t) :
    BetaEq (toLambdaBMI s) (toLambdaBMI t) := by
  induction h with
  | rel _ _ hs => exact Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ (simulate hs)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem beta_to_betaEta {s t : LambdaTerm V} (h : BetaEq s t) : BetaEtaEq s t := by
  induction h with
  | rel _ _ hs => exact .rel _ _ (.beta hs)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The inclusion is strict already at B I I and I. -/
theorem bii_gap (x : V) :
    BetaEq (toLambdaBMI (bIITerm : BMI V))
      (toLambdaBMI (CombTerm.bconst .I i_mem_bmiBasis : BMI V)) ∧
    ¬ WeakEq bmiBasis (bIITerm : BMI V) (.bconst .I i_mem_bmiBasis) :=
  ⟨bii_betaEq_i, fun h => bii_traceInv_ne_i x (traceInv_eq_of_weakEq_bmi x h)⟩

/-- All finite approximations to the infinite unary x tree are reached by
    actual beta reductions. They do not give even one beta-eta equation. -/
theorem statman_boundary (x : V) :
    (∀ n : Nat, ∃ z : BMI V, ReflTransGen BetaStep
      (toLambdaBMI (statmanTermBMI.app (.var x)))
      (toLambdaBMI ((CombTerm.var x).iterApp n z))) ∧
    ¬ BetaEtaEq (toLambdaBMI (statmanTermBMI.app (.var x)))
      (toLambdaBMI ((CombTerm.var x).app (statmanTermBMI.app (.var x)))) := by
  constructor
  · intro n
    obtain ⟨z, h⟩ := statmanTerm_reduces_iterApp x n
    exact ⟨z, simulate_many h⟩
  · exact no_betaEta x (statmanTermBMI_closed x) (r := 1) (Nat.le_refl _)

/-- The lifted DeepMind term is definitionally the same B M (B (B M) B).
    The only free variable is x, so we can give it any free code. -/
theorem statman_boehm (ρ : V → Option Nat) (x : V) :
    let tx := statmanTermBMI.app (.var x)
    let rhs := (CombTerm.var x).app tx
    Boehm.bt (atZero ρ tx) = Boehm.unary (ρ x) ∧
    Boehm.bt (atZero ρ tx) = Boehm.bt (atZero ρ rhs) ∧
    ¬ BetaEtaEq (toLambdaBMI tx) (toLambdaBMI rhs) := by
  have same : atZero ρ statmanTermBMI = LeanJudge.Y Boehm.statman := rfl
  refine ⟨?_, ?_, (statman_boundary x).2⟩
  · rw [app_code, var_code, same]
    exact Boehm.statman_unary _
  · rw [app_code, app_code, app_code, var_code, same]
    exact (Boehm.statman_boundary _).1

end TLCA4.Weak
