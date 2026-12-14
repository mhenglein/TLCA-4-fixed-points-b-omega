import Compare
import Papers.arxiv_2609_21765.Examples

/-!
# From Imamura's question in the Google DeepMind development to Chen's theorem

All operations below are on raw terms. The map on free names need not be
injective. Preservation in the forward direction suffices for separation.
-/

set_option autoImplicit false
namespace TLCA4.Bridge

open LeanJudge TBeta Papers.arxiv_2609_21765
universe v
variable {V : Type v}
abbrev BMI (V : Type v) := CombTerm ↥bmiBasis V

/-- At depth d, a name coded none becomes .x and a name coded some k becomes index k+d. -/
def encode (ρ : V → Option Nat) (d : Nat) : LambdaTerm V → Term
  | .fvar y => match ρ y with
    | none => .x
    | some k => .var (k + d)
  | .bvar i => .var i
  | .app t u => .app (encode ρ d t) (encode ρ d u)
  | .abs t => .lam (encode ρ (d + 1) t)

variable (ρ : V → Option Nat)

theorem encode_shift (t : LambdaTerm V) (c d : Nat) (h : c ≤ d) :
    encode ρ (d+1) (t.shift1 c) = (encode ρ d t).shift 1 c := by
  induction t generalizing c d with
  | fvar y =>
    simp only [LambdaTerm.shift1, encode]
    cases ρ y with
    | none => rfl
    | some k => exact (sh_ge 1 (show c ≤ k+d by omega)).symm
  | bvar i =>
    simp only [LambdaTerm.shift1, encode, Term.shift]
    split <;> split <;> first | rfl | omega
  | app _ _ ihf iha => exact congrArg₂ Term.app (ihf c d h) (iha c d h)
  | abs _ ih => exact congrArg Term.lam (ih (c+1) (d+1) (by omega))

/-- One definition shifts the argument under each binder. The other shifts it
    at the matching index. The hypothesis on s relates these implementations. -/
theorem encode_subst (t s : LambdaTerm V) (a : Term) (i d : Nat) (hi : i ≤ d)
    (hs : encode ρ d s = a.shift i 0) :
    encode ρ d (t.subst i s) = (encode ρ (d+1) t).subst a i := by
  induction t generalizing s i d with
  | fvar y =>
    simp only [LambdaTerm.subst, encode]
    cases ρ y with
    | none => rfl
    | some k => exact (sv_gt a (show i < k + (d+1) by omega)).symm
  | bvar k =>
    simp only [LambdaTerm.subst, encode, Term.subst]
    split
    · exact hs
    · split <;> rfl
  | app _ _ ihf iha =>
    exact congrArg₂ Term.app (ihf s i d hi hs) (iha s i d hi hs)
  | abs _ ih =>
    refine congrArg Term.lam (ih (s.shift1 0) (i+1) (d+1) (by omega) ?_)
    rw [encode_shift ρ s 0 d (by omega), hs]
    exact Term.shift_add a i 1 0 0 (by omega) (by omega)

theorem betaStep {t u : LambdaTerm V} (h : BetaStep t u) (d : Nat) (e : Bool) :
    Step e (encode ρ d t) (encode ρ d u) := by
  induction h generalizing d with
  | beta t s =>
    rw [encode_subst ρ t s (encode ρ d s) 0 d (by omega) (by rw [Term.shift_zero])]
    exact .root (.beta ..)
  | appLeft _ ih => exact .appL _ (ih d)
  | appRight _ ih => exact .appR _ (ih d)
  | abs _ ih => exact .lam (ih _)

theorem betaEtaStep {t u : LambdaTerm V} (h : BetaEtaStep t u) (d : Nat) :
    Step true (encode ρ d t) (encode ρ d u) := by
  induction h generalizing d with
  | beta h => exact betaStep ρ h d true
  | eta t =>
    simp only [encode, encode_shift ρ t 0 d (by omega)]
    exact .root (.eta _)
  | appLeft _ ih => exact .appL _ (ih d)
  | appRight _ ih => exact .appR _ (ih d)
  | abs _ ih => exact .lam (ih _)

theorem convert {R : LambdaTerm V → LambdaTerm V → Prop} {e : Bool}
    (hs : ∀ {t u}, R t u → Step e (encode ρ 0 t) (encode ρ 0 u))
    {t u : LambdaTerm V} (h : Relation.EqvGen R t u) :
    Conv e (encode ρ 0 t) (encode ρ 0 u) := by
  induction h with
  | rel _ _ h => exact .step (hs h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

def atZero (t : BMI V) := encode ρ 0 (toLambdaBMI t)

theorem var_code (y : V) : atZero ρ (.var y) = head (ρ y) := by
  simp only [atZero, toLambdaBMI, encode]; cases ρ y <;> rfl

theorem app_code (t u : BMI V) : atZero ρ (.app t u) = .app (atZero ρ t) (atZero ρ u) := rfl

theorem params {x : V} (free : ∀ y, y ≠ x → ρ y ≠ none)
    {t : BMI V} (ht : t.XFree x) : Param (atZero ρ t) := by
  induction t with
  | const c =>
    obtain ⟨c, hc⟩ := c
    rcases mem_bmiBasis_iff.mp hc with rfl | rfl | rfl <;> constructor
  | var y =>
    rw [var_code]
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (free y ((CombTerm.xFree_var_iff x y).mp ht))
    rw [hk]; exact .var k
  | app f a ihf iha =>
    obtain ⟨hf, ha⟩ := (CombTerm.xFree_app_iff ..).mp ht
    exact .app (ihf hf) (iha ha)

theorem iter_code {x : V} (hx : ρ x = none) (r : Nat) (a : BMI V) :
    atZero ρ ((CombTerm.var x).iterApp r a) = xp r (atZero ρ a) := by
  induction r <;> simp_all only [CombTerm.iterApp_zero, CombTerm.iterApp_succ,
    app_code, var_code, head, xp]

/-- These are the upstream conversion relations, with no restriction on
    terms occurring in the middle of the conversion. -/
def LamEq (e : Bool) (s t : BMI V) : Prop :=
  if e then BetaEtaEq (toLambdaBMI s) (toLambdaBMI t)
  else BetaEq (toLambdaBMI s) (toLambdaBMI t)

theorem project {s t : BMI V} {e : Bool} (h : LamEq e s t) :
    Conv e (atZero ρ s) (atZero ρ t) := by
  cases e with
  | false => exact convert ρ (R := BetaStep) (fun h => betaStep ρ h 0 false) h
  | true => exact convert ρ (R := BetaEtaStep) (fun h => betaEtaStep ρ h 0) h

/-- Only x needs a separate code to test a return or compare powers. -/
theorem isolate (x : V) {t : BMI V} (ht : t.XFree x) :
    ∃ f : V → Option Nat, f x = none ∧ Param (atZero f t) := by
  classical
  let f : V → Option Nat := fun y => if y = x then none else some 0
  exact ⟨f, by simp [f], params f (by intro y hy; simp [f, hy]) ht⟩

theorem depth_eq (e : Bool) (x : V) {t : BMI V} (ht : t.XFree x) (m n : Nat)
    (h : LamEq e ((CombTerm.var x).iterApp m (t.app (.var x)))
      ((CombTerm.var x).iterApp n (t.app (.var x)))) : m = n := by
  obtain ⟨f, hx, p⟩ := isolate x ht
  have c := project f h
  rw [iter_code f hx, iter_code f hx, app_code, var_code, hx] at c
  exact (distinct_depths p m n).mp c

private theorem no_power (e : Bool) (x : V) {t : BMI V} (ht : t.XFree x) {r : Nat} (hr : 1 ≤ r) :
    ¬ LamEq e (t.app (.var x)) ((CombTerm.var x).iterApp r (t.app (.var x))) := by
  intro h
  obtain ⟨f, hx, p⟩ := isolate x ht
  have c := project f h
  rw [iter_code f hx, app_code, var_code, hx] at c
  exact open_no_fix e p hr c

theorem no_beta (x : V) {t : BMI V} (ht : t.XFree x) {r : Nat} (hr : 1 ≤ r) :
    ¬ BetaEq (toLambdaBMI (t.app (.var x)))
      (toLambdaBMI ((CombTerm.var x).iterApp r (t.app (.var x)))) :=
  no_power false x ht hr

theorem no_betaEta (x : V) {t : BMI V} (ht : t.XFree x) {r : Nat} (hr : 1 ≤ r) :
    ¬ BetaEtaEq (toLambdaBMI (t.app (.var x)))
      (toLambdaBMI ((CombTerm.var x).iterApp r (t.app (.var x)))) :=
  no_power true x ht hr

/-- The original smaller alphabet, embedded without changing its application
    tree or its variables. The switch selects ordinary beta or beta-eta. -/
theorem bm_no_lambda (e : Bool) (x : V) {t : CombTerm ↥bmBasis V} (ht : t.XFree x)
    {r : Nat} (hr : 1 ≤ r) :
    ¬ LamEq e ((t.app (.var x)).liftBasis bmBasis_subset_bmiBasis)
      (((CombTerm.var x).iterApp r (t.app (.var x))).liftBasis bmBasis_subset_bmiBasis) := by
  have ht' : (t.liftBasis bmBasis_subset_bmiBasis).XFree x := by
    simpa only [CombTerm.liftBasis_def, CombTerm.xFree_mapConst_iff] using ht
  simp only [CombTerm.liftBasis_iterApp, CombTerm.liftBasis_app, CombTerm.liftBasis_var]
  exact no_power e x ht' hr

/-- Literal negation of the proposition in Google's Examples.lean. -/
theorem problem_5_1 (V : Type v) : ¬ BMIBetaEtaFixedPointProblem V := by
  rintro ⟨⟨x⟩, t, ht, h⟩
  exact no_betaEta x (ht x) (r := 1) (Nat.le_refl _) (h x)

end TLCA4.Bridge
