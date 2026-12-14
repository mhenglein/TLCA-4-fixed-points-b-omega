import Weak

/-! One and two chains over any variable type. The witness uses only
    forward weak reduction, B, M and the letters of the required suffix. -/

set_option autoImplicit false
namespace TLCA4.Heads

open Papers.arxiv_2609_21765 Bridge Weak
open Relation (ReflTransGen)
universe v
variable {V : Type v}

def prepend {C : Type} : List V → CombTerm C V → CombTerm C V
  | [], t => t
  | a :: w, t => .app (.var a) (prepend w t)

theorem encode_prepend (ρ : V → Option Nat) (w : List V) (t : BMI V) :
    atZero ρ (prepend w t) = wrap (w.map ρ) (atZero ρ t) := by
  induction w <;> simp_all only [prepend, app_code, var_code, List.map_nil, List.map_cons, wrap]

private theorem avoids {e : Bool} {x : V} {t : BMI V} (ht : t.XFree x) {w : List V}
    (h : ∀ ρ, LeanJudge.Conv e (atZero ρ (t.app (.var x)))
      (wrap (w.map ρ) (atZero ρ (t.app (.var x))))) : x ∉ w := by
  obtain ⟨f, hx, p⟩ := isolate x ht
  have c := h f
  rw [app_code, var_code, hx] at c
  exact fun hw => mixed_no_fix e p (List.mem_map.mpr ⟨x, hw, hx⟩) c

theorem impossible (e : Bool) (x : V) {t : BMI V} (ht : t.XFree x)
    {w : List V} (hw : x ∈ w) :
    ¬ LamEq e (t.app (.var x)) (prepend w (t.app (.var x))) :=
  fun h => avoids (e := e) ht (fun ρ => by rw [← encode_prepend]; exact project ρ h) hw

/-- Cancel in every projection. One map distinguishes the current heads,
    and the empty-word case can still use the map isolating x. -/
theorem necessary_named {e : Bool} {x : V} {t : BMI V} (ht : t.XFree x) (p q : List V)
    (h : LamEq e (prepend p (t.app (.var x))) (prepend q (t.app (.var x)))) :
    ∃ w, x ∉ w ∧ (q = p ++ w ∨ p = q ++ w) := by
  classical
  let image (ρ : V → Option Nat) (w : List V) := wrap (w.map ρ) (atZero ρ (t.app (.var x)))
  let R (u v : List V) := ∀ ρ, LeanJudge.Conv e (image ρ u) (image ρ v)
  refine compatible_of_cancel R (fun eq ρ => (eq ρ).symm) (avoids ht) ?_ p q ?_
  · intro a b u v eq
    have step (ρ : V → Option Nat) := cancel (a := ρ a) (b := ρ b) (eq ρ)
    let f : V → Option Nat := fun y => if y = a then none else some 0
    exact ⟨by simpa [f, eq_comm] using (step f).1, fun ρ => (step ρ).2⟩
  · intro ρ
    simpa only [encode_prepend] using project ρ h

abbrev BM (V : Type v) := CombTerm ↥bmBasis V

private def B : BM V := .bconst .B b_mem_bmBasis
private def M : BM V := .bconst .M m_mem_bmBasis

/-- Build a nonempty composition and verify freshness and action together. -/
private theorem chain (x a : V) (w : List V) (h : x ∉ a :: w) :
    ∃ f : BM V, f.XFree x ∧ ∀ t, ReflTransGen (WeakRed bmBasis) (f.app t) (prepend (a :: w) t) := by
  induction w generalizing a with
  | nil => exact ⟨.var a, by simpa [ne_comm] using h, fun _ => .refl⟩
  | cons b w ih =>
    rw [List.mem_cons, not_or] at h
    obtain ⟨g, hg, action⟩ := ih b h.2
    refine ⟨(B.app (.var a)).app g, ?_, fun t => ?_⟩
    · simp [B, CombTerm.bconst_def, Ne.symm h.1, hg]
    · exact .head (WeakRed.b b_mem_bmBasis _ g t) (WeakRed.reflTransGen_appRight (action t))

/-- When x is absent the witness uses no I. The empty string needs zero steps. -/
theorem construct (x : V) (w : List V) (h : x ∉ w) :
    ∃ t : BM V, t.XFree x ∧ ReflTransGen (WeakRed bmBasis)
      (t.app (.var x)) (prepend w (t.app (.var x))) := by
  cases w with
  | nil => exact ⟨B, CombTerm.xFree_const .., .refl⟩
  | cons a w =>
    obtain ⟨f, hf, action⟩ := chain x a w h
    let g := B.app f
    let d := (B.app g).app M
    let t := M.app d
    have ht : t.XFree x := by
      simp [t, d, g, B, M, CombTerm.bconst_def, hf]
    have point : ReflTransGen (WeakRed bmBasis) t (g.app t) :=
      .head (WeakRed.m m_mem_bmBasis d) (.single (WeakRed.b b_mem_bmBasis g M d))
    refine ⟨t, ht, ?_⟩
    exact (WeakRed.reflTransGen_appLeft (v := .var x) point).trans
      (.head (WeakRed.b b_mem_bmBasis f t (.var x)) (action _))

theorem lift_prepend (w : List V) (t : BM V) :
    (prepend w t).liftBasis bmBasis_subset_bmiBasis =
    prepend w (t.liftBasis bmBasis_subset_bmiBasis) := by
  induction w <;> simp_all only [prepend, CombTerm.liftBasis_app, CombTerm.liftBasis_var]

def Solves {C : Type} (R : CombTerm C V → CombTerm C V → Prop) (x : V) (w : List V) : Prop :=
  ∃ t : CombTerm C V, t.XFree x ∧ R (t.app (.var x)) (prepend w (t.app (.var x)))

private theorem change {C : Type} {R S : CombTerm C V → CombTerm C V → Prop}
    {x : V} {w : List V} (h : Solves R x w) (f : ∀ {s t}, R s t → S s t) : Solves S x w :=
  h.imp fun _ ht => ⟨ht.1, f ht.2⟩

private theorem lift_solves {R : BM V → BM V → Prop} {S : BMI V → BMI V → Prop}
    {x : V} {w : List V} (h : Solves R x w)
    (f : ∀ {s t}, R s t → S (s.liftBasis bmBasis_subset_bmiBasis)
      (t.liftBasis bmBasis_subset_bmiBasis)) : Solves S x w := by
  obtain ⟨t, ht, eq⟩ := h
  have h' := f eq
  rw [lift_prepend, CombTerm.liftBasis_app, CombTerm.liftBasis_var] at h'
  exact ⟨_, by simpa only [CombTerm.liftBasis_def, CombTerm.xFree_mapConst_iff] using ht, h'⟩

/-- The weakest requirement and the strongest requirement give the same
    existence test, even though the equivalences themselves differ. -/
theorem classification (x : V) (w : List V) :
    (Solves (ReflTransGen (WeakRed bmBasis)) x w ↔ x ∉ w) ∧
    (Solves (WeakEq bmBasis) x w ↔ x ∉ w) ∧
    (Solves (ReflTransGen (WeakRed bmiBasis)) x w ↔ x ∉ w) ∧
    (Solves (WeakEq bmiBasis) x w ↔ x ∉ w) ∧
    (Solves (LamEq false) x w ↔ x ∉ w) ∧
    (Solves (LamEq true) x w ↔ x ∉ w) := by
  have neg : Solves (LamEq true) x w → x ∉ w := by
    rintro ⟨t, ht, eq⟩ hw
    exact impossible true x ht hw eq
  have beta : Solves (LamEq false) x w → Solves (LamEq true) x w :=
    fun h => change h (fun eq => beta_to_betaEta eq)
  have weak : Solves (WeakEq bmiBasis) x w → Solves (LamEq false) x w :=
    fun h => change h weak_to_beta
  have lift : Solves (WeakEq bmBasis) x w → Solves (WeakEq bmiBasis) x w :=
    fun h => lift_solves h (WeakEq.liftBasis bmBasis_subset_bmiBasis)
  have directed : x ∉ w → Solves (ReflTransGen (WeakRed bmiBasis)) x w :=
    fun hw => lift_solves (construct x w hw) fun eq =>
      eq.lift _ (fun _ _ hr => WeakRed.liftBasis bmBasis_subset_bmiBasis hr)
  have forget {b : Set CombConst} (h : Solves (ReflTransGen (WeakRed b)) x w) :=
    change h (S := WeakEq b) WeakEq.of_reflTransGen
  have need := neg ∘ beta ∘ weak
  have pos := forget ∘ directed
  exact ⟨⟨need ∘ lift ∘ forget, construct x w⟩, ⟨need ∘ lift, forget ∘ construct x w⟩,
    ⟨need ∘ forget, directed⟩, ⟨need, pos⟩, ⟨neg ∘ beta, weak ∘ pos⟩,
    ⟨neg, beta ∘ weak ∘ pos⟩⟩

/-- Even just the forward BM witnesses force every additive score that
    vanishes on successful chains to be a multiple of the x count. -/
theorem additive_returns [DecidableEq V] (x : V) (d : List V → Nat)
    (add : ∀ u v, d (u ++ v) = d u + d v) :
    (∀ w, Solves (ReflTransGen (WeakRed bmBasis)) x w → d w = 0) ↔
      ∀ w, d w = w.count x * d [x] := by
  constructor
  · intro vanish w
    have zero (u : List V) (h : x ∉ u) := vanish u (construct x u h)
    induction w with
    | nil => simpa using zero [] (by simp)
    | cons a w ih =>
      have step : d (a :: w) = d [a] + d w := add [a] w
      by_cases h : a = x
      · subst a; rw [step, ih, List.count_cons_self, Nat.succ_mul, Nat.add_comm]
      · rw [step, ih, zero [a] (by simp [Ne.symm h]), Nat.zero_add, List.count_cons_of_ne h]
  · intro score w h
    rw [score, List.count_eq_zero.mpr ((classification x w).1.mp h), Nat.zero_mul]

private theorem prefix_weak {w : List V} {t : BMI V} (p : List V)
    (h : WeakEq bmiBasis t (prepend w t)) :
    WeakEq bmiBasis (prepend p t) (prepend (p ++ w) t) := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact WeakEq.appRight ih

/-- Two chains over any variable type, for full β and βη conversion. -/
theorem compare_chains (e : Bool) (x : V) (p q : List V) :
    (∃ t : BMI V, t.XFree x ∧ LamEq e (prepend p (t.app (.var x)))
      (prepend q (t.app (.var x)))) ↔ ∃ w, x ∉ w ∧ (q = p ++ w ∨ p = q ++ w) := by
  refine ⟨fun ⟨_, ht, h⟩ => necessary_named ht p q h, ?_⟩
  rintro ⟨w, hw, he⟩
  obtain ⟨t, ht, eq⟩ := (classification x w).2.2.2.1.mpr hw
  have h : WeakEq bmiBasis (prepend p (t.app (.var x))) (prepend q (t.app (.var x))) := by
    rcases he with rfl | rfl
    · exact prefix_weak p eq
    · exact (prefix_weak q eq).symm
  refine ⟨t, ht, ?_⟩
  cases e with
  | false => exact weak_to_beta h
  | true => exact beta_to_betaEta (weak_to_beta h)

end TLCA4.Heads
