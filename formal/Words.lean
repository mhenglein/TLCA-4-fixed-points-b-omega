import Weak

/-! The exact border for a string of variable heads, including a
    construction by forward weak reduction using only B, M and parameters. -/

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
  induction w with
  | nil => rfl
  | cons a w ih => rw [prepend, app_code, var_code, ih, List.map_cons, wrap]

theorem impossible (e : Bool) (x : V) {t : BMI V} (ht : t.XFree x)
    {w : List V} (hw : x ∈ w) :
    ¬ LamEq e (t.app (.var x)) (prepend w (t.app (.var x))) := by
  classical
  let f : V → Option Nat := fun y => if y = x then none else some 0
  have hx : f x = none := by simp [f]
  have p := params f (x := x) (by intro y hy; simp [f, hy]) ht
  intro h
  have c := project f h
  rw [encode_prepend, app_code, var_code, hx] at c
  exact mixed_no_fix e p (w := w.map f) (List.mem_map.mpr ⟨x, hw, hx⟩) c

abbrev BM (V : Type v) := CombTerm ↥bmBasis V

private def B : BM V := .bconst .B b_mem_bmBasis
private def M : BM V := .bconst .M m_mem_bmBasis

/-- Composition of a nonempty word needs no identity. -/
private def chain (a : V) : List V → BM V
  | [] => .var a
  | b :: w => .app (B.app (.var a)) (chain b w)

private theorem chain_free (x a : V) (w : List V) (h : x ∉ a :: w) :
    (chain a w).XFree x := by
  induction w generalizing a with
  | nil => simp [chain, Ne.symm (show x ≠ a by simpa using h)]
  | cons b w ih =>
    have hn : x ≠ a := fun he => h (he ▸ List.Mem.head _)
    have h' : x ∉ b :: w := fun m => h (List.Mem.tail _ m)
    simp only [chain, CombTerm.xFree_app_iff, CombTerm.xFree_var_iff]
    exact ⟨⟨CombTerm.xFree_const .., Ne.symm hn⟩, ih b h'⟩

private theorem chain_action (a : V) (w : List V) (t : BM V) :
    ReflTransGen (WeakRed bmBasis) ((chain a w).app t) (prepend (a :: w) t) := by
  induction w generalizing a with
  | nil => exact .refl
  | cons b w ih =>
    exact .head (WeakRed.b b_mem_bmBasis (.var a) (chain b w) t)
      (WeakRed.reflTransGen_appRight (ih b))

/-- When x is absent the witness uses no I. The empty string needs zero steps. -/
theorem construct (x : V) (w : List V) (h : x ∉ w) :
    ∃ t : BM V, t.XFree x ∧ ReflTransGen (WeakRed bmBasis)
      (t.app (.var x)) (prepend w (t.app (.var x))) := by
  cases w with
  | nil => exact ⟨B, CombTerm.xFree_const .., .refl⟩
  | cons a w =>
    let f := chain a w
    let g := B.app f
    let d := (B.app g).app M
    let t := M.app d
    have ht : t.XFree x := by
      simp [t, d, g, f, B, M, CombTerm.bconst_def, chain_free x a w h]
    have point : ReflTransGen (WeakRed bmBasis) t (g.app t) :=
      .head (WeakRed.m m_mem_bmBasis d) (.single (WeakRed.b b_mem_bmBasis g M d))
    refine ⟨t, ht, ?_⟩
    exact (WeakRed.reflTransGen_appLeft (v := .var x) point).trans
      (.head (WeakRed.b b_mem_bmBasis f t (.var x)) (chain_action a w (t.app (.var x))))

theorem lift_prepend (w : List V) (t : BM V) :
    (prepend w t).liftBasis bmBasis_subset_bmiBasis =
    prepend w (t.liftBasis bmBasis_subset_bmiBasis) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [prepend, CombTerm.liftBasis_app, CombTerm.liftBasis_var, ih, prepend]

def Solves {C : Type} (R : CombTerm C V → CombTerm C V → Prop) (x : V) (w : List V) : Prop :=
  ∃ t : CombTerm C V, t.XFree x ∧ R (t.app (.var x)) (prepend w (t.app (.var x)))

private theorem change {C : Type} {R S : CombTerm C V → CombTerm C V → Prop}
    {x : V} {w : List V} (h : Solves R x w) (f : ∀ {s t}, R s t → S s t) : Solves S x w := by
  obtain ⟨t, ht, eq⟩ := h
  exact ⟨t, ht, f eq⟩

private theorem lift_solves {x : V} {w : List V} (h : Solves (WeakEq bmBasis) x w) :
    Solves (WeakEq bmiBasis) x w := by
  obtain ⟨t, ht, eq⟩ := h
  have h' := WeakEq.liftBasis bmBasis_subset_bmiBasis eq
  rw [lift_prepend, CombTerm.liftBasis_app, CombTerm.liftBasis_var] at h'
  exact ⟨_, by simpa only [CombTerm.liftBasis_def, CombTerm.xFree_mapConst_iff] using ht, h'⟩

private theorem lift_directed {x : V} {w : List V}
    (h : Solves (ReflTransGen (WeakRed bmBasis)) x w) :
    Solves (ReflTransGen (WeakRed bmiBasis)) x w := by
  obtain ⟨t, ht, eq⟩ := h
  have h' : ReflTransGen (WeakRed bmiBasis) ((t.app (.var x)).liftBasis bmBasis_subset_bmiBasis)
      ((prepend w (t.app (.var x))).liftBasis bmBasis_subset_bmiBasis) :=
    eq.lift _ (fun _ _ h => WeakRed.liftBasis bmBasis_subset_bmiBasis h)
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
    fun h => change h (fun h => beta_to_betaEta h)
  have weak : Solves (WeakEq bmiBasis) x w → Solves (LamEq false) x w :=
    fun h => change h (fun h => weak_to_beta h)
  have a : Solves (ReflTransGen (WeakRed bmBasis)) x w → Solves (WeakEq bmBasis) x w :=
    fun h => change h WeakEq.of_reflTransGen
  have b : Solves (ReflTransGen (WeakRed bmiBasis)) x w → Solves (WeakEq bmiBasis) x w :=
    fun h => change h WeakEq.of_reflTransGen
  have need := neg ∘ beta ∘ weak
  have yes : x ∉ w → Solves (ReflTransGen (WeakRed bmBasis)) x w := construct x w
  have pos := b ∘ lift_directed ∘ yes
  exact ⟨⟨need ∘ lift_solves ∘ a, yes⟩, ⟨need ∘ lift_solves, a ∘ yes⟩,
    ⟨need ∘ b, lift_directed ∘ yes⟩, ⟨need, pos⟩, ⟨neg ∘ beta, weak ∘ pos⟩,
    ⟨neg, beta ∘ weak ∘ pos⟩⟩

end TLCA4.Heads
