import Prefix

/-! Two strings can agree on the same input only after a common initial
    segment, with all remaining letters parameters. -/

set_option autoImplicit false
namespace TLCA4

open LeanJudge TBeta
local infixl:70 " ⋄ " => Term.app
abbrev Word := List (Option Nat)

private theorem head_step {e : Bool} {a : Option Nat} {u v : Term}
    (h : Step e (head a ⋄ u) v) : ∃ z, v = head a ⋄ z ∧ Step e u z := by
  cases h with
  | root hr => cases a <;> cases hr
  | appL _ hf =>
    cases a <;> cases hf with
    | root r => cases r
  | appR _ hu => exact ⟨_, rfl, hu⟩

private theorem head_reds {e : Bool} {a : Option Nat} {t v : Term}
    (h : Reds e t v) (u : Term) (ht : t = head a ⋄ u) :
    ∃ z, v = head a ⋄ z ∧ Reds e u z := by
  induction h generalizing u with
  | refl => exact ⟨_, ht, .refl _⟩
  | step h _ ih =>
    subst ht
    obtain ⟨z, hz, hs⟩ := head_step h
    obtain ⟨w, hw, hr⟩ := ih z hz
    exact ⟨_, hw, .step hs hr⟩

private theorem toConv {e : Bool} {t v : Term} (h : Reds e t v) : Conv e t v := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact (.step h : Conv e _ _).trans ih

/-- Ordinary full conversion, including any expansions in the zigzag.
    Church-Rosser first eliminates the expansions. -/
theorem cancel {e : Bool} {a b : Option Nat} {u v : Term}
    (h : Conv e (head a ⋄ u) (head b ⋄ v)) : a = b ∧ Conv e u v := by
  obtain ⟨z, hu, hv⟩ := church_rosser h
  obtain ⟨s, rfl, hs⟩ := head_reds hu u rfl
  obtain ⟨t, he, ht⟩ := head_reds hv v rfl
  obtain ⟨hh, rfl⟩ := Term.app.inj he
  exact ⟨by cases a <;> cases b <;> simp_all only [head, Term.var.injEq,
    reduceCtorEq], (toConv hs).trans (toConv ht).symm⟩

def Compatible (p q : Word) : Prop :=
  ∃ w : Word, none ∉ w ∧ (q = p ++ w ∨ p = q ++ w)

theorem necessary {e : Bool} {t : Term} (ht : Param t) (p q : Word)
    (h : Conv e (wrap p (t ⋄ .x)) (wrap q (t ⋄ .x))) : Compatible p q := by
  induction p generalizing q with
  | nil => exact ⟨q, fun m => mixed_no_fix e ht m h, .inl rfl⟩
  | cons a p ih =>
    cases q with
    | nil => exact ⟨a :: p, fun m => mixed_no_fix e ht m h.symm, .inr rfl⟩
    | cons b q =>
      obtain ⟨rfl, h'⟩ := cancel (a := a) (b := b) h
      obtain ⟨w, hw, hq | hp⟩ := ih q h'
      · exact ⟨w, hw, .inl (congrArg (List.cons a) hq)⟩
      · exact ⟨w, hw, .inr (congrArg (List.cons a) hp)⟩

theorem wrap_append (p q : Word) (t : Term) : wrap (p ++ q) t = wrap p (wrap q t) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.cons_append, wrap, ih]

theorem wrap_conv {e : Bool} {s t : Term} (p : Word) (h : Conv e s t) :
    Conv e (wrap p s) (wrap p t) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .appR _ ih

/-- Complete existential classification for a pair of arbitrary strings. -/
theorem compare_words (e : Bool) (p q : Word) :
    (∃ t, Param t ∧ Conv e (wrap p (t ⋄ .x)) (wrap q (t ⋄ .x))) ↔ Compatible p q := by
  constructor
  · rintro ⟨t, ht, h⟩
    exact necessary ht p q h
  · rintro ⟨w, hw, h⟩
    obtain ⟨t, ht, hfix⟩ := (word_criterion e w).mpr hw
    refine ⟨t, ht, ?_⟩
    rcases h with rfl | rfl
    · rw [wrap_append]; exact wrap_conv p hfix
    · rw [wrap_append]; exact (wrap_conv q hfix).symm

/-- No two depths give the same convertibility class, even for open inputs. -/
theorem distinct_depths {e : Bool} {t : Term} (ht : Param t) (m n : Nat) :
    Conv e (xp m (t ⋄ .x)) (xp n (t ⋄ .x)) ↔ m = n := by
  refine ⟨?_, fun h => h ▸ Conv.refl _⟩
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => intro; rfl
    | succ n => intro h; exact False.elim (open_no_fix e ht (r := n + 1) (by omega) h)
  | succ m ih =>
    cases n with
    | zero => intro h; exact False.elim (open_no_fix e ht (r := m + 1) (by omega) h.symm)
    | succ n =>
      intro h
      have hp := cancel (e := e) (a := none) (b := none)
        (u := xp m (t ⋄ .x)) (v := xp n (t ⋄ .x)) h
      exact congrArg Nat.succ (ih n hp.2)

end TLCA4
