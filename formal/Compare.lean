import Prefix

/-! Two strings can agree on the same input only after a common initial
    segment, with all remaining letters parameters. -/

set_option autoImplicit false
namespace TLCA4

open LeanJudge TBeta
local infixl:70 " ⋄ " => Term.app

private theorem head_reds {e : Bool} {a : Option Nat} {t v : Term}
    (h : Reds e t v) (u : Term) (ht : t = head a ⋄ u) :
    ∃ z, v = head a ⋄ z ∧ Conv e u z := by
  induction h generalizing u with
  | refl => exact ⟨_, ht, .refl _⟩
  | step h _ ih =>
    subst ht
    cases h with
    | root hr => cases a <;> cases hr
    | appL _ hf => cases a <;> cases hf with | root r => cases r
    | appR _ hu =>
      obtain ⟨_, hw, hr⟩ := ih _ rfl
      exact ⟨_, hw, .trans (.step hu) hr⟩

/-- Ordinary full conversion, including any expansions in the zigzag.
    Church-Rosser first eliminates the expansions. -/
theorem cancel {e : Bool} {a b : Option Nat} {u v : Term}
    (h : Conv e (head a ⋄ u) (head b ⋄ v)) : a = b ∧ Conv e u v := by
  obtain ⟨z, hu, hv⟩ := church_rosser h
  obtain ⟨s, rfl, hs⟩ := head_reds hu u rfl
  obtain ⟨t, he, ht⟩ := head_reds hv v rfl
  obtain ⟨hh, rfl⟩ := Term.app.inj he
  exact ⟨by cases a <;> cases b <;> simp_all only [head, Term.var.injEq,
    reduceCtorEq], hs.trans ht.symm⟩

def Compatible (p q : Word) : Prop :=
  ∃ w : Word, none ∉ w ∧ (q = p ++ w ∨ p = q ++ w)

/-- The same cancellation argument works with numbered or arbitrary names. -/
theorem compatible_of_cancel {V : Type _} {x : V} (R : List V → List V → Prop)
    (symm : ∀ {p q}, R p q → R q p) (base : ∀ {w}, R [] w → x ∉ w)
    (peel : ∀ {a b p q}, R (a :: p) (b :: q) → a = b ∧ R p q)
    (p q : List V) (h : R p q) : ∃ w, x ∉ w ∧ (q = p ++ w ∨ p = q ++ w) := by
  induction p generalizing q with
  | nil => exact ⟨q, base h, .inl rfl⟩
  | cons a p ih =>
    cases q with
    | nil => exact ⟨_, base (symm h), .inr rfl⟩
    | cons b q =>
      obtain ⟨rfl, h'⟩ := peel h
      obtain ⟨w, hw, he⟩ := ih q h'
      exact ⟨w, hw, he.imp (congrArg (List.cons a)) (congrArg (List.cons a))⟩

theorem necessary {e : Bool} {t : Term} (ht : Param t) (p q : Word)
    (h : Conv e (wrap p (t ⋄ .x)) (wrap q (t ⋄ .x))) : Compatible p q :=
  compatible_of_cancel (fun u v => Conv e (wrap u (t ⋄ .x)) (wrap v (t ⋄ .x)))
    Conv.symm (fun eq m => mixed_no_fix e ht m eq) (fun eq => cancel eq) p q h

theorem wrap_append (p q : Word) (t : Term) : wrap (p ++ q) t = wrap p (wrap q t) := by
  induction p <;> simp_all only [List.nil_append, List.cons_append, wrap]

theorem wrap_conv {e : Bool} {s t : Term} (p : Word) (h : Conv e s t) :
    Conv e (wrap p s) (wrap p t) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .appR _ ih

/-- Complete existential classification for a pair of arbitrary strings. -/
theorem compare_words (e : Bool) (p q : Word) :
    (∃ t, Param t ∧ Conv e (wrap p (t ⋄ .x)) (wrap q (t ⋄ .x))) ↔ Compatible p q := by
  refine ⟨fun ⟨_, ht, h⟩ => necessary ht p q h, ?_⟩
  rintro ⟨w, hw, he⟩
  obtain ⟨t, ht, h⟩ := (word_criterion e w).mpr hw
  refine ⟨t, ht, ?_⟩
  rcases he with rfl | rfl <;> rw [wrap_append]
  · exact wrap_conv p h
  · exact (wrap_conv q h).symm

/-- Equal chains around a fixed input have the same number of x heads. -/
theorem copies_eq {e : Bool} {t : Term} (ht : Param t) {p q : Word}
    (h : Conv e (wrap p (t ⋄ .x)) (wrap q (t ⋄ .x))) : copies p = copies q := by
  obtain ⟨w, hw, rfl | rfl⟩ := necessary ht p q h <;>
    simp [copies, List.count_append, List.count_eq_zero.mpr hw]

/-- No two depths give the same convertibility class, even for open inputs. -/
theorem distinct_depths {e : Bool} {t : Term} (ht : Param t) (m n : Nat) :
    Conv e (xp m (t ⋄ .x)) (xp n (t ⋄ .x)) ↔ m = n := by
  refine ⟨?_, fun h => h ▸ Conv.refl _⟩
  rw [← wrap_replicate, ← wrap_replicate]
  intro h
  simpa only [copies, List.count_replicate_self] using copies_eq ht h

end TLCA4
