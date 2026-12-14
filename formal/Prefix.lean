import TBeta.Main

/-!
# Open BMI terms and strings of variable heads

Uses Zhiyang Chen's pinned LeanJudge syntax and TBeta.no_fix_xr.
The distinguished free symbol is .x. Other free variables at the top level
are de Bruijn indices. No external library beyond the pinned proof is needed.
-/

set_option autoImplicit false
namespace TLCA4

open LeanJudge TBeta
local infixl:70 " ⋄ " => Term.app

/-- Terms built by application from B, M, I and variables other than x. -/
inductive Param : Term → Prop
  | b : Param Atom.B.term
  | m : Param Atom.M.term
  | i : Param Atom.I.term
  | var (n : Nat) : Param (.var n)
  | app {f a} : Param f → Param a → Param (.app f a)

/-- Instantiate the first n free indices by I, leaving the symbol x alone. -/
def closeVars : Nat → Term → Term
  | 0, t => t
  | n + 1, t => Term.subst (closeVars n t) Atom.I.term 0

theorem closeVars_conv {e : Bool} {s t : Term} (h : Conv e s t) (n : Nat) :
    Conv e (closeVars n s) (closeVars n t) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact .trans (.symm (.beta _ _)) (.trans ((ih.lam).appL _) (.beta _ _))

theorem closeVars_app (n : Nat) (s t : Term) :
    closeVars n (s ⋄ t) = closeVars n s ⋄ closeVars n t := by
  induction n <;> simp_all only [closeVars, Term.subst]

theorem closeVars_x (n : Nat) : closeVars n .x = .x := by
  induction n <;> simp_all only [closeVars, Term.subst]

theorem closeVars_atom (n : Nat) (a : Atom) : closeVars n a.term = a.term := by
  induction n with
  | zero => rfl
  | succ n ih => rw [closeVars, ih]; cases a <;> rfl

theorem closeVars_var (k n : Nat) :
    closeVars n (.var k) = if k < n then Atom.I.term else .var (k - n) := by
  induction n with
  | zero => simp [closeVars]
  | succ n ih =>
    rw [closeVars, ih]
    rcases Nat.lt_trichotomy k n with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h]; rfl
    · simp [Term.subst, Term.shift_zero]
    · simp [Nat.not_lt.mpr h, Nat.not_lt.mpr (Nat.le_of_lt h), sv_gt _ (show 0 < k-n by omega),
        Nat.sub_sub]

/-- The threshold is finite even for repeated and nonconsecutive indices. -/
theorem Param.closedAfter {t : Term} (h : Param t) :
    ∃ N p, Tree.over [.B, .M, .I] p = true ∧ ∀ n, N ≤ n → closeVars n t = Y p := by
  induction h with
  | b => exact ⟨0, .atom .B, rfl, fun n _ => closeVars_atom n .B⟩
  | m => exact ⟨0, .atom .M, rfl, fun n _ => closeVars_atom n .M⟩
  | i => exact ⟨0, .atom .I, rfl, fun n _ => closeVars_atom n .I⟩
  | var k =>
    refine ⟨k+1, .atom .I, rfl, fun n hn => ?_⟩
    simp [closeVars_var, show k < n from hn, Y]
  | app _ _ ihf iha =>
    obtain ⟨N, p, hp, ep⟩ := ihf
    obtain ⟨K, q, hq, eq⟩ := iha
    refine ⟨max N K, .app p q, ?_, fun n hn => ?_⟩
    · simp only [Tree.over, hp, hq, Bool.and_self]
    · rw [closeVars_app, ep n (by omega), eq n (by omega)]; rfl

theorem closeVars_xp (n r : Nat) (a : Term) : closeVars n (xp r a) = xp r (closeVars n a) := by
  induction r <;> simp_all only [xp, closeVars_app, closeVars_x]

/-- Here none is x, and some i is the free parameter with index i. -/
def head : Option Nat → Term
  | none => .x
  | some k => .var k

abbrev Word := List (Option Nat)

def wrap : Word → Term → Term
  | [], a => a
  | l :: w, a => head l ⋄ wrap w a

def copies (w : Word) := w.count none

theorem copies_pos (w : Word) : 1 ≤ copies w ↔ none ∈ w := List.count_pos_iff

theorem wrap_replicate (n : Nat) (a : Term) : wrap (List.replicate n none) a = xp n a := by
  induction n <;> simp_all only [List.replicate_zero, List.replicate_succ, wrap, head, xp]

theorem collapse (e : Bool) (w : Word) :
    ∃ N, ∀ n, N ≤ n → ∀ a, Conv e (closeVars n (wrap w a)) (xp (copies w) (closeVars n a)) := by
  induction w with
  | nil => exact ⟨0, fun _ _ _ => .refl _⟩
  | cons l w ih =>
    obtain ⟨N, h⟩ := ih
    cases l with
    | none =>
      refine ⟨N, fun n hn a => ?_⟩
      rw [wrap, head, closeVars_app, closeVars_x, copies, List.count_cons_self]
      exact .appR _ (h n hn a)
    | some k =>
      refine ⟨max N (k+1), fun n hn a => ?_⟩
      simp [wrap, head, closeVars_app, closeVars_var, show k < n by omega, copies]
      exact .trans (conv_I _ _) (h n (by omega) a)

/-- A chain that returns to the same input has zero x heads.
    Only the two endpoints need a common bound on their indices. -/
theorem return_count_zero {e : Bool} {t : Term} (ht : Param t) {w : Word}
    (h : Conv e (t ⋄ .x) (wrap w (t ⋄ .x))) : copies w = 0 := by
  obtain ⟨N, p, hp, ep⟩ := ht.closedAfter
  obtain ⟨K, hk⟩ := collapse e w
  let n := max N K
  have bad := (closeVars_conv h n).trans (hk n (Nat.le_max_right ..) _)
  rw [closeVars_app, closeVars_x, ep n (Nat.le_max_left ..)] at bad
  exact Nat.eq_zero_of_not_pos fun hr => no_fix_xr e p hp hr bad

theorem mixed_no_fix (e : Bool) {t : Term} (ht : Param t) {w : Word} (hw : none ∈ w) :
    ¬ Conv e (t ⋄ .x) (wrap w (t ⋄ .x)) :=
  fun h => Nat.ne_of_gt ((copies_pos w).mpr hw) (return_count_zero ht h)

/-- Chen's open case is the constant word of length r. -/
theorem open_no_fix (e : Bool) {t : Term} (h : Param t) {r : Nat} (hr : 1 ≤ r) :
    ¬ Conv e (t ⋄ .x) (xp r (t ⋄ .x)) := by
  rw [← wrap_replicate]
  exact mixed_no_fix e h (List.mem_replicate.mpr ⟨Nat.ne_of_gt hr, rfl⟩)

/-- The opposite case has an explicit witness. Compose the word on the right. -/
def compose : Word → Term
  | [] => Atom.I.term
  | l :: w => Atom.B.term ⋄ head l ⋄ compose w

theorem compose_param {w : Word} (h : none ∉ w) : Param (compose w) := by
  induction w with
  | nil => exact .i
  | cons l w ih =>
    rw [List.mem_cons, not_or] at h
    cases l with
    | none => exact False.elim (h.1 rfl)
    | some k => exact .app (.app .b (.var k)) (ih h.2)

theorem compose_action (e : Bool) (w : Word) (a : Term) :
    Conv e (compose w ⋄ a) (wrap w a) := by
  induction w with
  | nil => exact conv_I _ _
  | cons l w ih => exact .trans (conv_B ..) (.appR _ ih)

/-- Smullyan's pointwise construction applied to B f. -/
def liftFix (f : Term) : Term :=
  Atom.M.term ⋄ (Atom.B.term ⋄ (Atom.B.term ⋄ f) ⋄ Atom.M.term)

theorem liftFix_action (e : Bool) (f a : Term) :
    Conv e (liftFix f ⋄ a) (f ⋄ (liftFix f ⋄ a)) := by
  have h : Conv e (liftFix f) (Atom.B.term ⋄ f ⋄ liftFix f) :=
    .trans (conv_M ..) (conv_B ..)
  exact .trans (.appL _ h) (conv_B ..)

theorem word_criterion (e : Bool) (w : Word) :
    (∃ t, Param t ∧ Conv e (t ⋄ .x) (wrap w (t ⋄ .x))) ↔ none ∉ w := by
  refine ⟨fun ⟨_, ht, h⟩ hw => mixed_no_fix e ht hw h, fun hw => ?_⟩
  exact ⟨liftFix (compose w), .app .m (.app (.app .b (.app .b (compose_param hw))) .m),
    .trans (liftFix_action ..) (compose_action ..)⟩

end TLCA4
