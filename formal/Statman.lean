import Boehm

/-!
# Statman's example

Use the rounds of Imamura §4.2 to give a standalone calculation in ordinary
lambda syntax. The tree argument needs only β conversion, never η.
-/

set_option autoImplicit false
namespace TLCA4.Boehm

open LeanJudge TBeta
local infixl:70 " ⋄ " => Term.app
private abbrev B := Atom.B.term
private abbrev M := Atom.M.term

/-- B M (B (B M) B), with no free parameter and no I. -/
def statman : Tree :=
  .app (.app (.atom .B) (.atom .M))
    (.app (.app (.atom .B) (.app (.atom .B) (.atom .M))) (.atom .B))

private def A (f : Term) : Nat → Term
  | 0 => B ⋄ M ⋄ (B ⋄ f)
  | n+1 => B ⋄ f ⋄ A f n

private theorem start (f : Term) : Conv false (Y statman ⋄ f) (M ⋄ A f 0) :=
  .trans (conv_B ..) (.appR _ (conv_B ..))

private theorem layers (f : Term) (n : Nat) (u : Term) :
    Conv false (A f n ⋄ u) (iterApp f n (M ⋄ (B ⋄ f ⋄ u))) := by
  induction n with
  | zero => exact conv_B ..
  | succ n ih => exact .trans (conv_B ..) (.appR _ ih)

private theorem round_step (f : Term) (n : Nat) :
    Conv false (M ⋄ A f n) (iterApp f n (M ⋄ A f (n+1))) :=
  .trans (conv_M ..) (layers f n (A f n))

private theorem stack (f : Term) (m n : Nat) (a : Term) :
    iterApp f m (iterApp f n a) = iterApp f (m + n) a := by
  induction m with
  | zero => simp only [iterApp, Nat.zero_add]
  | succ m ih => rw [Nat.succ_add, iterApp, iterApp, ih]

private theorem under_heads (f : Term) (n : Nat) {t u : Term} (h : Conv false t u) :
    Conv false (iterApp f n t) (iterApp f n u) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact .appR _ ih

/-- At round n there are already k heads. Its next step adds n more. -/
private theorem reach_round (f : Term) (n : Nat) :
    ∃ k, Conv false (Y statman ⋄ f) (iterApp f k (M ⋄ A f n)) := by
  induction n with
  | zero => exact ⟨0, start f⟩
  | succ n ih =>
    obtain ⟨k, h⟩ := ih
    exact ⟨k+n, by rw [← stack]; exact h.trans (under_heads f k (round_step f n))⟩

theorem statman_unary (y : Option Nat) :
    bt (Y statman ⋄ head y) = unary y := by
  apply unary_of_prefixes
  intro n
  obtain ⟨k, h⟩ := reach_round (head y) n
  have s := h.trans (under_heads _ k (round_step _ n))
  rw [stack, Nat.add_comm k n, ← stack] at s
  exact ⟨_, s⟩

/-- Equal infinite Böhm trees, but no βη equation. The statement covers both
    the distinguished x and any free de Bruijn index. -/
theorem statman_boundary (y : Option Nat) :
    bt (Y statman ⋄ head y) = bt (head y ⋄ (Y statman ⋄ head y)) ∧
    ¬ Conv true (Y statman ⋄ head y) (head y ⋄ (Y statman ⋄ head y)) := by
  refine ⟨(statman_unary y).trans (grow (statman_unary y)).symm, ?_⟩
  cases y with
  | none => exact no_fix_x true statman rfl
  | some k => exact no_fix_var true statman rfl (r := 1) (Nat.le_refl _) k

/-- λa. a (a (a ...)). The only binder is at the root. Index 0
    keeps pointing to that binder as we follow child 0. -/
def closedSpine : List Nat → Cell
  | [] => .node 1 (some 0) 1
  | 0 :: p => unary (some 0) p
  | (_+1) :: _ => .outside

/-- The closed combinator itself has the infinite fixed-point tree.
    The initial two steps expose a lambda by β alone. -/
theorem statman_closed : bt (Y statman) = closedSpine := by
  let d := B ⋄ (B ⋄ M) ⋄ B
  have first : Conv false (Y statman) (.lam (M ⋄ (d ⋄ .var 0))) :=
    .trans (.appL d (.beta _ M)) (.beta _ d)
  have body : bt (M ⋄ (d ⋄ .var 0)) = unary (some 0) :=
    (bt_beta (conv_B false M d (.var 0))).symm.trans (statman_unary (some 0))
  obtain ⟨u, ru, hu⟩ := peel body
  have h : Reaches (.lam (M ⋄ (d ⋄ .var 0))) 1 (some 0) [u] :=
    ⟨_, ru.lam, .lam (.app _ (.var 0))⟩
  rw [bt_beta first]
  funext p
  cases p with
  | nil => exact root h
  | cons i p =>
    rw [child h]
    cases i with
    | zero => exact congrFun hu p
    | succ => rfl

end TLCA4.Boehm
