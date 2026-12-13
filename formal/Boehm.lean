import Compare
import TBeta.Corollaries

/-!
# Böhm trees as observations at finite addresses

Barendregt, The Lambda Calculus, definition 10.1.4, in Chen's de Bruijn syntax.
A child keeps the surrounding binders in scope. An index is interpreted relative
to the binders along its path. The separate free symbol x is never bound.
-/

set_option autoImplicit false
namespace TLCA4.Boehm
open LeanJudge TBeta
local infixl:70 " ⋄ " => Term.app

/-- Exactly λ^d. y a₀ ... aₖ₋₁, with the arguments in application order.
    The application rule only accepts a variable-headed function. -/
inductive Hnf : Term → Nat → Option Nat → List Term → Prop where
  | x : Hnf .x 0 none []
  | var (i) : Hnf (.var i) 0 (some i) []
  | lam {t d y args} : Hnf t d y args → Hnf (.lam t) (d+1) y args
  | app {t y args} (a) : Hnf t 0 y args → Hnf (t ⋄ a) 0 y (args ++ [a])

/-- A missing child is different from a real child with no head normal form. -/
inductive Cell where
  | outside
  | bottom
  | node (binders : Nat) (variableName : Option Nat) (arity : Nat)
  deriving DecidableEq, Repr

private theorem Hnf.unique {t d y args d' y' args'} (a : Hnf t d y args)
    (b : Hnf t d' y' args') : d = d' ∧ y = y' ∧ args = args' := by
  induction a generalizing d' y' args' with
  | x => cases b; exact ⟨rfl, rfl, rfl⟩
  | var => cases b; exact ⟨rfl, rfl, rfl⟩
  | lam h ih =>
    cases b with
    | lam k =>
      obtain ⟨rfl, rfl, rfl⟩ := ih k
      exact ⟨rfl, rfl, rfl⟩
  | app a h ih =>
    cases b with
    | app _ k =>
      obtain ⟨_, rfl, rfl⟩ := ih k
      exact ⟨rfl, rfl, rfl⟩

private def Stable (f : Term → Cell) : Prop :=
  ∀ {s t}, Conv false s t → f s = f t

/-- All redexes of a head normal form lie inside its arguments. -/
private theorem Hnf.step {t d y args u} (h : Hnf t d y args) (s : Step false t u)
    {f : Term → Cell} (hf : Stable f) :
    ∃ args', Hnf u d y args' ∧ args.map f = args'.map f := by
  induction h generalizing u with
  | x => cases s with | root r => cases r
  | var => cases s with | root r => cases r
  | lam h ih =>
    cases s with
    | root r => cases r
    | lam r =>
      obtain ⟨as, h', same⟩ := ih r
      exact ⟨as, .lam h', same⟩
  | app a h ih =>
    cases s with
    | root r => cases r; cases h
    | appL _ r =>
      obtain ⟨as, h', same⟩ := ih r
      exact ⟨_, .app a h', by simp only [List.map_append, same]⟩
    | appR _ r =>
      exact ⟨_, .app _ h, by simp only [List.map_append, List.map_cons, hf (.step r)]⟩

private theorem Hnf.reds {t d y args u} (h : Hnf t d y args) (s : Reds false t u)
    {f : Term → Cell} (hf : Stable f) :
    ∃ args', Hnf u d y args' ∧ args.map f = args'.map f := by
  induction s generalizing args with
  | refl => exact ⟨_, h, rfl⟩
  | step r _ ih =>
    obtain ⟨_, k, e⟩ := h.step r hf
    obtain ⟨_, j, e'⟩ := ih k
    exact ⟨_, j, e.trans e'⟩

/-- A reduction witness, with no bound on time or on internal β steps. -/
def Reaches (t : Term) (d : Nat) (y : Option Nat) (args : List Term) : Prop :=
  ∃ v, Reds false t v ∧ Hnf v d y args

structure Form where
  binders : Nat
  symbol : Option Nat
  args : List Term

private def Found (t : Term) (q : Form) : Prop := Reaches t q.binders q.symbol q.args

/-- The choice is immaterial by Church-Rosser and Hnf.reds below. -/
private noncomputable def view (t : Term) : Option Form := by
  classical
  exact if h : ∃ q, Found t q then some (Classical.choose h) else none

private theorem view_spec (t : Term) :
    match view t with
    | none => ¬ ∃ q, Found t q
    | some q => Found t q := by
  classical
  by_cases h : ∃ q, Found t q
  · simp [view, h]
    exact Classical.choose_spec h
  · simp [view, h]

/-- At a fixed address depth we only need an observation of each argument. -/
private def project (f : Term → Cell) (q : Form) :=
  (q.binders, q.symbol, q.args.map f)

private theorem found_unique {t u : Term} {q r : Form} (h : Conv false t u)
    (a : Found t q) (b : Found u r) {f : Term → Cell} (hf : Stable f) :
    project f q = project f r := by
  obtain ⟨v, tv, hv⟩ := a
  obtain ⟨w, uw, hw⟩ := b
  obtain ⟨_, vs, ws⟩ := church_rosser
    ((G2.reds_conv tv).symm.trans (h.trans (G2.reds_conv uw)))
  obtain ⟨_, p, ep⟩ := hv.reds vs hf
  obtain ⟨_, l, el⟩ := hw.reds ws hf
  obtain ⟨hd, hy, ha⟩ := p.unique l
  simp only [project, hd, hy, ep, el, ha]

private theorem transport {t u : Term} {q : Form} (h : Conv false t u)
    (a : Found t q) : ∃ r, Found u r := by
  obtain ⟨v, tv, hv⟩ := a
  obtain ⟨s, vs, us⟩ := church_rosser ((G2.reds_conv tv).symm.trans h)
  obtain ⟨as, hs, _⟩ := hv.reds vs (f := fun _ => .outside) (fun _ => rfl)
  exact ⟨⟨_, _, as⟩, s, us, hs⟩

private theorem view_congr {t u : Term} (h : Conv false t u)
    {f : Term → Cell} (hf : Stable f) :
    (view t).map (project f) = (view u).map (project f) := by
  have a := view_spec t
  have b := view_spec u
  cases e : view t <;> rw [e] at a <;> cases g : view u <;> rw [g] at b
  · exact False.elim ((show ¬ ∃ q, Found t q from a) (transport h.symm b))
  · exact False.elim ((show ¬ ∃ q, Found u q from b) (transport h a))
  · exact congrArg some (found_unique h a b hf)

private def read (i : Option Nat) : Option (Nat × Option Nat × List Cell) → Cell
  | none => if i.isSome then .outside else .bottom
  | some (d,y,xs) =>
    match i with
    | none => .node d y xs.length
    | some k => (xs[k]?).getD .outside

/-- A potentially infinite tree, indexed by all finite lists of child indices.
    [] is the root, 0 is the first child. Only the address has to get shorter. -/
noncomputable def bt : Term → List Nat → Cell
  | t, [] => read none ((view t).map (project fun _ => .outside))
  | t, i :: p => read (some i) ((view t).map (project fun u => bt u p))

/-- The entire tree is invariant under ordinary β conversion. -/
theorem bt_beta {t u : Term} (h : Conv false t u) : bt t = bt u := by
  funext p
  induction p generalizing t u with
  | nil => exact congrArg (read none) (view_congr h (f := fun _ => .outside) (fun _ => rfl))
  | cons i p ih =>
    exact congrArg (read (some i)) (view_congr h (f := fun v => bt v p) (fun e => ih e))

private theorem view_of_reaches {t d y args} (h : Reaches t d y args)
    {f : Term → Cell} (hf : Stable f) :
    (view t).map (project f) = some (d, y, args.map f) := by
  have a := view_spec t
  cases e : view t <;> rw [e] at a
  · exact False.elim ((show ¬ ∃ q, Found t q from a) ⟨⟨d,y,args⟩, h⟩)
  · exact congrArg some (found_unique (.refl t) a (r := ⟨d,y,args⟩) h hf)

/-- Root label for *any* reachable head normal form. -/
theorem root {t d y args} (h : Reaches t d y args) : bt t [] = .node d y args.length := by
  rw [bt, view_of_reaches h (f := fun _ => .outside) (fun _ => rfl)]
  simp [read]

/-- Descending into a valid child gives precisely the tree of that argument.
    Invalid indices and all their extensions are outside the tree. -/
theorem child {t d y args} (h : Reaches t d y args) (i : Nat) (p : List Nat) :
    bt t (i :: p) = ((args[i]?).map fun a => bt a p).getD .outside := by
  rw [bt, view_of_reaches h (f := fun a => bt a p) (fun e => congrFun (bt_beta e) p)]
  simp only [read, List.getElem?_map]

/-- No head normal form gives exactly one bottom node. -/
theorem unsolvable {t : Term} (h : ∀ d y args, ¬ Reaches t d y args) :
    bt t [] = .bottom ∧ ∀ i p, bt t (i :: p) = .outside := by
  have n : ¬ ∃ q, Found t q := by
    rintro ⟨q, e⟩
    exact h _ _ _ e
  have e : view t = none := by simp [view, n]
  simp [bt, e, read]

/-- Exactly one infinite branch. Every nonzero index leads outside the tree. -/
def unary (y : Option Nat) : List Nat → Cell
  | [] => .node 0 y 1
  | 0 :: p => unary y p
  | (_+1) :: _ => .outside

theorem unary_depth (y : Option Nat) (n : Nat) :
    unary y (List.replicate n 0) = .node 0 y 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, unary, ih]

private theorem ready (y : Option Nat) (u : Term) :
    Reaches (head y ⋄ u) 0 y [u] := by
  refine ⟨_, .refl _, ?_⟩
  cases y with
  | none => exact .app _ .x
  | some i => exact .app _ (.var i)

theorem grow {u : Term} {y : Option Nat} (hu : bt u = unary y) :
    bt (head y ⋄ u) = unary y := by
  funext p
  cases p with
  | nil => exact root (ready y u)
  | cons i p =>
    rw [child (ready y u)]
    cases i with
    | zero => exact congrFun hu p
    | succ => rfl

private def lams : Nat → Term → Term
  | 0, t => t
  | n+1, t => .lam (lams n t)

/-- Check the order of the argument list against left-associated application. -/
private theorem Hnf.rebuild {t d y args} (h : Hnf t d y args) :
    t = lams d (args.foldl Term.app (head y)) := by
  induction h with
  | x | var => rfl
  | lam _ ih => exact congrArg Term.lam ih
  | app a h ih =>
    rw [List.foldl_append]
    exact congrArg (fun v => v ⋄ a) ih

/-- A unary tree forces a genuine reduct with that variable and one argument.
    Its argument has the same infinite tree. -/
theorem peel {t : Term} {y : Option Nat} (h : bt t = unary y) :
    ∃ u, Reds false t (head y ⋄ u) ∧ bt u = unary y := by
  have solvable : ∃ d z args, Reaches t d z args := by
    apply Classical.byContradiction
    intro bad
    have k := (unsolvable (t := t) (fun d z args a => bad ⟨d,z,args,a⟩)).1
    rw [h, unary] at k
    cases k
  obtain ⟨d, z, args, r⟩ := solvable
  have k := root r
  rw [h, unary] at k
  obtain ⟨rfl, rfl, len⟩ := Cell.node.inj k.symm
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp len
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨v, tv, hv⟩ := r
    rw [hv.rebuild] at tv
    exact tv
  · funext p
    have e := child r 0 p
    rw [h, unary] at e
    exact e.symm

/-- Equivalence with the finite-prefix formulation. The forward implication
    gives directed β reductions. The converse even permits β zigzags. -/
theorem unary_of_prefixes {t : Term} {y : Option Nat}
    (a : ∀ n, ∃ u, Conv false t (iterApp (head y) n u)) : bt t = unary y := by
  funext p
  induction p generalizing t with
  | nil =>
    obtain ⟨u, h⟩ := a 1
    rw [bt_beta h]
    exact root (ready y u)
  | cons i p ih =>
    obtain ⟨u, h⟩ := a 1
    change Conv false t (head y ⋄ u) at h
    rw [bt_beta h, child (ready y u)]
    cases i with
    | succ => rfl
    | zero =>
      apply ih (t := u)
      intro n
      obtain ⟨v, hv⟩ := a (n+1)
      exact ⟨v, (TLCA4.cancel (a := y) (b := y) (v := iterApp (head y) n v)
        (h.symm.trans hv)).2⟩

theorem unary_iff {t : Term} {y : Option Nat} :
    bt t = unary y ↔ ∀ n, ∃ u, Reds false t (iterApp (head y) n u) := by
  constructor
  · intro h n
    induction n generalizing t with
    | zero => exact ⟨_, .refl _⟩
    | succ n ih =>
      obtain ⟨u, tu, hu⟩ := peel h
      obtain ⟨v, uv⟩ := ih hu
      exact ⟨v, tu.trans ((Reds.refl _).app uv)⟩
  · intro a
    apply unary_of_prefixes
    intro n
    obtain ⟨u, r⟩ := a n
    exact ⟨u, G2.reds_conv r⟩

/-- Chen's predicate Alive has exactly the intended tree semantics. -/
theorem alive_iff (t : Term) : Alive t ↔ bt t = unary none := by
  constructor
  · intro h
    apply unary_of_prefixes
    simpa only [head, iterApp_x] using (show ∀ n, ∃ z, Conv false t (xp n z) from h)
  · intro h n
    obtain ⟨u, r⟩ := unary_iff.mp h n
    exact ⟨u, by simpa only [head, iterApp_x] using G2.reds_conv r⟩

end TLCA4.Boehm
