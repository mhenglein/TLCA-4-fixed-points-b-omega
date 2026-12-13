# Fixed points from B and ω

Given a function x, set A = B x M and F = M A. Here M is the original ω. Two steps suffice to make a fixed point of x.

> F = M A → A A = B x M A → x (M A) = x F

The recipe for F already uses x. [TLCA Problem 4](https://tlca.di.unito.it/opltlca/opltlcasu11.html), submitted by Richard Statman and attributed to Raymond Smullyan, asks for one closed application tree Y that works for a fresh x.

## The answer is no

Take any finite term Y built by application from B, M, I and variables other than x. For every integer r ≥ 1 the following two terms are distinct under weak conversion and under both β and βη conversion of their ordinary λ translations.

> Y x                   xʳ (Y x)

Here x⁰ t = t and xⁿ⁺¹ t = x (xⁿ t). Application groups to the left. The original problem takes r = 1, drops I and allows no variables in Y.

## Which equality?

Weak reduction contracts B f g a to f (g a), M a to a a, or I a to a, anywhere in an application tree. Directed unfolding asks for a finite forward path from Y x to x (Y x). Weak conversion also permits backwards steps. So excluding conversion excludes directed unfolding. Excluding a forward path alone leaves open the possibility of a zigzag.

For λ conversion replace B, M and I by λf.λg.λa.f (g a), λa.a a and λa.a. A β step substitutes an argument into a body without capturing variables. An η step contracts λa.u a to u if a is absent from the free variables of u. Both systems allow steps under binders and conversion in both directions.

## Who proved what?

[Takuma Imamura](https://arxiv.org/abs/2609.21765v3) proved the weak result. [Zhiyang Chen](https://github.com/jeffchen006/bm-fixed-point-combinator/tree/4a36e8bfdf6176d596aadbad60d4154e11afb5fc) gives the stronger result in an AI-assisted preprint and formalizes the closed case. This note checks those proofs, formalizes Chen’s open case and classifies equations with strings of variable heads. It makes no priority claim.

---

# Why the weak equation fails

This proof follows Imamura, Sections 2 and 3. A redex is an occurrence of a rule’s left side. A normal term has none. Always contract the leftmost redex whose proper parts are normal. The run is deterministic.

## Record each duplication

At M A record (p, q). Count the occurrences of x strictly before this redex for p, and inside A for q. Every infinite run has infinitely many records, since B and I steps alone strictly decrease the leaf count.

For a terminating run retain the final normal term. For an infinite run retain the sequence of pairs up to deletion of a finite prefix on either side. The two numbers of deleted records may differ. Call the result the trace value.

## Why arbitrary conversions preserve the value

In an application u v the strategy first works on u. If this never ends, its trace is the answer. If u finishes at U and v diverges, add the x count of U to each first coordinate of v’s trace. If both finish at U and V, continue on U V. Finite preliminary records disappear. Thus the value of a product depends only on the two values.

This product rule lets us replace any terminating argument by its normal form on both sides. For B f g a, consider the first divergent argument. If it is f, both sides give its trace unchanged. For g, both add the count of the normal form of f. For a, both add the combined counts of the normal forms of f and g. With three normal arguments the strategy takes the B step itself.

For M a with divergent a, the left copy in a a already determines the trace. For I a it is again the trace of a. For normal a the strategy takes the indicated step. Thus each rule preserves the value. The product calculation extends this to both children, and equality survives reversal and chaining.

## Compare the two sides

If evaluation of Y diverges, it never sees x, so Y x gives only (0, 0). Adding r outer x’s gives only (r, 0). If Y x finishes, the extra r leaves distinguish the two normal forms. The remaining case is Y finishing at P while P x diverges.

---

# Why the copied argument grows

Start from normal P applied to x. Every redex contains the rightmost leaf x. Indeed, this holds initially. In B a b c → a (b c), the new applications b c and a (b c) both contain the last leaf of c. At I that argument remains. At M the two copies are normal and their new application contains the last leaf of the right copy. All unaffected side branches stay normal. This proves the assertion by induction.

## Two consecutive M steps

Immediately after copying A, follow the path to its right copy. The term is a sequence of normal left factors applied from the outside to A. The innermost factor is the left copy of A, whose last leaf is x.

A B step replaces a factor B f g by the two factors f and g. If this splits the last factor, g still ends in x. An I step deletes a factor, but never the last one, which ends in x. No redex can occur inside any of the factors or A. At the next M step the factor M must likewise precede the last factor. Its argument therefore contains A and at least one additional x.

> q₀ < q₁ < q₂ < ⋯

Adding r outer x’s changes each (p, q) to (p + r, q). If the two tails agreed, the first matching q would force the same record index on both sides. Then p = p + r, impossible for r ≥ 1. This finishes the weak proof.

## A term that exposes every finite prefix

Statman’s example T = B M (B (B M) B) illustrates why repeated output alone cannot decide conversion. Put A₀ = B M (B x) and Aₙ₊₁ = B x Aₙ. Then T x reaches M A₀ in two steps. For each n one duplication and n + 1 composition steps give

> M Aₙ → Aₙ Aₙ →* xⁿ (A₀ Aₙ) → xⁿ (M Aₙ₊₁).

The first three duplications record (0, 1), (0, 2), (1, 3). Each round prints n more heads. Hence T x exposes arbitrarily many x’s. Its infinite unary Böhm tree, the tree of successive head observations, equals that of x (T x). In any theory identifying equal Böhm trees T works. The λ proof below still separates them at βη.

---

# What changes for λ terms

B I I and I are distinct weak normal forms. Their translations are β-equal because B I I reduces to λa.I (I a), then λa.a. Thus the whole weak trace value cannot be used as a β invariant. The following is a guide to [Chen’s closed theorem](https://github.com/jeffchen006/bm-fixed-point-combinator/blob/4a36e8bfdf6176d596aadbad60d4154e11afb5fc/paper/paper.tex), which the next two pages use as a checked lemma.

## From a proposed equation to a word

If Y x is βη-convertible to xʳ (Y x), its head can reach a variable after supplying extra arguments if needed. Chen follows head reductions through the first argument of closed BMI terms. This yields a composition of letters Bⁿ B and Bⁿ M acting on x. Here Bⁿ uses the same nesting convention as xⁿ. The identity acts as the empty word.

Chen checks a syntactic condition called J for the specific letters, their word applications and the extra x heads. It excludes η redexes and survives β reduction. Church-Rosser gives a common reduct, so the equation between the words already holds at β. Chen does not use this inference for arbitrary BMI terms.

## A count that survives every β step

Iteration of the equation would expose x at every depth. Chen’s shape theorem uses this to reach a term L [a a] by β conversion. It has a = λy.c [D D] with D = λw.d [y w]. The lists L, c, d act by nested application of letters, now also allowing Bⁿ x. Crucially, d has a positive number σ of x letters. The finite search for this shape bounds the number of available arguments relative to letter levels. At each continuing step a bounded height rises or it stays fixed and the remaining outer list shortens.

On the resulting family of reducts Chen reads two indices (i, j) from the term. The first counts x on a designated path. The second records the corresponding count for the selected argument. A β step keeps the pair or changes it to (i + j, j + σ). In either case it preserves the integer

> Ψ(i, j) = 2σi − j(j − σ).

Adding r outer x’s raises Ψ by 2σr. A common reduct cannot have both values. The formal proof checks closure under all β steps and uniqueness of the reading, including reductions inside the two factors.

---

# Open candidates and mixed heads

Use Chen’s checked closed theorem. The symbol x is free. All other free variables are parameters, and Y may contain any finite number of them. Substitute I for each of these parameters throughout a proposed conversion. Every β step survives capture-avoiding substitution. The η side condition survives because I is closed. Congruence, reversal and transitivity therefore survive too.

The endpoints become Y′ x and xʳ (Y′ x) with Y′ closed over BMI. Chen excludes this for every r ≥ 1. This proves the open case. In Lean, Bridge.encode first maps free names to the reserved x or free indices. The closeVars operation instantiates one index at a time. Each step follows by abstracting both sides, applying both to I and contracting. Only the endpoints need a common finite bound. Conversion permits arbitrary intermediate terms.

## A classification for one string

Write w[t] for a string of variable heads around t. For example, the string z x u gives z (x (u t)). The empty string changes nothing. With FV(Y) denoting the free variables of Y, the test is

> (∃ Y. x ∉ FV(Y) and Y x = w[Y x]) if and only if x does not occur in w.

Use either forward reduction or weak conversion over BM or BMI, with parameters allowed. The same test holds for β and βη conversion of the translations.

**Necessity.** First embed BM into BMI. Each forward path gives weak conversion, and every weak step has a forward β simulation. In the λ terms replace each parameter by I. All those heads disappear by β contraction. If x occurs r times in w, this contradicts the closed theorem for r ≥ 1. No I is needed in the original BM syntax.

**Sufficiency.** For the empty string use Y = B and zero steps. Otherwise form f by taking the last letter and successively composing the preceding letters on the left with B. Thus f t reduces to w[t]. Put g = B f and Y = M (B g M). Neither uses x. The two steps from page 1 give Y →* g Y. Hence

> Y x →* g Y x = B f Y x → f (Y x) →* w[Y x].

For w = z with z ≠ x this gives Y = M (B (B z) M). The free z is essential to this example. It gives no closed solution of the original problem.

---

# Comparing two strings

For two finite strings p and q of variable heads there is an x-free BMI term Y satisfying p[Y x] = q[Y x] at β or βη exactly when one string is an initial segment of the other and the remaining suffix contains no x.

## Proof by cancellation

Suppose a u and b v are convertible, with a and b free variables. By Church-Rosser both reduce to one term. Neither the head nor the whole application can contract. Every step is inside the argument. The common reduct must have both a and b as its head. Thus a = b and u and v are convertible.

Cancel the common initial segment one head at a time. Different next letters are impossible. If one string is exhausted, the equation is the one-string problem, in one order or the other. Page 5 gives necessity and a witness. Conversely, put that witness back under the common heads by congruence. If both strings end together, any candidate works.

In particular, for a fixed x-free Y all the terms xⁿ (Y x) occupy different conversion classes as n varies. A shared initial x is harmless. For example, the strings x and x z admit the witness for z ≠ x, whereas z and z x admit none. The two-string result concerns symmetric conversion. Reversing an equation need not preserve a directed path.

## What Lean connects

[Google DeepMind’s formalization](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2609.21765) uses named free variables and numbered bound variables. [Chen’s proof](https://github.com/jeffchen006/bm-fixed-point-combinator/tree/4a36e8bfdf6176d596aadbad60d4154e11afb5fc/lean/min2) uses one free symbol and indices. At binder depth d the translation keeps bound indices and x. A parameter assigned number k becomes index k + d. The shift and substitution lemmas prove preservation of β and η steps, including under binders. Only preservation toward Chen’s calculus is needed to refute an equation.

Lean checks the literal negation of DeepMind’s statement of Imamura’s Problem 5.1, the two-string theorem with natural-number parameters and the full Böhm-tree calculation on the next page.

Codex prepared this note and the extra Lean proofs. The reviews are internal AI reviews. Human peer review remains pending.

---

# Why the infinite trees agree

Statman’s example separates two tests. Its λ translation fails the βη equation, yet the following equality of Böhm trees holds at every address.

> BT(T x) = BT(x (T x)) = x (x (x …))

## How to read a tree

Following [Barendregt, Definition 10.1.4](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/LambdaCalculus/Barendregt1984TheLambdaCalculus.ItsSyntax%2BSemantics.RevisedEdition.pdf#page=117), an address is a finite list of child numbers starting from zero. The empty address is the root. Seek a β reduct in head normal form, which has this shape for a variable y.

> λa₁ … aₙ. y u₀ … uₖ₋₁

Record n, y and k at the root. Lean stores numbered variables as de Bruijn indices. A separate lookup counts all binders along the path to tell a bound variable from a free one. For 0 ≤ i < k, child i has the tree of argument i. All other indices lead outside the tree. If there is no head normal form, the root is a single bottom node with no children. For example, λa. a x (M M) has two children. Child 0 is x. Child 1 is bottom because M M only contracts to itself. Child 2 is absent.

## Why the choice of reduct is harmless

Every β step from a head normal form acts inside one argument. Church-Rosser joins any two head normal forms of β-convertible terms. At the join their labels and arities agree, and corresponding arguments are β-convertible. The same argument transports existence of a head normal form across conversion. Induction on the address now shows that each observation is independent of the choice. Only the address must get shorter.

## Apply the test to T

Page 3 gives every finite prefix xⁿ around a remainder. The standalone proof uses β conversion for the rounds. The integrated proof also verifies the forward paths. For any address, take one more head than its length. If every child number is zero, we reach x with one child and no new binder. Any other address leaves the tree. Adding one x changes none of these answers. Conversely, an infinite unary tree forces a reduct x u with the same tree at u. Repeating gives every finite prefix by forward β reduction.

The closed term T exposes λa. M ((B (B M) B) a) in two β steps. Its body is β-equal to T a. The root binds a once. Counting the binders along any valid path shows that every head refers to this same outer binder. Lean checks both the closed tree and the equation above.
