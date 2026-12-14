# TLCA 4 and the follow-up question

[Richard Statman's statement](https://tlca.di.unito.it/opltlca/opltlcasu11.html)
attributes the question to Raymond Smullyan. Application associates to the left.
The only atoms of a candidate are B and ω. A fresh variable x tests the equation.
B f g a contracts to f (g a). Both ω and Imamura's M contract on a to a a.
Allowing I, with I a contracting to a, enlarges the basis.

Is there a closed candidate Y such that Y x and x (Y x) are convertible?
Use compatible contractions anywhere in a finite application tree. Weak
conversion permits both directions. Directed unfolding permits only forward
steps. Test also the ordinary lambda translations with full β and βη conversion,
including steps under binders.

## Verification route

1. Replay Google DeepMind's proof of Imamura's Theorem 3.1 and Corollary 3.7
   at the pinned revisions. Check the definitions and the case of positive powers.
2. Independently replay Zhiyang Chen's closed-term theorem on its original toolchain.
   Check Church-Rosser, the treatment of η and the allowed leaves.
3. Formalize the open case in Chen's syntax. Prove that the two lambda encodings
   agree on the operations used in conversions. Apply the result to the literal
   proposition left as a definition in the first development.
4. Test the boundary with arbitrary strings of variable heads. If the input x
   occurs in the string, send other names to I. If it does not, construct a
   witness by choosing a fixed point of composition with the string.
5. Check the weak and lambda statements, positive examples and exact axiom sets
   from fresh build outputs. Seek independent mathematical and Lean review.

## Completed follow-up

Lean now checks [Statman’s infinite Böhm tree](../formal/Statman.lean)
and [the scope of the root binder](../formal/Bindings.lean).
[GitHub Actions](../.github/workflows/verify.yml) runs both pinned verification
modes and compares the results with the saved receipts.

## Simplification on 14 December 2026

[The zero-count lemma](../formal/Prefix.lean#L117) reduces the case with parameters and
the negative half of the chain criterion to Chen’s closed result. For
sufficiency, [the forward construction](../formal/Words.lean#L69) works
without I. Lean checks [both implications](../formal/Words.lean#L110) and the
[comparison of two chains](../formal/Words.lean#L164) over arbitrary names.
[Additivity](../formal/Words.lean#L139) explains exactly when the count is
unique up to scale. See [the evidence](../STATE.md) and
[issue 1](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/issues/1).

The attribution check revisited the [TLCA statement](https://tlca.di.unito.it/opltlca/opltlcasu11.html),
[Imamura’s v3](https://arxiv.org/abs/2609.21765v3) and
[Chen’s paper](https://github.com/jeffchen006/bm-fixed-point-combinator/blob/4a36e8bfdf6176d596aadbad60d4154e11afb5fc/paper/paper.tex).
Chen gives the parameter step on paper. His pinned Lean theorem concerns
closed terms. The paper source matched his default branch at this check.
A bounded search for BM and BMI fixed points, βη, variable chains and
additive invariants does not establish priority. The [earlier source
record](../sources/README.md) details access limits.

## Open follow-up

Can a direct syntactic invariant separate all βη reducts of C x from those
of xʳ (C x), for every closed BMI term C and every r > 0, without Chen’s
copying-shape argument? This shorter independent proof is open here.
The nonexistence theorem itself is checked. The outer-word count already
assumes the closed theorem. Imamura’s weak trace distinguishes
[B I I and I](../formal/Weak.lean#L105) even though they are β-convertible,
and ordinary Böhm trees fail to separate [Statman’s example](../formal/Statman.lean).

## Standing publication task

For this and every later update of the project paper, keep the editable
[LaTeX source](../paper/tlca-4.tex) and [matching PDF](../output/pdf/tlca-4.pdf)
together on the public default branch. Follow the [permanent publication
rules](../AGENTS.md). Include a standalone source ZIP with all required
inputs and link the PDF, source, archive and build command from the README.
Build from clean source with bounded resources, inspect the PDF and verify
the files and links on GitHub before reporting completion. Preserve the
research objectives, attribution and distinction between formal proofs and
commentary.

Human review is deferred. No priority claim or external submission.
