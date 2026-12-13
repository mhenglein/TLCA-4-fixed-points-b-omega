# Review record

13 December 2026. Two separate Codex reviewers worked read-only. One examined the mathematical argument, the other the formal statements and implementation. They did not edit the proofs or certify the final build. The main session ran the [replays](../results/) and applied the changes below. This is internal AI review. Human peer review remains outside this project.

## Mathematical review

The reviewer independently located Chen’s work and examined the route through the first argument, the restricted use of η, the terminating search for the copying shape and the integer invariant. The reviewer also checked the [original draft](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/48b7c36eda3f6a0223f407317cca7f9e74b70c77/paper/proof.md) against the new Lean modules. The [current paper](../output/pdf/tlca-4.pdf) is typeset from [LaTeX](../paper/tlca-4.tex). No fatal mathematical issue was reported.

- **Open terms.** Substitution must cover repeated parameters and gaps in their indices. The note now explains the order of `Bridge.encode` and `closeVars`. A bound on the endpoints suffices even if a conversion introduces new intermediate terms.
- **BM has no I.** The proof now embeds BM into BMI and passes to λ conversion before replacing the other free names by I. The positive BM witness uses no I.
- **η and redexes.** The explanation now limits Chen’s η argument to the certified family of terms. It also names the applications created by a B contraction in Imamura’s argument.
- **Scope of cancellation.** The two-string proof cancels free variable heads after Church-Rosser. This reasoning would fail for arbitrary heads. The reviewer checked that the statement uses only variables and that the one-string witness is open for a nonempty string.
- **Boundary example.** At the original review, the statement about equal Böhm trees was an inference on paper. The follow-up below adds the formal tree semantics.

## Lean review

The reviewer traced the upstream definitions of the bases, freshness, closedness, directed paths, conversion, binder handling and the exact Problem 5.1. They compared the local bridge and witnesses with those definitions. A follow-up covered the BM specialization and [verifier](../scripts/verify.py). No proof-level discrepancy remained.

- A dedicated [BM theorem](../formal/Bridge.lean) now states both λ readings directly for a BM input. It uses the existing BMI translation after lifting the basis. Lifting introduces no I. The reviewer checked this addition.
- The proof of `problem_5_1` obtains a variable from the proposition’s own `Nonempty V`. The pointwise result then uses closedness at that variable. It needs no additional assumption about the variable set.
- The first full checkout of PaperLib exposed 30 pairs of paths differing only by case on this machine. Each apparent modification matched a pinned blob with the same case-insensitive path. The imported rewriting file was unchanged. The final build uses a clean sparse checkout at the identical revision and verifies that file by its Git blob ID. The redundant checkout was discarded.
- All 13 dependency checkouts passed a separate check including untracked files. The verifier now requires `git status --porcelain --untracked-files=all` to be empty before the integrated build. Git-ignored build caches remain reusable.

A final read-through confirmed the four mathematical clarifications and the stricter dependency check. The Lean reviewer also identified a pending link to the status record. That file is now included. The [status record](../STATE.md) distinguishes exact Lean results, explanatory arguments and limits.

## Follow-up on infinite trees

Two internal AI reviews covered [the observation semantics](../formal/Boehm.lean), [the example](../formal/Statman.lean) and the final theorem in [Weak](../formal/Weak.lean). Neither reported a remaining error in the mathematical statement.

- The mathematical reviewer asked how an index at a child refers to a binder above it. The tree retains the raw indices and binder counts. [Bindings](../formal/Bindings.lean) now resolves them against the full path. The test under one binder checks that index 0 refers to that binder and index k + 1 denotes the original free variable k. The proof checks the outer binder of closed T at every depth.
- The reviewer also flagged coverage of the new binding module. [CheckStandalone](../formal/CheckStandalone.lean) imports it, the integrated root imports those checks, and the verifier includes its hash and two axiom reports. The integrated run also checks the list of local Lean modules.
- The Lean reviewer confirmed that the tree observations use β head normal forms. Ordinary trees need not be η-invariant. The tree proof uses β conversion for the rounds. The earlier directed theorem gives actual β reductions in the named translation. The cross-check identifies the two presentations of T by definition.

The follow-up reviews were read-only for the Lean sources. One reviewer also prepared the first workflow draft. The final workflow uses the Linux Lean archives directly. Human review is deferred.

## Article review

On 13 December 2026 two independent AI readers examined the new [article](../paper/tlca-4.tex). Both worked read-only. The mathematical reader read the text first, then compared it with the [previous edition](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/c6b4dc4845ac9f19ca2a7312a0fdfb508ca5e21d/paper/tlca-4.tex) and the formal results. A second reader checked the Lean statements, dependencies, links and exact axiom counts.

- **Weak conversion.** The article now defines the trace of a terminating run by its final normal form. It explains how adding a prefix shifts each recorded pair and why the two terminal counts of x differ by r.
- **Which terms Lean covers.** The one-chain witness needs only B, M and parameters. The Lean two-chain theorem uses x and numbered parameters. Section 3 also gives the argument for arbitrary variable names on paper. The [named depth theorem](../formal/Bridge.lean#L149) applies to any variable type.
- **Statman’s example.** The appendix links the [standalone rounds](../formal/Statman.lean#L53) using β conversion and the [forward weak reductions](../sources/deepmind/Papers/arxiv_2609_21765/Examples.lean#L564) used for the [forward β result](../formal/Weak.lean#L133). It distinguishes the earlier release links from the pinned declaration links.

Both readers rechecked the relevant changes and reported no remaining discrepancy in those passages. The proof inputs and saved axiom reports are unchanged. Human peer review is deferred.
