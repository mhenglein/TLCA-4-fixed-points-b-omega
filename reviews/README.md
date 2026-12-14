# Review record

## 14 December 2026

Two independent Codex reviewers worked read-only, one on mathematics and the revised article, the other on the Lean proofs and their dependencies. These are AI reviews. Human review is still pending. The main session performed the builds and comparisons.

- **Which count?** The mathematical reader checked the [revision](../paper/tlca-4.tex) against the preceding article and the Lean statements. The abstract now states that Y must omit x. The zero test concerns one word. The additive result is restricted to natural-valued weights, and uniqueness needs normalization at x. A final read caught an overstatement before the proposition. The witnesses force zero weight on every other singleton and leave the weight of x free. Two distinct heads may have the same count. The text gives an erasing λ head to show why cancellation is limited to variables.
- **Proof dependencies.** The Lean reviewer flagged a draft that passed through two-chain cancellation even for the original problem. The revised [projection](../formal/Bridge.lean#L137) isolates x. A traversal of the local Lean declaration bodies confirmed that `problem_5_1`, `open_no_fix` and `classification` reach `return_count_zero` and `TBeta.no_fix_xr` without `TLCA4.cancel`. The forward [BM witness](../formal/Words.lean#L69) needs neither. Comparing two chains or two depths also uses cancellation. This inspection stops at the upstream results.
- **Quantifiers.** Both readers checked that [cancellation](../formal/Words.lean#L37) preserves conversion under every projection, that the heads can be distinguished even for an uncountable variable supply and that one fresh candidate works on both sides. The description of [the encoding](../formal/Bridge.lean#L20) now distinguishes the different maps. The witness for a nonempty suffix may use parameters.
- **Compatibility.** An early change to `Compatible` broke an old simplification test. Restoring its definition fixed the test. Both original check files compiled against the revised modules on their respective toolchains. On Lean 4.36.0 the printed types of all 66 original public declarations in the five affected proof files agreed after expanding the `Word` abbreviation and normalizing whitespace. The old axiom sets were unchanged. The verifier now respects `LEAN_NUM_THREADS` and checks five more declarations in integrated mode.
- **Controls.** The [standalone checks](../formal/CheckStandalone.lean#L29) cover the empty word and repeated heads. The [integrated checks](../formal/CheckIntegrated.lean#L33) include a repeated suffix on the left, unequal heads after a common prefix, arbitrary names and the normalized weight. Tests with corrupted replay evidence rejected missing, duplicate, extra or empty reports, substitution or removal of an axiom, and changes to each of seven receipt fields in both modes.

## 13 December 2026

Two separate Codex reviewers worked read-only. One examined the mathematical argument, the other the formal statements and implementation. They did not edit the proofs or certify the final build. The main session ran the [replays](../results/) and applied the changes below. This is internal AI review. Human peer review remains outside this project.

## Mathematical review

The reviewer independently located Chen’s work and examined the route through the first argument, the restricted use of η, the terminating search for the copying shape and the integer invariant. The reviewer also checked the [original draft](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/48b7c36eda3f6a0223f407317cca7f9e74b70c77/paper/proof.md) against the new Lean modules. The [13 December paper](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/600077a1494d2bdc3abfd16d2e305ed108e2700e/output/pdf/tlca-4.pdf) is typeset from [LaTeX](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/600077a1494d2bdc3abfd16d2e305ed108e2700e/paper/tlca-4.tex). No fatal mathematical issue was reported.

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

On 13 December 2026 two independent AI readers examined the new [article](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/600077a1494d2bdc3abfd16d2e305ed108e2700e/paper/tlca-4.tex). Both worked read-only. The mathematical reader read the text first, then compared it with the [previous edition](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/c6b4dc4845ac9f19ca2a7312a0fdfb508ca5e21d/paper/tlca-4.tex) and the formal results. A second reader checked the Lean statements, dependencies, links and exact axiom counts.

- **Weak conversion.** The article now defines the trace of a terminating run by its final normal form. It explains how adding a prefix shifts each recorded pair and why the two terminal counts of x differ by r.
- **Which terms Lean covers.** The one-chain witness needs only B, M and parameters. In this edition the Lean two-chain theorem used x and numbered parameters. Section 3 also gives the argument for arbitrary variable names on paper. The [named depth theorem](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/600077a1494d2bdc3abfd16d2e305ed108e2700e/formal/Bridge.lean#L149) applies to any variable type.
- **Statman’s example.** The appendix links the [standalone rounds](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/600077a1494d2bdc3abfd16d2e305ed108e2700e/formal/Statman.lean#L53) using β conversion and the [forward weak reductions](../sources/deepmind/Papers/arxiv_2609_21765/Examples.lean#L564) used for the [forward β result](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/600077a1494d2bdc3abfd16d2e305ed108e2700e/formal/Weak.lean#L133). It distinguishes the earlier release links from the pinned declaration links.

Both readers rechecked the relevant changes and reported no remaining discrepancy in those passages. The proof inputs and saved axiom reports were unchanged in that edition. Human peer review is deferred.
