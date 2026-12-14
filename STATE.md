# Verification record

14 December 2026 · [Paper](output/pdf/tlca-4.pdf) · [Source](paper/tlca-4.tex) · [Review](reviews/README.md) · [Research question](research/problem.md) · [Issue 1](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/issues/1)

## What changed

The revision on `codex/tlca-4-20261214` builds on [main at `600077a`](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/commit/600077a1494d2bdc3abfd16d2e305ed108e2700e). The results below are local checks of the revision. Publication and independent human review remain pending. The pinned [upstream sources](sources/README.md) are unchanged.

- **One obstruction.** Let R = Y x with Y free of x. If R converts to w[R], [`return_count_zero`](formal/Prefix.lean#L117) forces the number of x heads in w to be zero. Replacing other names by I closes Y and reduces the word to a power of x. Chen’s closed theorem excludes every positive power. This one lemma gives both [the open case](formal/Prefix.lean#L131) and [the negative half for a mixed chain](formal/Words.lean#L30). Neither argument uses the project’s two-chain cancellation lemma.
- **Converse.** For a word omitting x, [`construct`](formal/Words.lean#L69) composes its heads and gives an explicit forward BM reduction using no I. The empty word takes zero steps. [`classification`](formal/Words.lean#L110) checks necessity and sufficiency for forward weak reduction and weak conversion over BM and BMI, and for β and βη conversion of BMI translations.
- **How much information is needed?** For one word only the zero test matters. [`additive_returns`](formal/Words.lean#L139) proves that an additive natural-valued weight d vanishes on every word with a forward BM solution exactly when d(w) = countₓ(w) · d([x]). Each other singleton has a witness. Normalizing d([x]) = 1 singles out the count. The zero multiple is allowed without normalization. This statement uses decidable equality for counting and concerns only the outer word. A contraction such as ω x → x x changes the total inside the term.
- **Two words.** Under β or βη, [`compare_chains`](formal/Words.lean#L164) gives an exact test for arbitrary variable types. Cancel matching outer variables. At least one word must run out, and any remaining suffix must omit x. [Necessity](formal/Words.lean#L37) keeps all projections into Chen’s syntax so a map chosen for each pair of heads can distinguish them if they differ. Sufficiency applies the one-word witness under the common prefix. Equal counts [are necessary](formal/Compare.lean#L81) but do not distinguish z R from u R for distinct variables z and u.

The five revised proof files (`Prefix`, `Compare`, `Bridge`, `Weak`, `Words`) went from 788 to 770 physical lines including comments and the new results. The two check files gained 41 lines, bringing all local Lean files from 1,452 to 1,475 lines. The [review record](reviews/README.md#14-december-2026) describes the compatibility and dependency checks.

## Publication record

The [article](output/pdf/tlca-4.pdf) builds from [LaTeX](paper/tlca-4.tex) and [BibTeX](paper/references.bib). All eleven A4 pages were inspected after rendering. The final logs contained no typesetting or bibliography warnings. All 82 internal links resolved and all 25 declaration links matched their pinned sources. Appendix A identifies the historical links and gives the names of the new declarations in the accompanying sources. The external URL set is unchanged from the ten-page [base edition](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/600077a1494d2bdc3abfd16d2e305ed108e2700e/output/pdf/tlca-4.pdf). See the [manifest](CHECKSUMS.sha256), [publication instructions](AGENTS.md) and [source access limits](sources/README.md#böhm-trees).

Tectonic 0.17.0 reproduced the PDF byte for byte from both the checkout and the isolated two-file source archive. The extracted portable ZIP passed all 43 manifest checks.

The public [standalone source](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/raw/refs/heads/main/output/tlca-4-source.zip) and [portable download](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/raw/refs/heads/main/output/tlca-4-local.zip) follow `main`. Use the archives in this checkout to reproduce this revision.

### Earlier editions

The [paper commit `f090425`](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/commit/f090425b92d07277c912518b48499b7453d992c6) on 13 December 2026 put the seven-page LaTeX paper first and retired the duplicate draft. The [earlier PDF](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/blob/c6b4dc4845ac9f19ca2a7312a0fdfb508ca5e21d/output/pdf/tlca-4.pdf) remains in the repository history. The former [draft link](paper/proof.md) now points to the PDF and source. The [review record](reviews/README.md) links to the original text.

Tectonic 0.17.0 reproduced that earlier PDF byte for byte. Its SHA-256 was `26d3057752c09f15fbf1754289a729391eb8ae732c4a741999397eae97968f26`. See the [Lean checks for that commit](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/actions/runs/49119843254) and [main branch history](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/commits/main/).

At the 13 December cleanup, only `main` existed locally and on GitHub. There were no open issues or pull requests. No proof changes or branch deletions were needed. The original problem and the stated extensions have complete Lean proofs. Human review is deferred. [Scope limits](#remaining-limits) apply.

## Results and attribution

The answer to TLCA 4 is **no**. Both ω and M send an argument to its self-application. Weak equational conversion permits either direction at each step. Its failure also excludes a path using contractions alone. Both conclusions remain valid with I. Ordinary β and βη conversion give the same negative answer after λ translation.

The following statements fix the exact scope. In the positive-power obstruction, x is a variable, Y contains no x, and r is any positive integer. The closed fixed-point question follows by taking r = 1. A variable supply must contain a test variable. There is no restriction on the intermediate λ terms of a conversion.

| Work | What to inspect |
| --- | --- |
| Imamura’s trace proof, replayed from Google DeepMind | [MainTheorem](sources/deepmind/Papers/arxiv_2609_21765/MainTheorem.lean) proves the BM and BMI results for weak conversion, including all powers and other parameters. |
| Chen’s λ result, replayed from the pinned release | [Original archive](sources/min2_final5.tar.gz), `TBeta.no_fix_xr` for closed BMI. The Boolean selects β when false and βη when true. The archive’s `Audit.lean` restates the signatures. |
| Lean completion of Chen’s handwritten open case | [Prefix](formal/Prefix.lean), `TLCA4.open_no_fix`. One finite bound suffices to replace every parameter at the endpoints by I. The closed theorem then applies. |
| Connection to Imamura’s precise follow-up | [`TLCA4.Bridge.problem_5_1`](formal/Bridge.lean#L181) proves the negation of the [upstream proposition](sources/deepmind/Papers/arxiv_2609_21765/Examples.lean). The same file proves the two pointwise results and `bm_no_lambda` for BM lifted to BMI. |
| Directed reduction and boundary cases | [Weak](formal/Weak.lean) gives BM and BMI forward impossibility, simulation by β, the B I I example and [Statman’s arbitrary finite prefixes](formal/Weak.lean#L113). |
| Infinite trees | [Boehm](formal/Boehm.lean) proves β invariance and the equivalence with finite prefixes. [Statman](formal/Statman.lean) computes both the applied and closed trees. [Bindings](formal/Bindings.lean) resolves ancestors. [Weak](formal/Weak.lean) connects the exact upstream term in `statman_boehm`. |
| Extension developed here | [Prefix](formal/Prefix.lean#L166) and [Compare](formal/Compare.lean#L70) prove the one- and two-chain λ criteria for numbered parameters. [Words](formal/Words.lean) covers arbitrary names. No priority claim. |

For the chain results, we ask whether a candidate exists. The choice can depend on the chain. Other free variables are allowed. For each *fixed* x-free Y the [depths xⁿ (Y x)](formal/Bridge.lean#L143) are pairwise distinct under both λ conversions. The two-chain theorem requires neither an enumeration nor decidable equality on names. It makes no assertion about arbitrary λ contexts or directed paths between two strings.

## Rebuild the paper

The [standalone source ZIP](output/tlca-4-source.zip) contains only `tlca-4.tex` and `references.bib`. Extract them together. With Tectonic 0.17.0 and the default TeX bundle v33, run the following command in that directory. Tectonic runs BibTeX automatically.

```sh
SOURCE_DATE_EPOCH=1797206400 tectonic --untrusted tlca-4.tex
```

In a Git checkout, the [build script](scripts/render.py) copies those same inputs to a fresh directory. It fixes the timestamp and checks the TeX and BibTeX logs. Use Python 3.9+ with the same Tectonic version.

- To check the existing [PDF](output/pdf/tlca-4.pdf) byte for byte without overwriting it, run `python3 scripts/render.py --check`.
- To regenerate it, run `python3 scripts/render.py`. Tectonic downloads missing packages and fonts on first use. Add `--only-cached` once they are cached to work offline.

The [portable ZIP](output/tlca-4-local.zip) contains the paper, its source, the Lean files, both upstream releases and the saved checks. It omits compilers, package caches and Lean build outputs. After extracting it, run `shasum -a 256 -c CHECKSUMS.sha256` inside the enclosed directory.

## Replay the proofs

Use Python 3.9+, Git and the Lean versions below. Run these commands from the project root, or run `python3 scripts/verify.py all --compare` for both.

```sh
python3 scripts/verify.py standalone --compare
python3 scripts/verify.py integrated --compare
```

The standalone run uses Lean 4.33.1, the bundled Chen archive and no external library. It covers the closed proof, the open case, the chain results and the full Böhm-tree example in Chen’s syntax. The integrated run adds the DeepMind development, Imamura’s original weak result, Problem 5.1 and the forward reductions. It uses Lean 4.36.0 and fetches missing pinned packages from GitHub.

[The verifier](scripts/verify.py) looks for Lean in `~/.local/share/lean/<version>/bin` or uses Elan on `PATH`. Override the binary directories with `LEAN_4_33_1_BIN` and `LEAN_4_36_0_BIN`. It checks compiler commits and creates a new directory under `work/` for each run. Only pinned package checkouts and their build caches are reused. Set `LEAN_NUM_THREADS=1` to limit Lean to one worker. The default is two.

## Read the results

[Each saved result](results/) lists the compiler version and commit, input hashes, dependency revisions, exact axiom sets, kernel replay root and exit code. The comparison leaves the saved results unchanged. Build logs and intermediate files stay in `work/`.

| Mode | Compiler | Fresh root | Local reports | Chen reports | Distinct names |
| --- | --- | --- | ---: | ---: | ---: |
| [Standalone](results/standalone.json) | Lean 4.33.1 | [CheckStandalone](formal/CheckStandalone.lean) | 23 | 10 | 31 |
| [Integrated](results/integrated.json) | Lean 4.36.0 | [CheckIntegrated](formal/CheckIntegrated.lean) | 53 | 10 | 61 |

The integrated root imports the standalone checks. In each run, two reports overlap with Chen’s audit, `TBeta.no_fix_xr` and `TBeta.no_fix_var`. The counts are for reports, including upstream declarations inspected from the local files. They do not count new theorems.

- **Axioms.** Exactly 54 of the 61 integrated names use `propext`, `Classical.choice` and `Quot.sound`, including the main results. Three use only `propext` and `Quot.sound`, two use only `propext`, and two use none. No audited result uses another axiom. The verifier checks exact sets for each declaration. Tests on altered output rejected missing, duplicated, extra and empty reports, a substituted axiom and a missing axiom.
- **Build and replay.** The verifier extracts the original Chen release into an empty directory. The integrated build also copies the unchanged DeepMind project into that run’s directory. It checks 13 package revisions against the pinned manifest. The package checkouts and ignored build caches can be reused. `leanchecker --fresh --verbose` replays the root and its imported declarations in a fresh Lean kernel. It uses Lean’s own checker. The package cache and compilers are outside the ZIP.
- **Source checks.** The verifier scans 12 Chen proof modules plus 6 local modules in standalone mode. Integrated mode scans the 12, the 7 DeepMind modules and all 10 local modules. It rejects proof placeholders, custom axiom declarations and selected unsafe shortcuts in those sources. This text scan supplements the kernel and axiom checks. It does not cover the full transitive library source.
- **Warnings.** Local modules compile with warnings treated as errors. On Lean 4.36.0 the unmodified Chen code reports deprecated lemma names and an unused simplifier argument. They do not change the checked statements.

## Infinite tree check

The tree assigns an observation to every finite path. A head normal form has a variable under zero or more binders and an ordered list of arguments. At a valid path without a head normal form, the answer is bottom. All descendants of bottom and out-of-range children are absent. The proof uses Church-Rosser to show that any reachable head normal form gives the same observations. The function is noncomputable. This avoids assuming a decision procedure for solvability.

For Statman’s closed term, Lean verifies that the root has one binder and each later head refers to it. For T x, every path of zeros ends at x with one child. A nonzero child number leaves the tree. The same holds for x (T x). The [controls](formal/CheckStandalone.lean) cover the loop M M and a branching term with both a variable and a bottom child. The [scope control](formal/Bindings.lean) checks bound and free indices under a parent binder.

## GitHub checks

[GitHub Actions](.github/workflows/verify.yml) runs both jobs on pushes to `main`, on pull requests and on manual requests. The jobs use Ubuntu 24.04, a commit-pinned checkout action and SHA-256 pins for the Linux Lean archives. Each run checks the file manifest, loads a clean toolchain and executes the same replay command as the local verifier. The integrated job fetches the pinned dependencies. The comparison allows the platform string in the Lean banner to differ. The compiler version, commit and release build, input hashes, exact axioms, dependency revisions, proof scan count, replay root and exit code must match.

## Update the package

After changing proof inputs, run `python3 scripts/verify.py all --record` and inspect both results. For a paper change, rebuild from LaTeX and inspect the PDF. Once Git tracks the intended files, use `python3 scripts/package.py --write` to update the source ZIP, manifest and full ZIP, then `python3 scripts/package.py` to verify them.

## Remaining limits

Lean proves the stated negative results, both chain criteria over arbitrary variable types, the additive-weight characterization and the infinite Böhm-tree equality. The calculation uses ordinary β head normal forms. It makes no claim that ordinary Böhm trees are invariant under η. The general theory of λ models identifying equal trees is outside this development.

Section 5 of the article sketches Chen’s closed proof and uses the pinned, checked theorem as a lemma. Historical source access and search limits are recorded in [Sources](sources/README.md). Neither the literature search nor internal AI review establishes novelty. The [open follow-up](research/problem.md#open-follow-up) concerns a different proof of the closed case.
