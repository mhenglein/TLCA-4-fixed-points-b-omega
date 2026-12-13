# Verification record

Local snapshot for 13 December 2026. The research question and planned checks are in [the task note](research/problem.md). See the [proof](paper/proof.md), [sources](sources/README.md) and [review record](reviews/README.md).

## Result and ownership

The answer to TLCA 4 is **no**. Both ω and M send an argument to its self-application. Weak equational conversion permits either direction at each step. Its failure also excludes a path using contractions alone. Both conclusions remain valid with I. Ordinary β and βη conversion give the same negative answer after λ translation.

The following statements fix the exact scope. In every negative pointwise statement, x is a variable, Y contains no x, and r is any positive integer. The closed fixed-point question follows by taking r = 1. A variable supply must contain a test variable. There is no restriction on the intermediate λ terms of a conversion.

| Work | What to inspect |
| --- | --- |
| Imamura’s trace proof, replayed from Google DeepMind | [MainTheorem](sources/deepmind/Papers/arxiv_2609_21765/MainTheorem.lean) proves the BM and BMI results for weak conversion, including all powers and other parameters. |
| Chen’s λ result, replayed from the pinned release | [Original archive](sources/min2_final5.tar.gz), `TBeta.no_fix_xr` for closed BMI. The Boolean selects β when false and βη when true. The archive’s `Audit.lean` restates the signatures. |
| Lean completion of Chen’s handwritten open case | [Prefix](formal/Prefix.lean), `TLCA4.open_no_fix`. One finite bound suffices to replace every parameter at the endpoints by I. The closed theorem then applies. |
| Connection to Imamura’s precise follow-up | [Bridge](formal/Bridge.lean), `TLCA4.Bridge.problem_5_1` proves the negation of the [upstream proposition](sources/deepmind/Papers/arxiv_2609_21765/Examples.lean). The same file proves the two pointwise results and `bm_no_lambda` for BM lifted to BMI. |
| Directed reduction and boundary cases | [Weak](formal/Weak.lean) gives BM and BMI forward impossibility, simulation by β, the B I I example and Statman’s arbitrary finite prefixes. |
| Extension developed here | [Words](formal/Words.lean), `TLCA4.Heads.classification` handles strings of variable heads with six readings. [Compare](formal/Compare.lean), `TLCA4.compare_words` handles two strings at β and βη. No priority claim. |

In the string results, the candidate is existential and can depend on the string. Other free variables are allowed. For each *fixed* x-free Y all the depths xⁿ (Y x) are pairwise distinct. The two-string theorem uses a distinguished x and natural numbers for other names. It makes no assertion about arbitrary λ contexts or directed paths between two strings.

## Check evidence

Run [the verifier](scripts/verify.py) from the project directory with `python3 scripts/verify.py all`. Existing receipts are replaced only with `--record` and only on success of the corresponding mode. Build logs and intermediate files stay in `work/`. The logs identify which root was replayed. Each [receipt](results/) gives the compiler version and commit, input hashes, dependency revisions, exact axiom lists, replay root and exit code.

| Mode | Compiler | Fresh root | Local reports | Chen reports | Distinct names |
| --- | --- | --- | ---: | ---: | ---: |
| [Standalone](results/standalone.json) | Lean 4.33.1 | [CheckStandalone](formal/CheckStandalone.lean) | 7 | 10 | 15 |
| [Integrated](results/integrated.json) | Lean 4.36.0 | [CheckIntegrated](formal/CheckIntegrated.lean) | 33 | 10 | 41 |

The integrated root imports the standalone checks. In each run, two reports overlap with Chen’s audit, `TBeta.no_fix_xr` and `TBeta.no_fix_var`. The counts are for reports, including upstream declarations inspected from the local files. They do not count new theorems.

- **Axioms.** Exactly 35 of the 41 integrated names use `propext`, `Classical.choice` and `Quot.sound`, including the main results. Three use only `propext` and `Quot.sound`, two use only `propext`, and one uses none. No audited result uses another axiom. The verifier checks exact sets for each declaration. Tests on altered output rejected missing, duplicated, extra and empty reports, a substituted axiom and a missing axiom.
- **Build and replay.** The verifier extracts the original Chen release into an empty directory. The integrated build also copies the unchanged DeepMind project into that run’s directory. It checks 13 package revisions against the pinned manifest. The package checkouts and ignored build caches can be reused. `leanchecker --fresh --verbose` replays the root and its imported declarations in a fresh Lean kernel. It uses Lean’s own checker. The package cache and compilers are outside the ZIP.
- **Source checks.** The verifier scans 12 Chen proof modules plus 3 local modules in standalone mode. Integrated mode scans the 12, the 7 DeepMind modules and all 7 local modules. It rejects proof placeholders, custom axiom declarations and selected unsafe shortcuts in those sources. This text scan supplements the kernel and axiom checks. It does not cover the full transitive library source.
- **Warnings.** Local modules compile with warnings treated as errors. On Lean 4.36.0 the unmodified Chen code reports deprecated lemma names and an unused simplifier argument. They do not change the checked statements.

## Remaining limits

All the listed negative results, the one-string equivalences and the two-string β and βη criterion have Lean proofs. The Böhm-tree conclusion in the note uses the usual mathematical interpretation of every finite unary prefix. Lean proves the prefix reductions and βη separation. It does not define or compare infinite trees.

The six-page note sketches Chen’s closed proof and uses the pinned, checked theorem as a lemma. Historical source access and search limits are recorded in [Sources](sources/README.md). Neither the literature search nor internal AI review establishes novelty. No external review, publication or change to a shared index is part of this work.
