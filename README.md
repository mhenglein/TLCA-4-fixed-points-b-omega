# TLCA Problem 4. Fixed points from B and ω

**No closed combination of B and ω is a fixed-point combinator under weak, β or βη conversion.** Adding I still gives no solution. Equality of Böhm trees gives a different answer. [The original question](https://tlca.di.unito.it/opltlca/opltlcasu11.html) uses ω x → x x. This is Imamura’s M. The capital Ω sometimes used for self-application of ω is a different term.

A fixed point for a given x is easy. Set A = B x M. Then

```text
M A → A A = B x M A → x (M A).
```

The construction uses x. A uniform selector would have to choose Y first and satisfy Y x = x (Y x) at a fresh x. The negative result covers every x-free finite BMI term Y, even with other parameters, and every positive power xʳ (Y x).

[Seven-page proof](output/pdf/tlca-4.pdf) · [Readable source](paper/proof.md) · [Source history and pins](sources/README.md) · [Reviews](reviews/README.md) · [Status](STATE.md)

## What was checked

| Reading | Result | Evidence |
| --- | --- | --- |
| Forward weak reduction | No path Y x →* xʳ (Y x) | [BM and BMI corollaries](formal/Weak.lean) |
| Weak conversion | No finite zigzag of contractions and reverse contractions | [Imamura’s theorem in Google DeepMind’s formalization](sources/deepmind/Papers/arxiv_2609_21765/MainTheorem.lean) |
| Full β and βη conversion | No equation after translating B, M, I to ordinary λ terms | [Chen’s closed result](https://github.com/jeffchen006/bm-fixed-point-combinator/blob/4a36e8bfdf6176d596aadbad60d4154e11afb5fc/lean/min2/TBeta/Main.lean), [open case](formal/Prefix.lean) and [translation proof](formal/Bridge.lean) |
| Equal Böhm trees | Statman’s T = B M (B (B M) B) works in any theory identifying equal Böhm trees | [Infinite tree and βη separation](formal/Statman.lean), [binder check](formal/Bindings.lean) |

[Imamura](https://arxiv.org/abs/2609.21765v3) proved the weak result. [Zhiyang Chen](https://github.com/jeffchen006/bm-fixed-point-combinator/tree/4a36e8bfdf6176d596aadbad60d4154e11afb5fc) gave the λ result in an AI-assisted preprint without peer review. This project replays both developments, formalizes Chen’s handwritten step for open candidates, and proves the literal negation of the proposition left in [DeepMind’s Examples](sources/deepmind/Papers/arxiv_2609_21765/Examples.lean).

## What the infinite tree shows

Statman’s example T passes a weaker test for being a fixed-point combinator. Both T x and x (T x) have the infinite tree x (x (x …)). They remain distinct under βη conversion. Ordinary Böhm trees are invariant under β. They need not be invariant under η.

[The tree definition](formal/Boehm.lean) covers every finite path in a possibly infinite tree. A node records the binder count, head variable and arity. A divergent child with no head normal form is different from an absent child. Lean proves that the infinite unary tree occurs exactly when every finite unary prefix can be reached by forward β reduction.

[Statman’s term](formal/Statman.lean) also has the expected tree as a closed term, λa. a (a (a …)). [The binding proof](formal/Bindings.lean) checks that each head refers back to the single outer binder. [The integrated theorem](formal/Weak.lean) checks the correspondence with the term in the pinned DeepMind proof. This formalizes the example discussed by Statman, Imamura and Chen.

## An extension proved here

Read a string as nested variable heads, so z x wraps a term t as z (x t). For a given string w, **some x-free Y solves Y x = w[Y x] exactly when w omits x**. Parameters other than x may occur in Y. This holds even if a positive witness must use only B, M and parameters and unfold by forward reduction. [The six readings are checked together](formal/Words.lean).

For example, Y = M (B (B z) M) satisfies Y x →* z (Y x). Inserting x to ask for z (x (Y x)) rules out every candidate.

For β and βη, two strings can agree on the same Y x for some x-free Y exactly when one extends the other by a suffix omitting x. This includes equality of the strings. [The two-string theorem](formal/Compare.lean) also gives pairwise distinction of all depths xⁿ (Y x) for each fixed candidate.

## Automated verification

[GitHub Actions](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/actions/workflows/verify.yml) runs on pushes to main, pull requests and manual requests. [The workflow](.github/workflows/verify.yml) checks file hashes, installs the two pinned Linux versions of Lean and runs the checks below in separate jobs. Each job rebuilds, audits the axioms and replays the declarations in a fresh kernel. The evidence must match the saved receipt apart from the compiler platform.

## Replay locally

The portable ZIP contains the proof, source files, both upstream releases and recorded checks. It omits compilers, package caches and build outputs. After unzipping, verify the contents with `shasum -a 256 -c CHECKSUMS.sha256` from the enclosed directory.

Run from this directory with Python 3.9 or later, Git and the indicated Lean toolchains.

```sh
python3 scripts/verify.py standalone --compare
python3 scripts/verify.py integrated --compare
```

The first command uses Lean 4.33.1, the bundled Chen archive and no external library. It covers the closed proof, the open case, the string results and the full Böhm-tree example in Chen’s syntax. The second uses Lean 4.36.0 for both developments together, including the original weak result, the exact Problem 5.1 and the forward witnesses. It fetches the pinned packages from GitHub if missing. Allow extra time and disk space on a first build.

The verifier recognizes Lean under `~/.local/share/lean/<version>/bin`, or through Elan on PATH. Set `LEAN_4_33_1_BIN` and `LEAN_4_36_0_BIN` to use other binary directories. It checks compiler commits and creates a new build directory under `work/`. Only pinned package checkouts and their build caches are reused. Each run invokes `leanchecker --fresh` on a root importing all the relevant proof modules.

[Standalone receipt](results/standalone.json) · [Integrated receipt](results/integrated.json) · [Verifier](scripts/verify.py)

The receipts record the exact axiom set of each audited theorem and hashes of the inputs. After changing proof inputs, run `python3 scripts/verify.py all --record` and inspect the results. With all intended files tracked, run `python3 scripts/package.py --write` to refresh the manifest and portable ZIP. Run `python3 scripts/package.py` to check them in a Git checkout. The optional [PDF renderer](scripts/render.py) uses ReportLab, Linux Libertine and Noto Sans. Set `TLCA_FONTS` to the directory of LibreOffice TrueType fonts if the bundled runtime is absent.

Codex prepared this note, the extra Lean proofs and the verification workflow. The internal mathematical and Lean reviews do not establish priority or human peer review.
