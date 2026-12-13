# Fixed points from B and ω

**[Read the paper (PDF, 7 pages)](output/pdf/tlca-4.pdf)** · [LaTeX source](paper/tlca-4.tex) · [Lean proofs](formal/) · [Verification guide](STATE.md)

[TLCA Problem 4](https://tlca.di.unito.it/opltlca/opltlcasu11.html) asks whether B and ω can build one expression `Y` that finds a fixed point of any input `x`.

**No.** Choose `Y` before seeing `x`, and the equation `Y x = x (Y x)` is impossible. This holds under weak conversion and under β or βη conversion of the corresponding λ terms. Adding the identity I still gives no solution.

## What the paper adds

Allow `Y` to use variables other than `x`, such as `z`. Write `R = Y x`. Which chains of variables can we apply to `R` and get `R` back?

**A solution exists exactly when the chain leaves out `x`.** For example, `Y = ω (B (B z) ω)` gives `R = z R`.

For two chains, cancel matching outer variables. Under β or βη conversion, a solution exists exactly when one chain is then empty and the rest contains no `x`.

| Equation | Can it hold? | Reason |
| --- | --- | --- |
| `x R = x (z R)` | Yes | Cancel the outer `x`. We can choose `Y` so that `R = z R`. |
| `z R = z (x R)` | No | Cancel the outer `z`. That leaves the original problem. |

Pages 5–6 give the [one-chain proof](formal/Words.lean) and the [two-chain rule](formal/Compare.lean). Page 7 explains why [Statman’s example](formal/Statman.lean) works if we compare infinite Böhm trees.

[Imamura](https://arxiv.org/abs/2609.21765v3) proved the weak result. [Chen](https://github.com/jeffchen006/bm-fixed-point-combinator/tree/4a36e8bfdf6176d596aadbad60d4154e11afb5fc) gave the λ result. We replay Google DeepMind’s and Chen’s Lean proofs and verify Chen’s handwritten argument for terms with parameters.

## Reproduce the work

From the repository root, use Python 3.9+ and Tectonic 0.17.0 to build the paper. To compare a fresh build with the published PDF, add `--check`.

```sh
python3 scripts/render.py
```

With both [Lean toolchains installed](STATE.md#replay-the-proofs), run `python3 scripts/verify.py all --compare`.

[GitHub checks](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/actions/workflows/verify.yml) · [Portable ZIP](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/raw/refs/heads/main/output/tlca-4-local.zip) · [Sources and attribution](sources/README.md) · [Internal AI reviews](reviews/README.md)

Codex prepared the paper and additional Lean proofs. Human review is pending. We make no priority claim.
