# Fixed points from B and ω

**[Read the paper (PDF)](output/pdf/tlca-4.pdf)** · [LaTeX source](paper/tlca-4.tex) · [Standalone source ZIP](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/raw/refs/heads/main/output/tlca-4-source.zip) · [Lean proofs](formal/) · [Verification guide](STATE.md)

[TLCA Problem 4](https://tlca.di.unito.it/opltlca/opltlcasu11.html) asks whether B and ω can build one expression `Y` that finds a fixed point of any input `x`.

**No.** Choose `Y` before seeing `x`, and the equation `Y x = x (Y x)` is impossible. Adding the identity I still gives no solution.

- **Prior work.** [Takuma Imamura](https://arxiv.org/abs/2609.21765v3) proved this for weak conversion. [Zhiyang Chen](https://github.com/jeffchen006/bm-fixed-point-combinator/tree/4a36e8bfdf6176d596aadbad60d4154e11afb5fc) proved it for β and βη conversion of the corresponding λ terms.
- **Our contribution.** We classify chains of variables, verify Chen’s handwritten step for terms with parameters, and formalize [Statman’s infinite Böhm tree](formal/Statman.lean).
- **Status.** Lean checks all three negative results and the infinite tree example. [Human review is pending](reviews/README.md). We make no priority claim.

## Which chains work?

Allow `Y` to use variables other than `x`, such as `z`. Write `R = Y x`.

[One chain](formal/Words.lean) can give back `R` exactly when it leaves out `x`. For example, `Y = ω (B (B z) ω)` gives `R = z R`.

For [two chains](formal/Compare.lean), cancel matching outer variables. Under β or βη conversion, a solution exists exactly when one chain is then empty and the rest contains no `x`.

| Equation | Can it hold? | Reason |
| --- | --- | --- |
| `x R = x (z R)` | Yes | Cancel `x`. The example above gives `R = z R`. |
| `z R = z (x R)` | No | Cancel `z`. That leaves the original problem. |

Lean checks the one-chain criterion for any variable names and the two-chain criterion for numbered parameters. Section 3 proves both criteria for arbitrary variable names. Section 6 shows how two terms can have identical infinite Böhm trees and still differ under βη conversion. Appendix A links the results to their Lean declarations.

## Reproduce the work

The standalone ZIP contains the [manuscript](paper/tlca-4.tex) and [bibliography](paper/references.bib). Unzip it and run `SOURCE_DATE_EPOCH=1797120000 tectonic --untrusted tlca-4.tex` with Tectonic 0.17.0.

From the repository root, use Python 3.9+ and Tectonic 0.17.0. Add `--check` to compare a fresh build with the published PDF.

```sh
python3 scripts/render.py
```

With both [Lean toolchains installed](STATE.md#replay-the-proofs), run `python3 scripts/verify.py all --compare`.

[GitHub checks](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/actions/workflows/verify.yml) · [Portable ZIP](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/raw/refs/heads/main/output/tlca-4-local.zip) · [Sources and attribution](sources/README.md) · [Internal AI reviews](reviews/README.md)

Codex prepared the paper and additional Lean proofs. The checks replay Google DeepMind’s formalization of Imamura’s proof and Chen’s Lean development.
