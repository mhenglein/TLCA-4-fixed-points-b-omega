# Fixed points from B and ω

**[Read the paper (PDF)](output/pdf/tlca-4.pdf)** · [LaTeX](paper/tlca-4.tex) · [Standalone source ZIP](output/tlca-4-source.zip) · [Lean proofs](formal/) · [Verification record](STATE.md)

[TLCA Problem 4](https://tlca.di.unito.it/opltlca/opltlcasu11.html) asks whether a closed term `Y` built from B and ω can satisfy `Y x = x (Y x)` for a fresh variable `x`.

**No.** This remains impossible with the identity I and parameters distinct from `x`. [Takuma Imamura](https://arxiv.org/abs/2609.21765v3) proved this for weak conversion. [Zhiyang Chen](https://github.com/jeffchen006/bm-fixed-point-combinator/tree/4a36e8bfdf6176d596aadbad60d4154e11afb5fc) proved it for β and βη conversion.

## Which chains have a solution?

Write `R = Y x`. Choose `Y` for each equation, using any variables except `x`. Read chains outside in, so `w = zxu` gives `w[R] = z (x (u R))`.

- **[One chain](formal/Words.lean#L110)** has a solution `R = w[R]` exactly when `w` omits `x`. After λ translation, replacing parameters by I [reduces the chain to a power of x](formal/Prefix.lean#L117). Chen rules out positive powers. Otherwise B, ω and the chain’s letters suffice for forward weak reduction. For example, `Y = ω (B (B z) ω)` gives `R →* z R`.
- **[Two chains](formal/Words.lean#L164)** under β or βη conversion agree for some `Y` exactly when one extends the other by a suffix omitting `x`. The suffix may be empty. Thus `x R = x (z R)` works, while `z R = z (x R)` fails.

Lean checks both criteria for arbitrary names, [characterizes additive weights](formal/Words.lean#L139) and formalizes Chen’s handwritten step for parameters. [Statman’s example](formal/Statman.lean) shows that equal infinite Böhm trees need not imply βη equality.

## Replay

Use Python 3.9+, Git, Lean 4.33.1 and 4.36.0, and Tectonic 0.17.0. The checks include Chen’s Lean proofs and Google DeepMind’s formalization of Imamura’s result.

```sh
python3 scripts/verify.py all --compare
python3 scripts/render.py --check
python3 scripts/package.py
```

From the standalone ZIP, extract both files together and run `SOURCE_DATE_EPOCH=1797206400 tectonic --untrusted tlca-4.tex`.

[Setup and results](STATE.md#replay-the-proofs) · [Portable ZIP](output/tlca-4-local.zip) · [GitHub checks](https://github.com/mhenglein/TLCA-4-fixed-points-b-omega/actions/workflows/verify.yml) · [Sources and attribution](sources/README.md)

Codex prepared the paper and additional proofs. [Human review is pending](reviews/README.md). No priority is claimed.
