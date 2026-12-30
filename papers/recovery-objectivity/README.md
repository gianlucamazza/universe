# What Remains After a Quantum Measurement?

Recovery, objectivity and phase identifiability

Reading edition, 29 December 2026. The current PDF uses pdfLaTeX with the shared style in the parent directory and a local vector figure. Retain the directory structure for local builds. The notes below record the earlier evidence review.

Scoped inequalities and counterexamples, with pointers to machine-checked
rational statements. Working manuscript for review, 28 December 2026.
The manuscript is not formally verified, and Proposition 1 as printed is
proved only on paper.
This supplements the historical [Universe 2.0 note](../universe-2.md) and
does not replace its release certificate.

- [LaTeX source](main.tex); [compiled PDF](main.pdf).
- Evidence snapshot: [acc7d5b5a6d7](https://github.com/gianlucamazza/universe/tree/acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756).
- Formal sources: Universe/Recoverability.lean, Universe/ObserverInformation.lean,
  Universe/JointReaders.lean, Universe/DecoderRobustness.lean,
  Universe/AdaptivePhase.lean, Universe/CollectiveCopies.lean,
  Universe/RedundancyCount.lean, Universe/RecordSeparation.lean,
  Universe/JointScope.lean, Universe/FiniteIdentifiability.lean,
  Universe/RankOne.lean, Universe/DiagonalWords.lean and the Mathlib package descent/. See the
  [scope note](../joint-theorem-scope.md) and, for the sources of the
  block-parity examples, the [prior-art note](../prior-art-redundancy.md).

[Draft request for specialist review](reviewer-packet.md). No review has been received.

## Reproduce

From this directory:

    python3 check_examples.py
    tectonic --keep-logs main.tex

Alternatively use a complete TeX Live installation and latexmk -pdf main.tex.
The bibliography is embedded in the source.
`check_examples.py` runs seven tests with the standard library only, in exact
rational arithmetic (`fractions`, no floating point):

- On the 2,025 ordered pairs of three-outcome laws with denominator 8:
  `(1 − 2e)² ≤ I` and `1 − I ≤ 4e(1 − e)` for all eight decoders of each pair.
- On the same pairs, `B² ≤ 1 − I` for the affinity `B = Σ√(PQ)`: exactly on the
  705 pairs where `B²` is rational (equality on 117 of them), and through a
  rational upper bracket of `B` on the other 1,320.
- On the 213 pairs whose three products are rational squares, `V² ≤ B²` and
  `V² + I ≤ 1` for 512 Gaussian-rational compatible gains per pair.
- The eight-outcome copy and parity laws: `I = 49/625`, Bayes error `9/25` and
  affinity `24/25`, each computed from the laws; error `9/25` on every single
  copied bit; equal marginals on every proper subset of the parity bits.
- The perfect parity record: joint error `0`, affinity `0`, error `1/2` on every
  proper subset.
- The two binary records of `Universe.JointScope.uneven_errors`: the same best
  error `1/50`, with `1/25 < 1/13 < 49/625`.
- Outcome laws of six quadrature directions, for one copy and for an adaptive
  strategy on four copies: equal for the gain and phase pairs `(3/5, 1)` and
  `(−3/5, −1)`, different for `(3/5, 1)` and `(3/5, −1)`, uniform at zero gain.

They are finite checks of the paper's formulas, not a proof of the sampling
theorems, of the Lean statements or of the repository's Python.

From the pinned repository root, with the required toolchains, use:

    ./verify.sh acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756

See the [CI run](https://github.com/gianlucamazza/universe/actions/runs/52281961222).
No new Lean declaration, release or certificate change is included. Historical
RC4 certificate counts are not main-wide coverage counts.

## Review gates

Independently verify the mapping between the prose theorem and rational Lean
contracts, especially fixed gain, independent copies, the risk convention and
the meaning of redundancy. Confirm author attribution and AI disclosure before
external submission. The paper does not claim an unconditional equivalence,
new physics, or scientific priority.
