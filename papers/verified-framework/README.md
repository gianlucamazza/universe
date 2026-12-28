# Recovery, objectivity and phase identifiability

Working manuscript for review, 28 December 2026.
This supplements the historical [Universe 2.0 note](../universe-2.md) and
does not replace its release certificate.

- [LaTeX source](main.tex); [compiled PDF](main.pdf).
- Evidence snapshot: [acc7d5b5a6d7](https://github.com/gianlucamazza/universe/tree/acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756).
- Formal sources: Universe/Recoverability.lean, Universe/DecoderRobustness.lean,
  Universe/JointScope.lean, Universe/RecordSeparation.lean and the
  descent package. See the [scope note](../joint-theorem-scope.md).

## Reproduce

From this directory:

    python3 check_examples.py
    tectonic --keep-logs main.tex

Alternatively use a complete TeX Live installation and latexmk -pdf main.tex.
The bibliography is embedded in the source.
The standard-library checks cover 2,025 ordered pairs of three-outcome
probability laws on a denominator-8 grid (eight decoders per pair), copied
and parity records, perfect parity and simple phase nuisance examples.
They are exact finite checks, not a proof of the sampling theorem or of Python.

From the pinned repository root, with the required toolchains, use:

    ./verify.sh acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756

See the [historical CI run](https://github.com/gianlucamazza/universe/actions/runs/52281961222).
No new Lean declaration, release or certificate change is included. Historical
RC4 certificate counts are not main-wide coverage counts.

## Review gates

Independently verify the mapping between the prose theorem and rational Lean
contracts, especially fixed gain, independent copies, the risk convention and
the meaning of redundancy. Confirm author attribution and AI disclosure before
external submission. The paper does not claim an unconditional equivalence,
new physics, or scientific priority.
