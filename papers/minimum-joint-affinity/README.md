# Minimum joint affinity under fixed binary marginals

Working manuscript for review, 28 December 2026.

- [LaTeX source](main.tex); [compiled PDF](main.pdf).
- [Repository literature notes](../prior-art-readers.md).
- Evidence snapshot: [acc7d5b5a6d7](https://github.com/gianlucamazza/universe/tree/acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756).
- Formal source: [TwoUnequalReaders.lean](https://github.com/gianlucamazza/universe/blob/acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756/Universe/TwoUnequalReaders.lean).
  Its rational witness cut is not identical to the real-valued closed interval.
  The upper endpoint and full interval have prose proofs.

## Reproduce

From this directory:

    python3 check_examples.py
    tectonic --keep-logs main.tex

Alternatively use a complete TeX Live installation and latexmk -pdf main.tex.
The bibliography is embedded in the source.
The standalone standard-library checks cover 325 ordered rational pairs
on the denominator-48 grid, four vertices per pair, the equal-error switch,
garbling, and boundary examples. All comparisons in the checks are exact.
These checks do not prove the real theorem.

From the pinned repository root, with the required toolchains, use:

    ./verify.sh acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756

See the [historical CI run](https://github.com/gianlucamazza/universe/actions/runs/52281961222).
No new Lean theorem, release or certificate change is included.

## Review gates

Check the literature for exact Hellinger-affinity minima on fixed-marginal
couplings, independently review the proof and rational witness boundary, and
confirm authorship and disclosure before submission. The result is a law-level
affinity bound, not a physical attainability theorem.
