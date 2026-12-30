# How Much Can Two Observers Know Together?

The minimum joint affinity of two binary readers with mirrored errors

Reading edition, 29 December 2026. The current PDF uses pdfLaTeX with the shared style in the parent directory and a local vector figure. Retain the directory structure for local builds. The notes below record the earlier evidence review.

Working manuscript for review, 28 December 2026.

- [LaTeX source](main.tex); [compiled PDF](main.pdf).
- [Repository literature notes](../prior-art-readers.md).
- Evidence snapshot: [acc7d5b5a6d7](https://github.com/gianlucamazza/universe/tree/acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756).
- Formal source: [TwoUnequalReaders.lean](https://github.com/gianlucamazza/universe/blob/acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756/Universe/TwoUnequalReaders.lean).
  `Universe.TwoUnequalReaders.least_cut` is about the unsquared affinity, with
  rational parameters and a set of rational lower witnesses; it has no upper
  endpoint. That the supremum of the admitted rationals is the square root of
  the minimum is prose, not Lean. The upper endpoint `4a(1 − a)` and the full
  interval have prose proofs; the upper endpoint is the known data-processing
  bound, and only the closed-form minimum is a candidate contribution.

[Draft request for specialist review](reviewer-packet.md). No review has been received.

## Reproduce

From this directory:

    python3 check_examples.py
    tectonic --keep-logs main.tex

Alternatively use a complete TeX Live installation and latexmk -pdf main.tex.
The bibliography is embedded in the source.
The standalone standard-library script uses exact rational arithmetic only,
with no floating-point number. It checks:

- on the 325 pairs `a ≤ b` of the denominator-48 grid, that the closed form is
  the least of the four squared vertex affinities (1300 vertex laws), by exact
  radical comparisons;
- on the 300 pairs with `a > 0`, at the 13 × 13 interior points
  `t, u = a·k/14` (50700 points), with rational square-root brackets of width
  at most `10⁻¹²` per root, that `B` is strictly above the vertex minimum, and
  that `B² ≤ 4a(1 − a)`, strictly except at 54 points where equality is exact
  (41 garbling laws, and 13 points with `P = Q` at `a = b = 1/2`);
- on the 325 pairs, that the garbling law belongs to the family, with
  `t = u = a(1 − r)`, and that its `B²`, computed exactly from the law, is
  `4a(1 − a)`;
- at the 25 grid values of `e`, the equal-error vertex values computed from
  the laws, with the crossing at `e = 1/6`;
- the examples `e = 9/25` (`63/625 < 324/625`, maximum `576/625`) and
  `e = 1/2` (minimum zero).

These are finite checks; they do not prove the real theorem.

From the pinned repository root, with the required toolchains, use:

    ./verify.sh acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756

See the [historical CI run](https://github.com/gianlucamazza/universe/actions/runs/52281961222)
(jobs `lean`, `descent`, `markdown`, `python (3.11)`, `python (3.14)`).
No new Lean theorem, release or certificate change is included.

## Review gates

Check the literature for exact Hellinger-affinity minima on fixed-marginal
couplings, independently review the proof and rational witness boundary, and
confirm authorship and disclosure before submission. The result is a law-level
affinity bound, not a physical attainability theorem.
