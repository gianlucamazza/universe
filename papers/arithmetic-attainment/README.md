# Arithmetic attainment of the trace-norm bound over Gaussian rational unitaries

Working manuscript for review, 28 December 2026.

- [LaTeX source](main.tex); [compiled PDF](main.pdf).
- [Existing literature review](prior-art.md). The additional Miatto citation
  concerns the complex erasure problem, not the exact rational attainment claim.
- Evidence snapshot: [acc7d5b5a6d7](https://github.com/gianlucamazza/universe/tree/acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756).
- Formalization: the descent package, Universe/DiagonalWords.lean,
  Universe/RankOne.lean and Universe/VisibilityMaximum.lean.
  The manuscript distinguishes prose-only generalizations from Lean statements.

## Reproduce

From this directory, execute:

    python3 check_examples.py
    tectonic --keep-logs main.tex

Alternatively use a complete TeX Live installation and latexmk -pdf main.tex.
The bibliography is included in the LaTeX source. The PDF is a review build,
not a bit-for-bit reproducible build promise. The checks use exact standard-library
fractions and independently verify selected examples; they are not a proof.

For repository-wide Python and Lean verification, from the pinned repository
root with the required toolchains installed, execute:

    ./verify.sh acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756

See also [historical CI](https://github.com/gianlucamazza/universe/actions/runs/52281961222).
No new Lean declarations are added here. The PDF prose and Python are not
verified by Lean. No release or certificate change is included.

## Review gates

- Independently review descent, norm criterion, rank and field extensions.
- Compare the exact attainment statement to established rational matrix and
  polar decomposition results; do not infer priority from a limited search.
- Confirm author attribution and AI disclosure before any external submission.
