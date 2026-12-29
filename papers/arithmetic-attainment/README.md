# When Does a Quantum Optimum Exist?

Arithmetic attainment of the trace-norm bound over Gaussian rational unitaries

Reading edition, 29 December 2026. The current PDF uses pdfLaTeX with the shared style in the parent directory and a local vector figure. Retain the directory structure for local builds. The notes below record the earlier evidence review.

Working manuscript for review, 28 December 2026. Revised after the independent AI audit; the formalization tables retain the historical evidence snapshot. The [human review packet](reviewer-packet.md) is not yet a completed review.

- [LaTeX source](main.tex); [compiled PDF](main.pdf).
- [Existing literature review](prior-art.md). The additional Miatto citation
  concerns the complex erasure problem, not the exact rational attainment claim.
- Evidence snapshot: [acc7d5b5a6d7](https://github.com/gianlucamazza/universe/tree/acc7d5b5a6d7116a116f0a5eb10b04c4e5e29756).
- Formalization: the descent package and, in the core, Universe/RationalRecovery.lean,
  Universe/VisibilityMaximum.lean, Universe/VisibilityOptimum.lean,
  Universe/DiagonalWords.lean, Universe/RankOne.lean, Universe/CertificateCut.lean
  and Universe/WitnessBound.lean. Tables 1 and 2 of the manuscript give the
  correspondence with the scope of each Lean statement, and Section 9 lists what
  is proved only in prose.
- The snapshot is a commit of the development branch made after the prerelease
  v2.0.0-rc.4. It is not a tagged release.

## Reproduce

From this directory, execute:

    python3 check_examples.py
    tectonic --keep-logs main.tex

Alternatively use a complete TeX Live installation and latexmk -pdf main.tex.
The bibliography is included in the LaTeX source. The PDF is a review build,
not a bit-for-bit reproducible build promise.

`check_examples.py` uses only the standard library. It builds each matrix and
computes every tested number from it, with exact Gaussian-rational arithmetic
on `fractions.Fraction`. It is not a proof. It checks:

- Example 4.2: for both matrices, that the Gram matrix `C†C` is the stated
  multiple of the identity, the value of `t` computed from it, and whether `t`
  is a sum of two rational squares (`3/4` is not; `1/2 = (1/2)² + (1/2)²`).
  For the second matrix, that `U = 4c·C'†` with `c = (1+i)/2` has the stated
  entries, is unitary, and satisfies `tr(UC') = c` and `|tr(UC')|² = t`.
- Proof of Theorem 1.3: for `k = 1, …, 8`, that the direct sum of `k` copies of
  the first matrix has Gram matrix `(3/16)·I`, hence is invertible, and that
  `t = 3k²/4` is not a sum of two rational squares.
- Example 6.3: that the matrix equals `x·y†`, that its Gram matrix has rank at
  most one, that `t = ‖x‖²‖y‖² = 3/4` is not a sum of two rational squares, and
  the two Gram determinants `1` and `3/4` with their classes.
- Corollary 8.1: that `diag(1, 1+i)` fails because the ratio `2` is not a
  rational square; that `diag(1+i, 2+2i)` passes with `k = (1, 2)`, and that
  the diagonal unitary of the proof is unitary and attains `t = 18`. A further
  instance that is not in the paper, `diag(3+4i, 5i)`, exercises the same
  construction with a unitary that is not the identity.

The two-square condition is tested with the prime criterion of Proposition
7.1(i), not by a search for the two squares. The script does not check the
example over `Q(i, √2)` in Section 7, the cost bound or the cuts of Section 8,
or any statement for general `n`.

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
  The PDF states the disclosure without this reminder.
- The density claim attributed to Schmutz is confirmed in the published
  abstract only. A full-text comparison is pending.
- The references to Kliuchnikov, Maslov and Mosca (arXiv:1206.5236), Amy,
  Glaudell and Ross (arXiv:1908.06076), Ross and Selinger (arXiv:1403.2975)
  and Miatto, Piché, Brougham and Boyd (arXiv:1410.2313) were checked against
  the arXiv metadata and abstracts, not against the full texts.
