# Review of the independent audit

The original report and `oracle/run.log` are historical evidence from Claude at
`d2d83a01ff4e611739eac8502993a4c102f3b175`. They are preserved, including the
exception at section 9. This addendum supersedes the oracle's former assertion
that a failed rational reconstruction means irrationality. It is not a second
human peer review.

## Findings and correction

- `diag(1/10000, 0, 0)` has optimum `1/100000000`, reached by the identity. The
  original oracle incorrectly returned `IRRATIONAL`.
- `diag(1/10^21, 0, 0)` has optimum `1/10^42`, reached by the identity; the
  original oracle divided by zero after accepting an approximate zero.
- The revised oracle proposes a value on the rational grid `1/N`, where `N`
  clears the real and imaginary denominators of the Gram matrix. If the
  optimum is rational then `N*t` is an integer: eigenvalues of `N*A` are
  algebraic integers, as are their square roots, their sum and its square.
- For an irrational verdict, a checked positive rational approximation `P`
  yields an exact bound on the spectral norm of `A-P²` by its maximal absolute
  row sum (the real plus imaginary absolute values suffice). Weyl's inequality
  and the scalar square-root inequality give an enclosing interval for the
  trace of the positive root. The squared interval excludes every `k/N`.
  This argument uses classical mathematical facts; it is not itself a Lean
  formalization. Otherwise the oracle returns `UNDETERMINED` rather than
  conflating failure to reconstruct with irrationality.
- Section 9 uses exact basis selection and the same corrected implementation
  in the standalone script and in the full runner.

## Reproduction

Run in `oracle/` using Python with `mpmath` and `pytest` installed:

```sh
python -m pytest -q test_oracle.py
python sec9.py
python run_tests.py
```

The first command targets the reproduced failures; the last is a much larger
experiment and does not prove the theorem. The `ANOMALIES` column must not be
confused with `UNDETERMINED`.

The audit's assertion that there was no general classifier was true at its
base snapshot `9d8bcf9`, not at current main `1b7233f2`: the latter includes
`universe/attainment.py` (a conservative, bounded three-way classifier).
