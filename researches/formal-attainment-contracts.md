# Soundness contracts for arithmetic attainment certificates

The classifier uses exact inequalities, not a floating-point equality test.
For `C = cross^T`, `A = C†C` and `t = (tr sqrt A)^2`:

1. If Hermitian PSD `Y,X` satisfy `Y² ≼ A ≼ X²`, the operator monotonicity
   of the positive square root bounds `t` by the squares of their traces.
2. If a positive integer `N` clears the real and imaginary denominators
   of `A`, and `t` is rational, then `Nt` is an integer. In fact,
   `B = sqrt(N) sqrt(A)` has algebraic-integer entries in `B²`; the
   characteristic polynomial of `B²` implies that every eigenvalue of
   `B` is algebraic integral. Its trace and squared trace are algebraic
   integral; `Nt` is rational, hence integral over the integers only if
   it is an integer.
3. An interval containing `t` and no point of `(1/N) Z` certifies that
   `t` is irrational. A rational-unitary maximum would have a rational
   squared modulus, so it cannot attain this optimum.

When multiple enclosures are checked, their intersection is also a valid
interval, and the grid-exclusion implication applies to its endpoints.
The Python witness checker independently replays the matrix inequalities
and the grid. The Lean contract proves soundness given its mathematical
hypotheses; this is not a proof of the Python interpreter, serialization,
PSD implementation, or convergence of the bounded search. An inconclusive
search must not be interpreted as a negative proof.

Lean module: `Descent.AttainmentContracts`; local elaboration and transitive
axiom checks passed on Lean 4.34.1 with the pinned Mathlib dependency.
`Audit.lean` includes these theorems in the descent audit gate.
