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

When several precisions contribute, the classifier keeps the lower matrix
with largest squared trace and the upper matrix with smallest squared
trace. Both inequalities concern the same Gram matrix. Combining the two
matrices therefore gives one pair satisfying the hypotheses of
`Descent.nonattainment_of_checked_enclosure`. The initial endpoints 0 and
`n tr(A)` are grid points because `N A` has Gaussian integer entries.
A nonempty interval excluding the grid must have improved both endpoints.
The checker still accepts older lists of enclosures.

For example, take `C = diag(1, 1+i)` and `N = 1`. Two valid intervals are
`[144/25, 9]` and `[4, 289/49]`. Each contains integers. Their intersection
lies strictly between 5 and 6. The [replay regression](../tests/test_irrationality_certificate.py)
checks both precision orders, the old representation and the single pair.

The Python witness checker independently replays the matrix inequalities
and the grid. The Lean contract proves soundness given its mathematical
hypotheses; this is not a proof of the Python interpreter, serialization,
PSD implementation, or convergence of the bounded search. An inconclusive
search must not be interpreted as a negative proof.

Lean module: `Descent.AttainmentContracts`; local elaboration and transitive
axiom checks passed on Lean 4.34.1 with the pinned Mathlib dependency.
`Audit.lean` includes these theorems in the descent audit gate.

## Internal audit of issues #90 and #93, 30 December 2026

Base [aa82936](https://github.com/gianlucamazza/universe/tree/aa82936e8164660984d9eeaee8a430a34292b0b6). The [release register](../plans/release-2.0-review.md) tracks independent evidence separately.

| Question                                      | Evidence                                                                                                                                                                                                                                                                                                                | Boundary                                                                                                                      |
| --------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------- |
| Can a rational law be realized?               | [FourSquares](../Universe/FourSquares.lean) supplies Lagrange and constructs a normalized state with one extra bit.                                                                                                                                                                                                     | This construction says nothing about a maximizing gate.                                                                       |
| Is the optimal gain attained?                 | [Criterion](../descent/Descent/Criterion.lean) covers Gaussian rational gates in any dimension. [Independent arithmetic tests](../tests/test_attainment_oracle.py) include zero, singular examples, odd invertible inputs and an even obstruction.                                                                      | Exact witnesses and inequalities carry the conclusions. Exhaustion of a finite gate family cannot prove nonattainment.        |
| Is the squared trace norm irrational?         | [AttainmentContracts](../descent/Descent/AttainmentContracts.lean) supplies the grid and enclosure implications.                                                                                                                                                                                                        | A precision budget can leave the question undecided. Rational nonattainment is a separate outcome with a verified polar root. |
| Can factors certify a strict upper threshold? | [CertificateCompleteness](../descent/Descent/CertificateCompleteness.lean) gives Gaussian rational factors of cost below any real threshold strictly above the optimum. [Tests](../tests/test_general_certificate.py) include a rank-one optimum of 3 with an exact factor certificate and no maximizing rational gate. | The theorem does not establish a size bound, an implementation of weighted term lists or termination of the Python search.    |

### Comparison with published results

- [Miatto et al., Eqs. (15)–(17)](https://arxiv.org/pdf/1410.2313#page=5) relate the erasure bound to sub-fidelity for two accessible dimensions. This supplies prior art for the trace-norm expression. The arithmetic question restricts the implementing gate to ℚ(i).
- [Sprehn and Wahl, Theorem B](https://arxiv.org/pdf/1811.12219#page=4) extend subspace isometries subject to compatibility with the kernel. For the standard positive definite Hermitian form the kernel is zero. This applies once equal Gram matrices give an isometry of column spans. The separate [root lemma](../descent/Descent/Root.lean) works over any complex subfield. Conjugation stability and a non-real field enter the manuscript's general unitary claim.
- [Recht and Ré, Eq. (2)](https://pages.cs.wisc.edu/~brecht/papers/11.Rec.Re.IPGM.pdf#page=3) give a nuclear-norm factorization minimizing half the sum of two squared Frobenius norms. Balancing the factors relates that objective to a product. The extra obligation here is exact reconstruction over Gaussian rationals with cost below a strict threshold.

These comparisons identify classical ingredients. Priority of the descent lemma and attainment equivalence remains unresolved. The [specialist packet](../papers/arithmetic-attainment/reviewer-packet.md) has not been sent; a preliminary inquiry with the manuscript went to one specialist on 30 December 2026.
