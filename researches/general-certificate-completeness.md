# General exact upper certificates

For a nonempty square cross matrix over `Q(i)`, let `C = cross^T`,
`H = sqrt(C† C)` and `t = (tr H)^2`. A factorization
`C = sum d_j y_j x_j†` with positive rational weights has a checked upper
bound `(sum d_j ||x_j||²)(sum d_j ||y_j||²)` for the squared visibility.
This certificate and a maximizing rational unitary are different objects.

## Rational certificates below a strict upper threshold

Over the complex numbers, choose balanced factors `X0 Y0† = C` with both
squared Frobenius norms equal to `tr H` by splitting the singular values
into their nonnegative square roots (zero singular values cause no issue).
Fix a sufficiently small positive rational `e`. Approximate `X0,Y0` with
Gaussian-rational `X,Y`, and set `R=(C-XY†)/e`, `S=e I`. Then
`XY†+RS†=C` exactly. For fixed `e`, the squared Frobenius norm cost is a
continuous function of `X,Y`. At `X0,Y0`, it equals
`tr H * (tr H + n e²)`. For any strict threshold `q>t`, choose `e`
first and then sufficiently close rational factors so the cost is `<q`.
Taking the columns of the two products gives at most `2n` unit-weight terms.
The reverse bound is Cauchy–Schwarz (see the existing certificate kernel).
Thus there is no gap between the infimum of upper costs and the complex
optimum, including singular matrices, whether or not a rational unitary
actually attains that optimum. This is an existence proof, not a resource
bound for a finite numerical search.

## Practical construction

`universe.general_certificate` uses a different, rational weighted LDL
construction. If a checked positive rational matrix `B` has support
containing the support of `C†C`, then `K=C(B+P_ker B)^(-1)` satisfies
`KB=C`. Factor `B=sum d_j v_j v_j†` by exact positive pivots and emit
terms `(v_j, K v_j, d_j)`. `Certificate.verify_matrix` checks equality,
weights and cost with exact arithmetic. For a trace-normalized positive
rational polar witness `B`, `C†C=t B²`; the resulting exact upper cost
is `t`, even in the rational but nonattained case.

Example (generic cross matrices without the physical cap):

```python
from fractions import Fraction
from universe.ring import g
from universe.general_certificate import threshold_certificate
from universe.visibility_bounds import Certificate, identity

cross = ((g(1), g()), (g(), g(1, 1)))
terms = threshold_certificate(cross, Fraction(6))
if terms is not None:
    bounds = Certificate(identity(2), terms).verify_matrix(cross)
    assert bounds.upper < 6
```

`None` means the finite precision search did not return a valid strict
certificate. It does not prove that the threshold is impossible. The
verifier is the trust boundary; do not consume unverified approximations.

The Lean module `Descent.CertificateCompleteness` proves complex balanced
factors and the rational strict-threshold existence statement in terms of
Gaussian-field membership, matrix multiplication and Frobenius costs. Both
statements passed local elaboration and the transitive axiom audit on pinned
Lean/Mathlib. The columns yield the unit-weight representation described above;
the theorem does not extract a Python term list or certify termination of the
weighted LDL search.
