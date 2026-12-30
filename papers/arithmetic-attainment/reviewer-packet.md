# External mathematical review request

**First in the [dispatch order](../../plans/release-2.0-review.md). Status:** a preliminary inquiry went to one specialist on 30 December 2026, with the candidate manuscript only. This packet has not been sent. No specialist has accepted or completed a review. All
prior-art and adversarial reviews so far were AI-assisted. The repository and
manuscript are working research, not a claim of discovery or priority.

Candidate commit [`aa271e7cb2db`](https://github.com/gianlucamazza/universe/tree/aa271e7cb2dbeef5bbba3749be70fab65a4b4ae5). Tree, toolchain and file hashes are on the [review cover sheet](../../plans/release-2.0-review.md#candidate-for-review). Use that sheet for the report. Check the [manuscript](main.pdf), [formalization boundaries](README.md) and [strict-threshold proof](../../descent/Descent/CertificateCompleteness.lean). Run `python3 check_examples.py` from this directory. Return conflicts, verdicts per claim, references, counterexamples, required changes and any unexamined items.

## Invitation (template)

The inquiry of 30 December 2026 used a shorter version of this text. The correspondence stays out of the repository.

> Dear Professor,
>
> I am Gianluca Mazza, an independent software engineer. I have a short working manuscript on when the trace-norm bound max |tr(UC)| is attained by a unitary with entries in ℚ(i), for C with entries in ℚ(i). The proposed answer is that the squared trace norm must be a sum of two rational squares. The proof rests on a descent lemma for positive square roots, and both are formalized in Lean with Mathlib.
>
> Could you tell me whether the lemma or the criterion is already known, and whether the argument has a gap? The two-page statement below is enough to start. The work was prepared with AI assistance and no specialist has reviewed it yet.
>
> Best regards,
> Gianluca Mazza

## Two-page review target

Let `F` be a subfield of the complex numbers, and let `B` be a positive
semidefinite complex matrix. If `B²` and `tr B` have entries/value in `F`,
then `B` has entries in `F`.

Proof sketch. The eigenvalues of `B` are the nonnegative square roots of
those of `B²`. They are algebraic over `F`. Each automorphism of a splitting
field fixing `F` permutes the squared roots and hence permutes their absolute
values. It preserves their sum `tr B`, so equality in the triangle inequality
forces each conjugate eigenvalue to be nonnegative. Interpolate the positive
root on the distinct eigenvalues of `B²`. The unique polynomial of degree less
than their number is fixed by the automorphisms, and hence lies in `F`.
Evaluating it at `B²` yields `B`. Check repeated and zero eigenvalues and the
algebraic closure/fixed-field step. See `Descent.root_mem`.

For `C` square over Gaussian rationals, define `H = sqrt(C† C)` and
`t = (tr H)²`. The complex trace-norm bound is also the rational-unitary
supremum (Cayley density up to phase). Necessity of exact attainment follows
from `tr(UC)` being Gaussian rational. For sufficiency, if `t = |c|² > 0`,
apply descent to `B = sqrt(t) H` to obtain `R = B/t` over Gaussian rationals.
Then `C` and `cR` have the same Gram matrix; the Hermitian Witt extension (or
explicit reflections) gives a rational unitary with `UC = cR`. Its trace is
`c`. The zero case is immediate. See `Descent.criterion`.

For odd dimension and invertible `C`, rational `t` implies the two-square
condition by determinants: if `n=2k+1`,
`|det B / (t^k det C)|² = t`. This uses classical norm/similitude facts.

## Questions for a specialist

1. Is the descent lemma known, folklore, or a special case of a standard
   theorem? Please provide exact theorem/page/edition if possible.
2. Is the attainment equivalence substantially different from a published
   Hermitian congruence, polar-factor or exact synthesis criterion?
3. Are the hypothesis and fixed-field argument correct for an arbitrary
   subfield of the complex numbers (not necessarily conjugation-stable)?
4. Check the general rational certificate argument separately from attainment.
   Is the weighted rational refinement useful in any established literature?
5. Which coefficient fields and exact gate-set rings constitute a meaningful
   testbed? Distinguish field obstructions from ring membership.

## Material and provenance

- Historical independently audited main: `9d8bcf9593a248c914f42c91003f5f8acb358911`.
- Claude report: [d2d83a0](https://github.com/gianlucamazza/universe/tree/d2d83a01ff4e611739eac8502993a4c102f3b175/audits/2026-12-28-independent).
- Reconciliation base: `1b7233f2ec622412a96ba68ef26babf49db91df1`.
- Prior art: [prior-art.md](prior-art.md); in particular consult Scharlau,
  _Quadratic and Hermitian Forms_, and Knus–Merkurjev–Rost–Tignol,
  _The Book of Involutions_, relevant hermitian/similitude sections directly.
- Nuclear-norm factorization is standard; Recht and Ré, _Parallel Stochastic
  Gradient Algorithms for Large-Scale Matrix Completion_, eq. (2), is a
  directly locatable reference. It does not establish priority for rational
  descent or the arithmetic attainment criterion.

The review request should be sent only to a selected human specialist with
appropriate expertise and permission to receive the material. The scientific
release gate remains open until the review and a genuinely independent
reproduction are documented. Do not equate an AI report, Lean CI or passing
samples with human peer review.
