"""Python and Lean decide positivity on the same exact cases.

`lake exe psdcases` prints `psd-cases.txt` from Lean: each matrix with the
verdicts of `Universe.PsdDecision.psd`, `Universe.PsdShrink.shrink` and
`Universe.PrincipalMinors.minorsB`, and its determinant
`Universe.PrincipalMinors.minor`. `./check.sh` diffs the file against a
fresh run. Here the Python `is_psd` and an oracle that uses no elimination
are run on the same matrices. `Universe.PsdShrink.shrink_eq_psd` and
`Universe.PrincipalMinors.psd_eq_minorsB` prove that the three Lean
verdicts agree on every matrix; that Python agrees is a finite check.
"""

from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

from universe import effects_dimension as ed
from universe.ring import Gauss, g

ROOT = Path(__file__).resolve().parent.parent


def _fraction(token: str) -> Fraction:
    value = Fraction(token)
    text = (
        str(value.numerator)
        if value.denominator == 1
        else f"{value.numerator}/{value.denominator}"
    )
    assert token == text
    return value


def _cases() -> list[tuple[ed.Matrix, tuple[bool, bool, bool], Gauss]]:
    cases = []
    for line in (ROOT / "psd-cases.txt").read_text().splitlines():
        size, entries, verdicts, determinant = line.split("|")
        n = int(size)
        numbers = [_fraction(token) for token in entries.split()]
        assert len(numbers) == 2 * n * n
        pairs = list(zip(numbers[0::2], numbers[1::2], strict=True))
        rows = [[g(*pairs[n * i + j]) for j in range(n)] for i in range(n)]
        bits = verdicts.split()
        assert len(bits) == 3 and set(bits) <= {"0", "1"}
        real, imag = (_fraction(token) for token in determinant.split())
        psd, shrink, minors = (bit == "1" for bit in bits)
        cases.append((ed.matrix(rows), (psd, shrink, minors), g(real, imag)))
    return cases


def _leibniz(a, indices) -> Gauss:
    """Determinant of a principal submatrix as a sum over permutations."""
    total = g()
    for order in permutations(indices):
        inversions = sum(
            order[i] > order[j]
            for i in range(len(order))
            for j in range(i + 1, len(order))
        )
        term = g((-1) ** inversions)
        for i, j in zip(indices, order, strict=True):
            term *= a[i][j]
        total += term
    return total


def _oracle(a) -> bool:
    """Hermitian with every principal minor nonnegative: no elimination."""
    n = len(a)
    return ed.is_hermitian(a) and all(
        _leibniz(a, indices).re >= 0
        for size in range(1, n + 1)
        for indices in combinations(range(n), size)
    )


def test_python_agrees_with_lean_on_the_shared_cases():
    cases = _cases()
    assert len(cases) == 301
    for a, (psd, shrink, minors), _ in cases:
        # The three Lean verdicts; their equality is also a theorem.
        assert psd is shrink is minors
        assert ed.is_psd(a) is psd
        assert _oracle(a) is psd


def test_lean_determinant_is_the_permutation_sum():
    # Universe.PrincipalMinors.det is a Laplace expansion; Lean evaluated
    # it, and here it is compared with the sum over permutations.
    for a, _, determinant in _cases():
        assert _leibniz(a, tuple(range(len(a)))) == determinant
        if ed.is_hermitian(a):
            assert determinant.im == 0


def test_shared_cases_cover_the_branches():
    cases = _cases()
    assert {len(a) for a, _, _ in cases} == set(range(6))
    for n in range(1, 6):
        verdicts = {bits[0] for a, bits, _ in cases if len(a) == n}
        assert verdicts == {True, False}
    hermitian = [(a, bits[0], d) for a, bits, d in cases if ed.is_hermitian(a)]
    assert len(hermitian) < len(cases)
    # Accepted and singular; accepted through a zero pivot in the corner.
    assert sum(ok and d.re == 0 for _, ok, d in hermitian) >= 40
    assert sum(ok and a[0][0].is_zero() for a, ok, _ in hermitian if a) >= 10
    # Rejected at a zero pivot whose row is not zero.
    assert any(
        not ok and a[k][k].is_zero() and any(not z.is_zero() for z in a[k])
        for a, ok, _ in hermitian
        for k in range(len(a))
    )
    # Rejected although the determinant is nonnegative, and rejected
    # although every leading minor is: neither test suffices.
    assert any(not ok and d.re >= 0 for a, ok, d in hermitian if a)
    assert any(
        not ok and all(_leibniz(a, tuple(range(k))).re >= 0 for k in range(len(a) + 1))
        for a, ok, _ in hermitian
    )
    # Entries are not all integers.
    assert any(z.re.denominator > 1 for a, _, _ in cases for row in a for z in row)


def test_leading_minors_are_not_enough():
    # Universe.PrincipalMinors.leading_not_enough: diag(0, -1).
    a = ed.matrix([[g(0), g(0)], [g(0), g(-1)]])
    assert [_leibniz(a, tuple(range(k))) for k in range(3)] == [g(1), g(0), g(0)]
    assert _leibniz(a, (1,)) == g(-1)
    assert not ed.is_psd(a) and not _oracle(a)
