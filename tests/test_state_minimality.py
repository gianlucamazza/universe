"""Minimal calibration of normalized states and the PSD decision.

The theorems are `Universe.StateMinimality.grid_lower_bound`,
`Universe.StateMinimality.family_lower_bound` and
`Universe.PsdDecision.psd_iff`. These are finite exact checks.
"""

import random
from fractions import Fraction as F
from itertools import combinations, permutations, product

import pytest

from universe import effects_dimension as ed
from universe.ring import g, norm_sq


def _minor(a, indices):
    """Leibniz determinant of a principal submatrix: no elimination."""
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
    assert total.im == 0
    return total.re


def _oracle(a):
    """Hermitian with all principal minors nonnegative."""
    n = len(a)
    return ed.is_hermitian(a) and all(
        _minor(a, indices) >= 0
        for size in range(1, n + 1)
        for indices in combinations(range(n), size)
    )


def _lean_psd(a):
    """Transliteration of Universe.PsdDecision.psd: fixed dimension, a list
    of active indices, the Schur residual on the whole matrix."""
    n = len(a)
    if any(a[j][i] != a[i][j].conj() for i in range(n) for j in range(n)):
        return False
    a = [list(row) for row in a]
    for k in range(n):
        pivot = a[k][k].re
        if pivot < 0:
            return False
        if pivot == 0:
            if any(not a[i][k].is_zero() for i in range(n)):
                return False
            continue
        inverse = g(-1 / pivot)
        column = [a[i][k] for i in range(n)]
        a = [
            [a[i][j] + inverse * (column[i] * column[j].conj()) for j in range(n)]
            for i in range(n)
        ]
    return True


def _hermitian(rng, n, denominator=3):
    a = [[g() for _ in range(n)] for _ in range(n)]
    for i in range(n):
        a[i][i] = g(F(rng.randint(-1, 4), denominator))
        for j in range(i + 1, n):
            a[i][j] = g(
                F(rng.randint(-2, 2), denominator), F(rng.randint(-2, 2), denominator)
            )
            a[j][i] = a[i][j].conj()
    return ed.matrix(a)


def _gram(rng, n, rank):
    """A PSD matrix of rank at most `rank`: singular when rank < n."""
    total = ed.zero(n)
    for _ in range(rank):
        v = tuple(g(rng.randint(-2, 2), rng.randint(-2, 2)) for _ in range(n))
        total = ed.add(total, ed.projector(v))
    return total


def _calibrations(rho):
    n = len(rho)
    return ed.calibrate(lambda e: ed.trace(rho, e), n)


def _is_state(rho):
    return _oracle(rho) and ed.trace(rho, ed.identity(len(rho))) == 1


@pytest.mark.parametrize("n", [1, 2, 3, 4])
def test_each_retained_position_separates_two_states(n):
    for missing in range(n):
        for k, j in product(range(n), repeat=2):
            if k == j == missing:
                continue
            rho, sigma = ed.perturbation_pair(n, missing, k, j)
            assert rho == ed.scale(F(1, n), ed.identity(n))
            assert _is_state(rho) and _is_state(sigma)
            assert ed.is_psd(rho) and ed.is_psd(sigma)
            base, moved = _calibrations(rho), _calibrations(sigma)
            assert moved[k][j] - base[k][j] == F(1, 5 * n * n)
            assert all(
                moved[a][b] == base[a][b]
                for a, b in product(range(n), repeat=2)
                if (a, b) not in ((k, j), (missing, missing))
            )
            # Strict slack: the bound of the proof leaves 1/(10 n) of identity.
            slack = ed.add(sigma, ed.scale(F(-1, 10 * n), ed.identity(n)))
            assert _oracle(slack)
            # The omitted diagonal is still recovered from the trace.
            holed = [list(row) for row in moved]
            holed[missing][missing] = None
            assert ed.complete_normalized_grid(holed, missing) == moved


def test_dimension_one_has_no_free_position():
    # The only grid entry is the one fixed by normalization.
    with pytest.raises(ValueError):
        ed.perturbation_pair(1, 0, 0, 0)
    assert ed.complete_normalized_grid([[None]], 0) == ((F(1),),)
    assert ed.box_state([[0]]) == ((g(1),),)
    with pytest.raises(ValueError):
        ed.box_state([[F(1, 2)]])


@pytest.mark.parametrize("n", [2, 3, 4])
def test_diagonal_displacement_moves_only_two_diagonal_calibrations(n):
    # Raising P_k alone would change X and Y on every pair through k: the
    # displacement lives on the grid, not on the matrix entries.
    for missing in range(n):
        for k in range(n):
            if k == missing:
                continue
            _, sigma = ed.perturbation_pair(n, missing, k, k)
            moved = _calibrations(sigma)
            eps = F(1, 5 * n * n)
            for a, b in product(range(n), repeat=2):
                shift = eps * ((a, b) == (k, k)) - eps * ((a, b) == (missing, missing))
                assert moved[a][b] == F(1, n) + shift
            # With a third level the matrix needs off-diagonal entries. For
            # n = 2 the mean of the only pair is unchanged and it does not.
            assert (n >= 3) is any(
                not sigma[a][b].is_zero()
                for a, b in product(range(n), repeat=2)
                if a != b
            )


@pytest.mark.parametrize("n", [1, 2, 3, 4])
def test_box_of_states(n):
    rng = random.Random(8800 + n)
    corners = [
        [[F(1) if a != b else F(0) for b in range(n)] for a in range(n)],
        [[F(-1) if a != b else F(0) for b in range(n)] for a in range(n)],
    ]
    samples = []
    for _ in range(20):
        d = [[F(rng.randint(-4, 4), 4) for _ in range(n)] for _ in range(n)]
        diagonal = [F(rng.randint(-2, 2), 2 * n) for _ in range(n - 1)]
        diagonal.append(-sum(diagonal, F(0)))
        for k in range(n):
            d[k][k] = diagonal[k]
        samples.append(d)
    for d in corners + samples:
        rho = ed.box_state(d)
        assert _is_state(rho) and ed.is_state_grid(_calibrations(rho))
        assert _calibrations(rho) == tuple(
            tuple(F(1, n) + d[a][b] / (5 * n * n) for b in range(n)) for a in range(n)
        )
        assert all(norm_sq(z) <= 8 for row in ed.density(d) for z in row)


def test_malformed_inputs():
    with pytest.raises(TypeError):
        ed.perturbation_pair(True, 0, 0, 1)
    with pytest.raises(TypeError):
        ed.perturbation_pair(2, False, 0, 1)
    with pytest.raises(TypeError):
        ed.perturbation_pair(2, 0, 1.0, 1)
    with pytest.raises(TypeError):
        ed.bump(2, 0, 0, F(1))
    with pytest.raises(ValueError):
        ed.perturbation_pair(0, 0, 0, 0)
    with pytest.raises(ValueError):
        ed.perturbation_pair(2, 2, 0, 1)
    with pytest.raises(ValueError):
        ed.perturbation_pair(2, 0, 0, 2)
    with pytest.raises(ValueError):
        ed.perturbation_pair(2, 0, -1, 1)
    with pytest.raises(ValueError):
        ed.perturbation_pair(3, 1, 1, 1)
    with pytest.raises(ValueError):
        ed.box_state([])
    with pytest.raises(ValueError):
        ed.box_state([[0, 0]])
    with pytest.raises(ValueError):
        ed.box_state([[0, 2], [0, 0]])
    with pytest.raises(ValueError):
        ed.box_state([[1, 0], [0, 0]])
    with pytest.raises(TypeError):
        ed.box_state([[0.0, 0], [0, 0]])
    with pytest.raises(TypeError):
        ed.box_state([[True, 0], [0, 0]])
    with pytest.raises(TypeError):
        ed.zero_grid(1.0)
    with pytest.raises(ValueError):
        ed.zero_grid(-1)


def test_boundary_of_positivity_is_exact():
    # On the segment through I/2 in the X direction the state condition
    # fails exactly beyond |t| = 1/2: the pure state is on the boundary.
    for t, expected in [
        (F(1, 2), True),
        (F(-1, 2), True),
        (F(1, 2) + F(1, 10**9), False),
        (F(-1, 2) - F(1, 10**9), False),
    ]:
        rho = ed.matrix([[g(F(1, 2)), g(t)], [g(t), g(F(1, 2))]])
        assert _oracle(rho) is expected
        assert ed.is_psd(rho) is expected
        assert _lean_psd(rho) is expected


@pytest.mark.parametrize("n", [0, 1, 2, 3, 4])
def test_elimination_against_principal_minors(n):
    rng = random.Random(4100 + n)
    cases = [ed.zero(n), ed.identity(n)]
    cases += [_hermitian(rng, n) for _ in range(120)]
    # Singular and zero-pivot matrices, positive and not.
    for rank in range(n):
        for _ in range(8):
            low = _gram(rng, n, rank)
            cases.append(low)
            cases.append(ed.add(low, ed.scale(F(-1, 7), ed.projector(ed.basis(n, 0)))))
    for k in range(n):
        # A zero pivot with a nonzero column: never positive.
        for j in range(n):
            if j != k:
                a = [[g() for _ in range(n)] for _ in range(n)]
                a[k][j], a[j][k] = g(0, 1), g(0, -1)
                a[j][j] = g(5)
                cases.append(ed.matrix(a))
    accepted = 0
    for a in cases:
        expected = _oracle(a)
        accepted += expected
        assert ed.is_psd(a) is expected
        assert _lean_psd(a) is expected
        if expected:
            v = tuple(g(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(n))
            assert ed.quad(a, v) >= 0
    assert accepted >= 2 and accepted < len(cases) or n == 0


def test_elimination_rejects_non_hermitian():
    a = ed.matrix([[g(1), g(0, 1)], [g(0, 1), g(1)]])
    assert not ed.is_psd(a) and not _lean_psd(a) and not _oracle(a)


def test_three_minors_in_dimension_two():
    # Universe.PsdDecision.minors_two.
    rng = random.Random(22)
    for _ in range(400):
        a = _hermitian(rng, 2)
        three = (
            a[0][0].re >= 0
            and a[1][1].re >= 0
            and norm_sq(a[0][1]) <= a[0][0].re * a[1][1].re
        )
        assert ed.is_psd(a) is three


def test_seven_minors_in_dimension_three():
    # Universe.PsdDecision.minors_three: diagonal, 2x2 minors, determinant,
    # written out as in Universe.EffectsQutrit.Pos.
    rng = random.Random(33)
    seen = set()
    for _ in range(600):
        a = _hermitian(rng, 3) if rng.random() < 0.7 else _gram(rng, 3, 2)
        d = [a[i][i].re for i in range(3)]
        r01, r02, r12 = a[0][1], a[0][2], a[1][2]
        det = (
            d[0] * d[1] * d[2]
            + 2 * (r01 * r12 * r02.conj()).re
            - d[0] * norm_sq(r12)
            - d[1] * norm_sq(r02)
            - d[2] * norm_sq(r01)
        )
        seven = (
            min(d) >= 0
            and norm_sq(r01) <= d[0] * d[1]
            and norm_sq(r02) <= d[0] * d[2]
            and norm_sq(r12) <= d[1] * d[2]
            and det >= 0
        )
        assert det == _minor(a, (0, 1, 2))
        assert ed.is_psd(a) is seven
        seen.add(seven)
    assert seen == {True, False}


def _kernel(rows, width):
    """A nonzero rational solution of a homogeneous system, by elimination."""
    rows = [list(row) for row in rows]
    pivots = []
    rank = 0
    for column in range(width):
        pivot = next((r for r in range(rank, len(rows)) if rows[r][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        rows[rank] = [v / rows[rank][column] for v in rows[rank]]
        for r in range(len(rows)):
            if r != rank and rows[r][column]:
                factor = rows[r][column]
                rows[r] = [
                    v - factor * w for v, w in zip(rows[r], rows[rank], strict=True)
                ]
        pivots.append(column)
        rank += 1
    free = next(c for c in range(width) if c not in pivots)
    solution = [F(0)] * width
    solution[free] = F(1)
    for r, column in enumerate(pivots):
        solution[column] = -rows[r][free]
    return solution


@pytest.mark.parametrize("n", [2, 3])
def test_fewer_than_n_squared_minus_one_effects_do_not_separate(n):
    # Universe.StateMinimality.family_lower_bound, on random families.
    rng = random.Random(5500 + n)
    cells = list(product(range(n), repeat=2))
    for size in (0, 1, n * n - 2):
        family = [
            ed.ray_effect(
                tuple(g(rng.randint(-2, 2), rng.randint(-2, 2)) for _ in range(n))
            )
            for _ in range(size)
        ]
        rows = [
            [ed.trace(e, ed.calibration(n, k, j)) for k, j in cells]
            for e in [ed.identity(n), *family]
        ]
        x = _kernel(rows, n * n)
        direction = ed.combine(
            [(x[i], ed.calibration(n, k, j)) for i, (k, j) in enumerate(cells)], n
        )
        assert ed.is_hermitian(direction)
        assert ed.trace(direction, ed.identity(n)) == 0
        assert any(not z.is_zero() for row in direction for z in row)
        bound = 1 + sum((abs(v) for v in x), F(0))
        rho = ed.scale(F(1, n), ed.identity(n))
        sigma = ed.add(rho, ed.scale(1 / (n * bound), direction))
        assert _is_state(rho) and _is_state(sigma)
        assert all(ed.trace(rho, e) == ed.trace(sigma, e) for e in family)
        assert any(
            ed.trace(rho, ed.calibration(n, k, j))
            != ed.trace(sigma, ed.calibration(n, k, j))
            for k, j in cells
        )


@pytest.mark.parametrize("n", [1, 2, 3])
def test_grid_without_one_diagonal_has_n_squared_minus_one_entries(n):
    for missing in range(n):
        kept = [c for c in product(range(n), repeat=2) if c != (missing, missing)]
        assert len(kept) == n * n - 1
        assert len({ed.calibration(n, k, j) for k, j in kept}) == n * n - 1
