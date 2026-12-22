from fractions import Fraction as F

import pytest

from universe import effects_dimension as ed
from universe.effects_dimension import (
    calibrate,
    density,
    identity,
    linear_response,
    trace,
)
from universe.ring import g


def test_normalization_recovers_missing_diagonal():
    # |0><0|: diagonal (1,0), both cross calibrations 1/2.
    values = [[None, F(1, 2)], [F(1, 2), 0]]
    grid = ed.complete_normalized_grid(values, 0)
    assert grid == ((F(1), F(1, 2)), (F(1, 2), F(0)))
    rho = density(grid)
    assert rho == ((g(1), g()), (g(), g()))
    assert trace(rho, identity(2)) == 1
    assert calibrate(linear_response(grid), 2) == grid


def test_normalization_does_not_imply_positivity():
    # Diagonals sum to one but the reconstructed offdiagonal is 1.
    grid = ed.complete_normalized_grid([[None, F(3, 2)], [F(1, 2), F(1, 2)]], 0)
    assert trace(density(grid), identity(2)) == 1
    assert not ed.is_state_grid(grid)


@pytest.mark.parametrize(
    "values, expected",
    [
        ([[F(1)]], True),
        ([[F(0)]], False),
        ([], False),
        ([[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]], True),
        ([[F(1, 2), 1], [F(1, 2), F(1, 2)]], True),
        ([[F(1, 2), F(3, 2)], [F(1, 2), F(1, 2)]], False),
    ],
)
def test_state_grid_checks_trace_and_psd(values, expected):
    assert ed.is_state_grid(values) is expected


def test_invalid_missing_calibration():
    with pytest.raises(ValueError):
        ed.complete_normalized_grid([[None, None], [0, 0]], 0)
    with pytest.raises(ValueError):
        ed.complete_normalized_grid([[0, None], [0, 0]], 0)
    with pytest.raises(TypeError):
        ed.complete_normalized_grid([[None]], True)


def test_one_missing_diagonal_in_larger_dimension():
    values = [[F(1, 3) for _ in range(3)] for _ in range(3)]
    for k in range(3):
        data = [row[:] for row in values]
        data[k][k] = None
        assert ed.complete_normalized_grid(data, k) == tuple(map(tuple, values))


def _principal_minor(a, indices):
    """Independent Leibniz determinant, no Schur complement or PSD checker."""
    from itertools import permutations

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


def test_state_criterion_against_independent_principal_minors():
    import random
    from itertools import combinations

    rng = random.Random(1903)
    for n in range(1, 5):
        cases = []
        # PSD and singular PSD, including zero pivots.
        for _ in range(12):
            v = tuple(g(rng.randint(-2, 2), rng.randint(-2, 2)) for _ in range(n))
            if ed.norm(v):
                cases.append(ed.scale(1 / ed.norm(v), ed.projector(v)))
        # Arbitrary Hermitian matrices of trace one, not necessarily PSD.
        for _ in range(25):
            d = [F(rng.randint(-2, 3), 5) for _ in range(n - 1)]
            d.append(1 - sum(d))
            a = [[g() for _ in range(n)] for _ in range(n)]
            for i in range(n):
                a[i][i] = g(d[i])
                for j in range(i + 1, n):
                    a[i][j] = g(F(rng.randint(-2, 2), 5), F(rng.randint(-2, 2), 5))
                    a[j][i] = a[i][j].conj()
            cases.append(ed.matrix(a))
        for rho in cases:
            grid = ed.calibrate(lambda e, rho=rho: ed.trace(rho, e), n)
            expected = all(
                _principal_minor(rho, indices) >= 0
                for size in range(1, n + 1)
                for indices in combinations(range(n), size)
            )
            assert ed.density(grid) == rho
            assert ed.is_state_grid(grid) == expected
            if expected:
                # The exact trace criterion provides probabilities for each
                # projector, its complement, and a non-projector effect.
                for i in range(n):
                    for j in range(n):
                        e = ed.calibration(n, i, j)
                        assert 0 <= ed.trace(rho, e) <= 1
                        assert ed.trace(rho, e) + ed.trace(rho, ed.complement(e)) == 1
                e = ed.ray_effect(tuple(g(i, 1) for i in range(n)))
                assert 0 <= ed.trace(rho, e) <= 1


@pytest.mark.parametrize("n", [2, 3, 4, 5])
def test_each_remaining_calibration_can_vary_for_normalized_states(n):
    from itertools import product

    # Uniform state, omit (0,0). Vary exactly one of the retained values,
    # use trace one to reconstruct the missing one, and retain positivity.
    base = [[F(1, n) for _ in range(n)] for _ in range(n)]
    pert = F(1, 8 * n)
    for i, j in product(range(n), repeat=2):
        if i == j == 0:
            continue
        changed = [row[:] for row in base]
        changed[0][0] = None
        changed[i][j] += pert
        grid = ed.complete_normalized_grid(changed, 0)
        assert ed.is_state_grid(grid)
        assert grid[i][j] != base[i][j]
        assert all(
            grid[k][ell] == base[k][ell]
            for k, ell in product(range(n), repeat=2)
            if (k, ell) not in ((0, 0), (i, j))
        )
