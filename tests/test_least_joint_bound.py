"""Il minimo del limite congiunto di due lettori a errori individuali fissati."""

from fractions import Fraction as F
from itertools import product

from universe.interference import error, overlap, weight
from universe.readers import affinity, joint_table
from universe.ring import g

ERRORS = (F(9, 25), F(1, 10), F(1, 6), F(1, 4), F(1, 2))
OUTCOMES = tuple(product((0, 1), repeat=2))
STEPS = 6


def law(e: F, c: F, branch: int) -> dict[tuple[int, int], F]:
    """Ogni lettore sbaglia con probabilità e, entrambi insieme con probabilità c."""
    return {
        (x, y): (
            (1 - 2 * e + c if y == branch else e - c)
            if x == branch
            else (e - c if y == branch else c)
        )
        for x, y in OUTCOMES
    }


def table(e: F, a: F, b: F) -> dict[tuple[int, int], tuple[F, F]]:
    p, q = law(e, a, 0), law(e, b, 1)
    return {z: (p[z], q[z]) for z in OUTCOMES}


def grid(e: F) -> list[F]:
    return [e * F(k, STEPS) for k in range(STEPS + 1)]


def least(e: F) -> F:
    return min(4 * e * e, e * (1 - 2 * e))


def near(x: F, z: F):
    """Stato con la tabella asimmetrica per e = 9/25, se x² + 3z² = 7.

    Bit 0 e 1 sono i due lettori, il bit 2 è un registro che nessuno legge.
    """
    zero, c = g(), g(F(3, 5))
    u = (g(x / 5, z / 5), c, c, zero, g(z / 5, z / 5), zero, zero, zero)
    v = (c, zero, zero, g(F(4, 5)), zero, zero, zero, zero)
    return u, v


def pell(n: int) -> tuple[int, int]:
    p, q = 8, 3
    for _ in range(n):
        p, q = 8 * p + 21 * q, 3 * p + 8 * q
    return p, q


def point(n: int) -> tuple[F, F]:
    p, q = pell(n)
    assert p * p - 7 * q * q == 1
    scale = p * p - 4 * p * q + 7 * q * q
    return F(-2 * p * p + 14 * p * q - 14 * q * q, scale), F(1, scale)


def test_single_readings_do_not_depend_on_the_correlations():
    for e in ERRORS:
        for c, branch, bit in product(grid(e), (0, 1), (0, 1)):
            p = law(e, c, branch)
            assert all(mass >= 0 for mass in p.values())
            one = 1 - e if bit == branch else e
            assert p[bit, 0] + p[bit, 1] == one
            assert p[0, bit] + p[1, bit] == one


def test_the_least_bound_is_at_a_vertex():
    for e in ERRORS:
        bounds = {
            (a, b): affinity(table(e, a, b)) for a, b in product(grid(e), repeat=2)
        }
        for (a, b), (_, high) in bounds.items():
            assert high**2 >= 4 * e * e + (1 - 6 * e) * (a + b) + 6 * a * b
            assert high**2 >= least(e)
        best = min(bounds, key=lambda point: bounds[point][0])
        assert best in {(F(0), F(0)), (F(0), e), (e, F(0))}
        low, high = bounds[best]
        assert low**2 <= least(e) <= high**2
        # Sopra 1/6 vince il vertice asimmetrico, sotto quello speculare.
        assert e == F(1, 6) or (best == (F(0), F(0))) == (e < F(1, 6))


def test_vertex_values():
    for e in ERRORS:
        low, high = affinity(table(e, F(0), F(0)))
        assert low <= 2 * e <= high
        assert e == F(1, 6) or low == high  # 1/6 non è un decimale finito.
        for a, b in ((F(0), e), (e, F(0))):
            low, high = affinity(table(e, a, b))
            assert low**2 <= e * (1 - 2 * e) <= high**2
            assert high - low <= F(1, 10**30)
        low, high = affinity(table(e, e, e))
        assert low**2 <= 4 * e * (1 - e) <= high**2


def test_asymmetric_point_at_nine_twentyfifths():
    e = F(9, 25)
    low, high = affinity(table(e, F(0), e))
    assert low**2 < F(63, 625) < high**2  # 3√7/25 è irrazionale.
    assert F(63, 625) == least(e) < F(324, 625) == 4 * e * e
    assert table(e, F(0), e) == {
        (0, 0): (F(7, 25), F(9, 25)),
        (0, 1): (F(9, 25), F(0)),
        (1, 0): (F(9, 25), F(0)),
        (1, 1): (F(0), F(16, 25)),
    }


def test_mirrored_family_keeps_its_least_bound():
    for e in ERRORS:
        for a in grid(e):
            low, high = affinity(table(e, a, a))
            assert high >= 2 * e
            assert (low <= 2 * e) == (a == 0 or e == F(1, 2))


def test_sixty_three_is_not_a_sum_of_two_rational_squares():
    # a² + b² = 7c² non ha soluzioni intere con c > 0: qui per c ≤ 40.
    squares = {n * n for n in range(110)}
    for c in range(1, 41):
        assert not any(7 * c * c - a * a in squares for a in range(3 * c))


def test_states_approach_the_bound_without_reaching_it():
    e = F(9, 25)
    # joint_table usa i bit mascherati come chiavi: (i & 1, i & 2).
    expected = {(a, 2 * b): m for (a, b), m in table(e, F(0), e).items()}
    bound = affinity(table(e, F(0), e))[1] ** 2
    gaps = []
    for x, z in [(F(5, 2), F(1, 2)), *(point(n) for n in range(5))]:
        assert x * x + 3 * z * z == 7
        u, v = near(x, z)
        assert sum(map(weight, u)) == sum(map(weight, v)) == 1
        assert error(u, v, 1) == error(u, v, 2) == e
        assert joint_table(u, v, (1, 2)) == expected
        gain = weight(overlap(u, v))
        assert gain == F(63, 625) - F(18, 625) * z * z
        assert gain < F(63, 625) < bound
        gaps.append(F(63, 625) - gain)
    assert gaps == sorted(gaps, reverse=True)
    assert gaps[1] == F(18, 600625) and F(62, 625) < F(63, 625) - gaps[1]
    assert gaps[-1] < F(1, 10**20)
