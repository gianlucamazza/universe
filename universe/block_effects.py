"""Block records against every effect, and thresholds as cuts.

Mirrors `Universe.BlockEffects`. A configuration lists the visible bits of
each block; the reduced matrix sums the product of two amplitudes over every
hidden word. With ``E`` and ``O`` the reduced matrices of the even and the
odd branch, the two branches differ by ``(a^2 - b^2) (E - O)``, so every
effect has error sum at least ``b^2 (tr E + tr O)``
(`Universe.BlockEffects.every_effect`). A wholly visible block reaches it by
its parity (`Universe.BlockEffects.whole_block`); a fragment missing a bit of
every block answers the whole mass (`Universe.BlockEffects.blind_fragment`).

For one qubit the reachable gains are a cut: ``t >= 0`` is reached exactly
when ``4 t^2 <= |r - r'|^2`` (`Universe.BlockEffects.qubit_cut`). Everything
is exact rational arithmetic; the cost is exponential in the number of bits.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from itertools import product

from universe.ring import Gauss, norm_sq

Config = tuple[tuple[int, ...], ...]
Matrix = list[list[Fraction]]
Bloch = tuple[Fraction, Fraction, Fraction]
Effect = tuple[Fraction, Fraction, Fraction, Fraction]


def amp(a: Fraction, b: Fraction, config: Sequence[Sequence[int]]) -> Fraction:
    """Amplitude of a full configuration: a if every block is even, b if odd."""
    parities = [sum(block) % 2 for block in config]
    if not any(parities):
        return a
    return b if all(parities) else Fraction(0)


def configs(widths: Sequence[int]) -> list[Config]:
    """Every assignment of one word of the given width to each block."""
    return list(product(*(list(product((0, 1), repeat=n)) for n in widths)))


def check_layout(hidden: Sequence[int], visible: Sequence[int]) -> None:
    if len(hidden) != len(visible) or not hidden:
        raise ValueError("one hidden and one visible width per block")
    if any(k < 0 or w < 0 or k + w == 0 for k, w in zip(hidden, visible, strict=True)):
        raise ValueError("every block needs at least one bit")


def reduced(
    a: Fraction, b: Fraction, hidden: Sequence[int], visible: Sequence[int]
) -> Matrix:
    """Unnormalized reduced matrix of the visible bits on ``configs(visible)``."""
    check_layout(hidden, visible)
    cs = configs(visible)
    vectors = [
        [amp(a, b, [x + h for x, h in zip(xs, hs, strict=True)]) for xs in cs]
        for hs in configs(hidden)
    ]
    n = len(cs)
    return [
        [sum((v[i] * v[j] for v in vectors), Fraction(0)) for j in range(n)]
        for i in range(n)
    ]


def trace(rho: Matrix) -> Fraction:
    rho = _square_exact(rho)
    return sum((rho[i][i] for i in range(len(rho))), Fraction(0))


def response(weight: Matrix, rho: Matrix) -> Fraction:
    """``Tr(M rho)`` for symmetric matrices."""
    weight, rho = _square_exact(weight), _square_exact(rho)
    n = len(rho)
    if len(weight) != n:
        raise ValueError("dimension mismatch")
    return sum(
        (weight[i][j] * rho[i][j] for i in range(n) for j in range(n)), Fraction(0)
    )


def error_sum(weight: Matrix, rho_u: Matrix, rho_v: Matrix) -> Fraction:
    """Sum of the two errors when the weight accepts u: twice the error."""
    return trace(rho_u) - response(weight, rho_u) + response(weight, rho_v)


def _rational(x: Fraction) -> Fraction:
    if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(x)


def _square_exact(matrix: Matrix) -> Matrix:
    n = len(matrix)
    if any(len(row) != n for row in matrix):
        raise ValueError("expected a square matrix")
    return [[_rational(x) for x in row] for row in matrix]


def is_psd(matrix: Matrix) -> bool:
    """Exact test of positivity for a symmetric rational matrix."""
    m = _square_exact(matrix)
    n = len(m)
    if any(m[i][j] != m[j][i] for i in range(n) for j in range(i)):
        return False
    for k in range(n):
        pivot = m[k][k]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(m[k][j] != 0 for j in range(k + 1, n)):
                return False
            continue
        for i in range(k + 1, n):
            factor = m[i][k] / pivot
            for j in range(k + 1, n):
                m[i][j] -= factor * m[k][j]
    return True


def is_effect(weight: Matrix) -> bool:
    """``0 <= M <= 1``."""
    weight = _square_exact(weight)
    n = len(weight)
    rest = [[(1 if i == j else 0) - weight[i][j] for j in range(n)] for i in range(n)]
    return is_psd(weight) and is_psd(rest)


def gram_effect(rows: Sequence[Sequence[Fraction]]) -> Matrix:
    """``A^T A / tr(A^T A)``: an effect for every nonzero rational matrix A."""
    n = len(rows[0])
    gram = [
        [sum((r[i] * r[j] for r in rows), Fraction(0)) for j in range(n)]
        for i in range(n)
    ]
    total = trace(gram)
    if total == 0:
        raise ValueError("zero matrix")
    return [[x / total for x in row] for row in gram]


def parity_effect(visible: Sequence[int], block: int) -> Matrix:
    """Accept when the given block is even."""
    cs = configs(visible)
    return [[Fraction(int(x == y and sum(x[block]) % 2 == 0)) for y in cs] for x in cs]


def lower_bound(
    a: Fraction, b: Fraction, hidden: Sequence[int], visible: Sequence[int]
) -> Fraction:
    """``b^2 (tr E + tr O)``: below it no effect, whatever the layout."""
    if b * b > a * a:
        raise ValueError("expected b^2 <= a^2")
    even = trace(reduced(Fraction(1), Fraction(0), hidden, visible))
    odd = trace(reduced(Fraction(0), Fraction(1), hidden, visible))
    return b * b * (even + odd)


def optimum(
    a: Fraction, b: Fraction, hidden: Sequence[int], visible: Sequence[int]
) -> Fraction:
    """Least error sum over all effects: ``2 b^2 T`` or the whole mass."""
    if b * b > a * a:
        raise ValueError("expected b^2 <= a^2")
    mass = trace(reduced(Fraction(1), Fraction(0), hidden, visible))
    if 0 in hidden:
        return 2 * b * b * mass
    return (a * a + b * b) * mass


def reaches(a: Fraction, b: Fraction, epsilon: Fraction) -> bool:
    """A fragment with a whole block reaches error epsilon <= 1/2.

    The test is ``V^2 <= 4 eps (1 - eps)`` with ``V = 2ab / (a^2 + b^2)``,
    as in `Universe.BlockEffects.block_cut`.
    """
    if b * b > a * a or 2 * epsilon > 1:
        raise ValueError("expected b^2 <= a^2 and epsilon <= 1/2")
    norm = a * a + b * b
    return (2 * a * b) ** 2 <= 4 * epsilon * (1 - epsilon) * norm * norm


def two_state_gap(
    nu: Fraction, nv: Fraction, p: Fraction, q: Fraction, g: Gauss
) -> Fraction:
    """``nu nv (nu nv - |g|^2) - (p nv - q nu)^2``.

    Nonnegative for every effect by `Universe.BlockEffects.two_state_bound`:
    nu, nv are the squared norms of two states, g their overlap, p and q the
    acceptances.
    """
    return nu * nv * (nu * nv - norm_sq(g)) - (p * nv - q * nu) ** 2


def valid(effect: Effect) -> bool:
    """``0 <= E <= 1`` for ``E = [[p, re + i im], [re - i im, q]]``."""
    p, q, re, im = effect
    off = re * re + im * im
    return 0 <= p <= 1 and 0 <= q <= 1 and off <= p * q and off <= (1 - p) * (1 - q)


def accept(r: Bloch, effect: Effect) -> Fraction:
    """``Tr(rho E)`` with ``rho = (1 + x X + y Y + z Z) / 2``."""
    x, y, z = map(_rational, r)
    p, q, re, im = map(_rational, effect)
    return (p + q + z * (p - q)) / 2 + x * re - y * im


def gain(r: Bloch, s: Bloch, effect: Effect) -> Fraction:
    """Difference of the acceptances; the error sum is ``1 - gain``."""
    return accept(r, effect) - accept(s, effect)


def distance_sq(r: Bloch, s: Bloch) -> Fraction:
    return sum(((x - y) ** 2 for x, y in zip(r, s, strict=True)), Fraction(0))


def reachable(r: Bloch, s: Bloch, t: Fraction) -> bool:
    """The cut: a gain t >= 0 is reached exactly when ``4 t^2 <= |r - s|^2``."""
    if t < 0:
        raise ValueError("expected a nonnegative gain")
    return 4 * t * t <= distance_sq(r, s)


def cut_effect(r: Bloch, s: Bloch, t: Fraction) -> Effect:
    """A rational effect of gain exactly t, for every reachable t."""
    if not reachable(r, s, t):
        raise ValueError("gain above the threshold")
    d = distance_sq(r, s)
    if d == 0:
        return (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    scale = t / d
    half = Fraction(1, 2)
    dx, dy, dz = (x - y for x, y in zip(r, s, strict=True))
    return (half + scale * dz, half - scale * dz, scale * dx, -scale * dy)
