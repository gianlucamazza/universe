# ruff: noqa
"""Independent oracle for the attainment criterion. No Universe code is imported.

Exact objects: Gaussian rationals as (Fraction re, Fraction im) wrapped in class G.
Numerics (mpmath, 60 digits) are used ONLY to guess candidates; every positive
verdict is then certified in exact arithmetic.

Classical facts used (not the theorem under audit):
  * max_U |tr(UC)| = tr H, H = sqrt(C^dag C); equality iff UC = w H with |w| = 1.
  * Reflections 1 - w w^dag / d with 2 Re d = |w|^2 are unitary.
Verdicts:
  ATTAINED      : explicit U over Q(i), exactly unitary, |tr(UC)|^2 == t exactly (t certified).
  RATIONAL_OBST : t certified rational (B PSD, B^2 = t A, tr B = t exactly) and not a sum of
                  two squares  => non-attained by the trivial direction.
  IRRATIONAL    : exact exclusion of every possible rational optimum.
  UNDETERMINED  : guessing or enclosure could not provide an exact certificate.
  ANOMALY       : anything contradicting the claimed theorem.
"""

from fractions import Fraction as Fr
import itertools, math, random, sys
import mpmath as mp

mp.mp.dps = 60


class G:
    __slots__ = ("re", "im")

    def __init__(s, re=0, im=0):
        s.re, s.im = Fr(re), Fr(im)

    def __add__(s, o):
        return G(s.re + o.re, s.im + o.im)

    def __sub__(s, o):
        return G(s.re - o.re, s.im - o.im)

    def __neg__(s):
        return G(-s.re, -s.im)

    def __mul__(s, o):
        return G(s.re * o.re - s.im * o.im, s.re * o.im + s.im * o.re)

    def conj(s):
        return G(s.re, -s.im)

    def n(s):
        return s.re * s.re + s.im * s.im

    def inv(s):
        d = s.n()
        return G(s.re / d, -s.im / d)

    def __eq__(s, o):
        return s.re == o.re and s.im == o.im

    def __hash__(s):
        return hash((s.re, s.im))

    def iszero(s):
        return s.re == 0 and s.im == 0

    def __repr__(s):
        return f"({s.re}+{s.im}i)"

    def c(s):
        return mp.mpc(
            mp.mpf(s.re.numerator) / s.re.denominator,
            mp.mpf(s.im.numerator) / s.im.denominator,
        )


Z, ONE = G(0), G(1)


def mat(rows):
    return [[x if isinstance(x, G) else G(x) for x in r] for r in rows]


def mul(A, B):
    return [
        [sum((A[i][k] * B[k][j] for k in range(len(B))), Z) for j in range(len(B[0]))]
        for i in range(len(A))
    ]


def dag(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def eye(n):
    return [[ONE if i == j else Z for j in range(n)] for i in range(n)]


def tr(A):
    return sum((A[i][i] for i in range(len(A))), Z)


def eq(A, B):
    return all(a == b for ra, rb in zip(A, B) for a, b in zip(ra, rb))


def scal(a, A):
    return [[a * x for x in r] for r in A]


def is_two_squares(q):
    """q >= 0 rational is x^2+y^2 with x,y rational iff p = 3 mod 4 divides num*den evenly."""
    if q < 0:
        return False
    if q == 0:
        return True
    m = q.numerator * q.denominator
    p = 2
    while p * p <= m:
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        if p % 4 == 3 and e % 2:
            return False
        p += 1
    return not (m % 4 == 3)


def gauss_with_norm(q):
    """Brute-force g in Q(i) with |g|^2 = q (q a sum of two squares), independent search."""
    a, b = q.numerator, q.denominator
    m = a * b  # q = m / b^2
    r = math.isqrt(m)
    for x in range(r + 1):
        y2 = m - x * x
        y = math.isqrt(y2)
        if y * y == y2:
            return G(Fr(x, b), Fr(y, b))
    return None


def reflect_to(X, Y):
    """U over Q(i), unitary, with U X = Y, given X^dag X == Y^dag Y (exact). Product of reflections."""
    n = len(X)
    U = eye(n)
    cols = lambda M, k: [M[i][k] for i in range(n)]
    for k in range(len(X[0])):
        x = [sum((U[i][j] * X[j][k] for j in range(n)), Z) for i in range(n)]
        y = cols(Y, k)
        w = [a - b for a, b in zip(x, y)]
        if all(z.iszero() for z in w):
            continue
        d = sum((wi.conj() * xi for wi, xi in zip(w, x)), Z)
        assert not d.iszero()
        di = d.inv()
        V = [
            [(ONE if i == j else Z) - di * w[i] * w[j].conj() for j in range(n)]
            for i in range(n)
        ]
        U = mul(V, U)
    return U


def num_root(C):
    n = len(C)
    A = mp.matrix(n, n)
    Ae = mul(dag(C), C)
    for i in range(n):
        for j in range(n):
            A[i, j] = Ae[i][j].c()
    E, Q = mp.eigh(A)
    E = [e if e > mp.mpf(10) ** -45 else mp.mpf(0) for e in E]
    H = Q * mp.diag([mp.sqrt(max(e, 0)) for e in E]) * Q.H
    return Ae, H, sum(mp.sqrt(max(e, 0)) for e in E)


def rat(x, maxden=10**9, tol=mp.mpf(10) ** -40):
    f = Fr(int(mp.nint(x * 2**150)), 2**150).limit_denominator(maxden)
    return f if abs(mp.mpf(f.numerator) / f.denominator - x) < tol else None


def psd_exact_trace_one_family(B, n):
    """Exact PSD test for Hermitian B over Q(i): all principal minors >= 0 (small n)."""

    def det(M):
        m = len(M)
        if m == 0:
            return ONE
        M = [r[:] for r in M]
        d = ONE
        for c in range(m):
            p = next((r for r in range(c, m) if not M[r][c].iszero()), None)
            if p is None:
                return Z
            if p != c:
                M[c], M[p] = M[p], M[c]
                d = -d
            d = d * M[c][c]
            iv = M[c][c].inv()
            for r in range(c + 1, m):
                f = M[r][c] * iv
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
        return d

    if not eq(B, dag(B)):
        return False
    for k in range(1, n + 1):
        for S in itertools.combinations(range(n), k):
            dd = det([[B[i][j] for j in S] for i in S])
            if dd.im != 0 or dd.re < 0:
                return False
    return True


def _denominator(A):
    return math.lcm(
        *(d for row in A for z in row for d in (z.re.denominator, z.im.denominator))
    )


def _sqrt_upper(q, scale=10**30):
    x = math.isqrt(q.numerator * scale**2 // q.denominator)
    return Fr(x + 1, scale)


def _irrational(A, H):
    """An exact sufficient test: N*t is integral whenever t is rational.

    If N*A is Gaussian-integral, its eigenvalues, their square roots and
    their sum squared are algebraic integers. Rational algebraic integers
    are integers. Weyl and |sqrt(a)-sqrt(b)| <= sqrt(|a-b|) for a,b >= 0
    bound the error from a checked PSD approximation P of sqrt(A).
    The approximation itself has no evidentiary role.
    """
    n = len(A)
    scale = 10**44
    P = [
        [
            G(
                Fr(int(mp.nint(mp.re(H[i, j]) * scale)), scale),
                Fr(int(mp.nint(mp.im(H[i, j]) * scale)), scale),
            )
            for j in range(n)
        ]
        for i in range(n)
    ]
    P = [
        [
            (P[i][j] + P[j][i].conj()) * G(Fr(1, 2))
            + (G(Fr(n, scale)) if i == j else Z)
            for j in range(n)
        ]
        for i in range(n)
    ]
    if not psd_exact_trace_one_family(P, n):
        return False
    P2 = mul(P, P)
    e = max(
        sum(
            abs((A[i][j] - P2[i][j]).re) + abs((A[i][j] - P2[i][j]).im)
            for j in range(n)
        )
        for i in range(n)
    )
    delta = n * _sqrt_upper(e)
    lo, hi = max(Fr(0), tr(P).re - delta) ** 2, (tr(P).re + delta) ** 2
    N = _denominator(A)
    return math.ceil(N * lo) > math.floor(N * hi)


def classify(C):
    """Return (verdict, t or None, U or None); failed guesses are not proofs."""
    n = len(C)
    if all(x.iszero() for r in C for x in r):
        return "ATTAINED", Fr(0), eye(n)
    Ae, H, s = num_root(C)
    N = _denominator(Ae)
    t_num = s * s
    # The nearest grid point is only a guess; the Gram witness checks it.
    t = Fr(int(mp.nint(t_num * N)), N)
    # Avoid an unbounded reconstruction/factorization search.
    if t <= 0 or abs(mp.mpf(t.numerator) / t.denominator - t_num) > mp.mpf(10) ** -35:
        return ("IRRATIONAL" if _irrational(Ae, H) else "UNDETERMINED"), None, None
    B = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            z = s * H[i, j]
            a, b = (
                rat(mp.re(z), max(10**9, min(N, 10**30))),
                rat(mp.im(z), max(10**9, min(N, 10**30))),
            )
            if a is None or b is None:
                return (
                    ("IRRATIONAL" if _irrational(Ae, H) else "UNDETERMINED"),
                    None,
                    None,
                )
            B[i][j] = G(a, b)
    ok = (
        eq(mul(B, B), scal(G(t), Ae))
        and tr(B) == G(t)
        and psd_exact_trace_one_family(B, n)
    )
    if not ok:
        return ("IRRATIONAL" if _irrational(Ae, H) else "UNDETERMINED"), None, None
    # Bound exhaustive number-theoretic searches; even a certified rational
    # value does not justify an unverified verdict about its attainability.
    if t.numerator * t.denominator > 10**14:
        return "UNDETERMINED", t, None
    if not is_two_squares(t):
        return "RATIONAL_OBST", t, None
    g = gauss_with_norm(t)
    if g is None:
        return "ANOMALY: two-squares test true but no Gaussian element found", t, None
    M = scal(g * G(1 / t), B)
    assert eq(mul(dag(M), M), Ae)
    U = reflect_to(C, M)
    good = eq(mul(dag(U), U), eye(n)) and eq(mul(U, C), M) and tr(mul(U, C)).n() == t
    return ("ATTAINED" if good else "ANOMALY: constructed U fails exact check"), t, U


def cayley(K):
    """(1-K)(1+K)^-1 for skew-Hermitian K over Q(i) by exact Gauss-Jordan."""
    n = len(K)
    P = [[(ONE if i == j else Z) + K[i][j] for j in range(n)] for i in range(n)]
    Mi = [[(ONE if i == j else Z) - K[i][j] for j in range(n)] for i in range(n)]
    A = [P[i] + eye(n)[i] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if not A[r][c].iszero())
        A[c], A[p] = A[p], A[c]
        iv = A[c][c].inv()
        A[c] = [x * iv for x in A[c]]
        for r in range(n):
            if r != c and not A[r][c].iszero():
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    Pinv = [r[n:] for r in A]
    return mul(Mi, Pinv)


def rand_unitary(n, rng, h=2):
    X = [
        [G(rng.randint(-h, h), rng.randint(-h, h)) for _ in range(n)] for _ in range(n)
    ]
    K = [[(X[i][j] - X[j][i].conj()) * G(Fr(1, 2)) for j in range(n)] for i in range(n)]
    U = cayley(K)
    assert eq(mul(dag(U), U), eye(n))
    return U
