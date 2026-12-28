# ruff: noqa
import itertools, random, sys, math, collections
from fractions import Fraction as Fr
import mpmath as mp
from oracle import *

rng = random.Random(20261228)
I = G(0, 1)
anomalies = []


def note(tag, C, v):
    if v.startswith("ANOMALY"):
        anomalies.append((tag, C, v))


print("== 1. Paper examples ==")
q = Fr(1, 4)
C1 = mat([[G(q, q), G(q)], [G(-q), G(q, -q)]])
C2 = mat([[G(q), G(q)], [G(-q), G(q)]])
v, t, U = classify(C1)
print("C (3/4 example):", v, t)
assert v == "RATIONAL_OBST" and t == Fr(3, 4)
v, t, U = classify(C2)
print("C' (1/2 example):", v, t, "U =", U)
assert v == "ATTAINED" and t == Fr(1, 2)
# paper's stated U for C'
c = G(Fr(1, 2), Fr(1, 2))
Up = scal(G(4) * c, dag(C2))
assert eq(mul(dag(Up), Up), eye(2)) and tr(mul(Up, C2)) == c and c.n() == Fr(1, 2)
print("paper's U for C' verified exactly")
C3 = mat([[Fr(1, 2), 0, 0], [Fr(1, 2), 0, 0], [Fr(1, 2), 0, 0]])
v, t, U = classify(C3)
print("singular 3x3 example:", v, t)
assert v == "RATIONAL_OBST" and t == Fr(3, 4)
for k in range(1, 5):
    n = 2 * k
    Ck = [[Z] * n for _ in range(n)]
    for b in range(k):
        for i in range(2):
            for j in range(2):
                Ck[2 * b + i][2 * b + j] = C1[i][j]
    v, t, U = classify(Ck)
    print(f"C_k k={k}:", v, t)
    assert v == "RATIONAL_OBST" and t == Fr(3 * k * k, 4)
for D in ([G(1), G(1, 1)], [G(1, 1), G(2, 2)]):
    Cd = [[D[i] if i == j else Z for j in range(2)] for i in range(2)]
    print("diag", D, classify(Cd)[:2])

print(
    "== 2. Brute force over small rational unitaries on the 3/4 example (experimental) =="
)
# all 2x2 unitaries [[a,b],[-conj(b) w, conj(a) w]] with a,b in Z[i]/d, |a|^2+|b|^2=1, w in units/5-points
best = collections.defaultdict(Fr)
for d in (1, 5, 13, 25, 65):
    pts = [G(Fr(x, d), Fr(y, d)) for x in range(-d, d + 1) for y in range(-d, d + 1)]
    byn = collections.defaultdict(list)
    for p in pts:
        byn[p.n()].append(p)
    units = byn[Fr(1)]
    for nrm, la in byn.items():
        if nrm > 1:
            continue
        for a in la:
            for b in byn.get(1 - nrm, []):
                for w in units:
                    Uq = [[a, b], [-(b.conj() * w), a.conj() * w]]
                    g = tr(mul(Uq, C1)).n()
                    assert g < Fr(3, 4)
                    if g > best[d]:
                        best[d] = g
    print(
        f"  denominators | {d}: best gain {float(best[d]):.6f}  (sup 0.75, never reached)"
    )

print("== 3. Exhaustive 2x2, entries in {0,±1,±i,±1±i} ==")
vals = [G(a, b) for a in (-1, 0, 1) for b in (-1, 0, 1)]
cnt = collections.Counter()
for e in itertools.product(vals, repeat=4):
    C = [[e[0], e[1]], [e[2], e[3]]]
    v, t, U = classify(C)
    note("ex2", C, v)
    # closed form cross-check, exact: t = F + 2 sqrt(D)
    F = sum(x.n() for x in e)
    det = e[0] * e[3] - e[1] * e[2]
    D = det.n()
    sq = Fr(math.isqrt(D.numerator), math.isqrt(D.denominator))
    rational_t = sq * sq == D
    if rational_t:
        tt = F + 2 * sq
        assert t == tt, (C, t, tt)
        assert (v == "ATTAINED") == is_two_squares(tt), (C, v, tt)
    else:
        assert v == "IRRATIONAL", (C, v)
    cnt[v] += 1
print("  ", dict(cnt))

print("== 4. Random / structured, n = 2..5 ==")


def rnd(n, h=2):
    return [
        [G(rng.randint(-h, h), rng.randint(-h, h)) for _ in range(n)] for _ in range(n)
    ]


cnt = collections.Counter()
for n in (3, 4):
    for _ in range(1500):
        C = rnd(n, 1)
        v, t, U = classify(C)
        note("rand", C, v)
        cnt[(n, v)] += 1


# structured: C = U1 * blockdiag(...) * U2 with rational unitaries (metamorphic invariance)
def bd(blocks):
    n = sum(len(b) for b in blocks)
    M = [[Z] * n for _ in range(n)]
    o = 0
    for b in blocks:
        for i in range(len(b)):
            for j in range(len(b)):
                M[o + i][o + j] = b[i][j]
        o += len(b)
    return M


pool2 = [
    C1,
    C2,
    mat([[1, 1], [0, 1]]),
    mat([[1, 2], [3, 4]]),
    mat([[G(1, 1), 1], [0, 2]]),
    mat([[2, 0], [0, 1]]),
    mat([[1, 1], [1, 1]]),
    mat([[0, 0], [0, 0]]),
    mat([[3, 4], [-4, 3]]),
]
pool1 = [mat([[x]]) for x in (0, 1, G(1, 1), 3, G(2, 1), Fr(1, 2))]
meta = collections.Counter()
for _ in range(400):
    blocks = [rng.choice(pool2) for _ in range(rng.randint(1, 2))] + [
        rng.choice(pool1) for _ in range(rng.randint(0, 1))
    ]
    C = bd(blocks)
    n = len(C)
    v, t, U = classify(C)
    note("struct", C, v)
    V, W = rand_unitary(n, rng), rand_unitary(n, rng)
    C2_ = mul(mul(V, C), W)
    v2, t2, U2 = classify(C2_)
    note("meta", C2_, v2)
    lam = G(rng.randint(1, 3), rng.randint(0, 3))
    v3, t3, U3 = classify(scal(lam, C))
    note("scale", C, v3)
    assert v == v2 and t == t2, ("metamorphic unitary invariance", C, v, v2, t, t2)
    if t is not None:
        assert t3 == lam.n() * t and (v3 == "ATTAINED") == is_two_squares(t3)
    vd, td, Ud = classify(dag(C))
    assert (vd, td) == (v, t)
    meta[(n, v)] += 1
print("  random:", dict(cnt))
print("  structured+metamorphic:", dict(meta))

print(
    "== 5. Odd dimension, invertible: t rational => attained (experimental check of Thm odd) =="
)
odd = collections.Counter()
for _ in range(600):
    n = rng.choice((3, 5))
    blocks = [
        rng.choice(
            [p for p in pool2 if not (p[0][0] * p[1][1] - p[0][1] * p[1][0]).iszero()]
        )
        for _ in range((n - 1) // 2)
    ]
    blocks.append(rng.choice(pool1[1:]))
    C = mul(mul(rand_unitary(n, rng, 1), bd(blocks)), rand_unitary(n, rng, 1))
    v, t, U = classify(C)
    note("odd", C, v)
    odd[v] += 1
    assert v != "RATIONAL_OBST", C
print("  ", dict(odd))

print("== 6. Rank one C = x y^dag ==")
r1 = collections.Counter()
for _ in range(500):
    n = rng.randint(1, 4)
    x = [G(rng.randint(-2, 2), rng.randint(-2, 2)) for _ in range(n)]
    y = [G(rng.randint(-2, 2), rng.randint(-2, 2)) for _ in range(n)]
    C = [[x[i] * y[j].conj() for j in range(n)] for i in range(n)]
    s = sum(a.n() for a in x) * sum(b.n() for b in y)
    v, t, U = classify(C)
    note("r1", C, v)
    assert t == s and (v == "ATTAINED") == is_two_squares(s), (x, y, v, t, s)
    r1[v] += 1
print("  ", dict(r1))

print("== 7. Diagonal: criterion vs entrywise ratio test ==")
dg = collections.Counter()
for _ in range(800):
    n = rng.randint(1, 4)
    d = [G(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(n)]
    C = [[d[i] if i == j else Z for j in range(n)] for i in range(n)]
    v, t, U = classify(C)
    note("diag", C, v)
    nz = [z for z in d if not z.iszero()]

    def issq(q):
        return (
            math.isqrt(q.numerator) ** 2 == q.numerator
            and math.isqrt(q.denominator) ** 2 == q.denominator
        )

    entry = all(issq(z.n() / nz[0].n()) for z in nz) if nz else True
    assert (v == "ATTAINED") == entry, (d, v)
    dg[v] += 1
print("  ", dict(dg))

print("== 8. Irrational optimum: sup approached, exact gains below t (experimental) ==")
C = mat([[1, 0], [0, G(1, 1)]])  # t = (1+sqrt2)^2
v, t, U = classify(C)
print("  diag(1,1+i):", v)
tnum = (1 + mp.sqrt(2)) ** 2
H = mp.matrix([[1, 0], [0, mp.sqrt(2)]])
Uopt = H * mp.matrix([[1, 0], [0, 1 / mp.mpc(1, 1)]])
for den in (10, 100, 10**4, 10**8):
    # Cayley of rational approximation of Cayley^{-1}(Uopt)
    Kc = (mp.eye(2) - Uopt) * mp.inverse(mp.eye(2) + Uopt)
    X = [
        [
            G(
                Fr(int(mp.nint(mp.re(Kc[i, j]) * den)), den),
                Fr(int(mp.nint(mp.im(Kc[i, j]) * den)), den),
            )
            for j in range(2)
        ]
        for i in range(2)
    ]
    K = [[(X[i][j] - X[j][i].conj()) * G(Fr(1, 2)) for j in range(2)] for i in range(2)]
    Uq = cayley(K)
    assert eq(mul(dag(Uq), Uq), eye(2))
    g = tr(mul(Uq, C)).n()
    print(
        f"   den {den:>9}: t - gain = {mp.nstr(tnum - mp.mpf(g.numerator) / g.denominator, 5)}"
    )
    assert mp.mpf(g.numerator) / g.denominator < tnum

print(
    "== 9. Certificate completeness in arbitrary n via density (audit's own argument) =="
)


# C = X Y^dag with Y = P M, X = C Y (Y^dag Y)^-1 ; cost = |X|_F^2 |Y|_F^2 -> t(C)
def inv_exact(A):
    n = len(A)
    M = [A[i][:] + eye(n)[i] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if not M[r][c].iszero())
        M[c], M[p] = M[p], M[c]
        iv = M[c][c].inv()
        M[c] = [x * iv for x in M[c]]
        for r in range(n):
            if r != c and not M[r][c].iszero():
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [r[n:] for r in M]


fro = lambda A: sum((x.n() for r in A for x in r), Fr(0))
for name, C in (
    (
        "random invertible 3x3",
        mat([[1, G(0, 1), 2], [0, G(1, 1), 1], [1, 1, G(0, -1)]]),
    ),
    ("4x4 = C_2 (t=3, obstructed)", bd([C1, C1])),
    (
        "singular 3x3 rank 2",
        mat([[1, 2, 3], [G(0, 1), 1, G(1, 1)], [G(1, 1), 3, G(4, 1)]]),
    ),
):
    n = len(C)
    Ae, Hn, s = num_root(C)
    tnum = s * s
    Cn = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            Cn[i, j] = C[i][j].c()
    Uu, Sg, Vh = mp.svd_c(Cn)
    r = sum(1 for k in range(n) if Sg[k] > mp.mpf(10) ** -30)
    Y0 = Vh.H[:, :r] * mp.diag([mp.sqrt(Sg[k]) for k in range(r)])
    # rational basis P of Im(C^dag): pick r independent columns of C^dag (exact)
    Cd = dag(C)
    cols = []
    for j in range(n):
        trial = cols + [j]
        sub = mp.matrix(n, len(trial))
        for a, jj in enumerate(trial):
            for i in range(n):
                sub[i, a] = Cd[i][jj].c()
        if (
            len(trial) <= n
            and mp.svd_r(
                mp.matrix(
                    [[abs(sub[i, a]) for a in range(len(trial))] for i in range(n)]
                ),
                compute_uv=False,
            )
            is not None
        ):
            S_ = mp.svd_c(sub, compute_uv=False)
            if min(S_) > mp.mpf(10) ** -30:
                cols = trial
        if len(cols) == r:
            break
    P = [[Cd[i][j] for j in cols] for i in range(n)]
    Pn = mp.matrix(n, r)
    for i in range(n):
        for a in range(r):
            Pn[i, a] = P[i][a].c()
    M0 = mp.lu_solve(Pn, Y0)  # least squares; exact since Y0 in span
    out = []
    for den in (4, 64, 10**4, 10**8):
        M = [
            [
                G(
                    Fr(int(mp.nint(mp.re(M0[i, j]) * den)), den),
                    Fr(int(mp.nint(mp.im(M0[i, j]) * den)), den),
                )
                for j in range(r)
            ]
            for i in range(r)
        ]
        Y = mul(P, M)
        X = mul(mul(C, Y), inv_exact(mul(dag(Y), Y)))
        assert eq(
            mul(X, dag(Y)), C
        )  # exact rational factorisation = a certificate with unit weights
        K = fro(X) * fro(Y)
        gap = mp.mpf(K.numerator) / K.denominator - tnum
        assert gap > -(mp.mpf(10) ** -40)
        out.append(mp.nstr(gap, 4))
    print(f"  {name}: t={mp.nstr(tnum, 12)}; cost - t for den 4,64,1e4,1e8 = {out}")

print("\nANOMALIES:", len(anomalies))
for a in anomalies[:10]:
    print(a)
