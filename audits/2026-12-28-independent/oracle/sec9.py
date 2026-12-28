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


q = Fr(1, 4)
C1 = mat([[G(q, q), G(q)], [G(-q), G(q, -q)]])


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
    M0 = mp.inverse(Pn.H * Pn) * Pn.H * Y0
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
