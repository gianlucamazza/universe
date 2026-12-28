"""Il recupero dopo un canale su due registri, in aritmetica esatta.

Il blocco è una matrice sugli indici della coppia; la porta è una
qualunque isometria, anche non prodotto. I teoremi sono in
`Universe.ProductOptimum`.

Un certificato è una lista di termini (w, a, b) con C = Σ w |a><b| e
w ≥ 0: ogni porta isometrica ha V² ≤ (Σ w ‖a‖²)(Σ w ‖b‖²). I certificati
si moltiplicano sul prodotto tensore. Se C = P G con P positivo e G
unitaria, il certificato viene dalla fattorizzazione razionale di P e vale
(tr P)².

Per un blocco due per due c'è un certificato razionale di costo al più
F + 2δ, per ogni δ > 0 con δ² ≥ D: sul prodotto di due blocchi limita
tutte le porte con il prodotto dei due tagli.

Il calcolo è indipendente da Lean: V² è calcolato da tr(C W†) sulla
matrice intera, e i certificati sono verificati ricomponendo il blocco.
`cut_certificate` scrive il certificato dal lato di C C†, mentre
`Universe.ProductOptimum.cutB` lo scrive dal lato di C†C: i costi sono
gli stessi.
"""

from collections.abc import Sequence
from fractions import Fraction

from universe.channel_optimum import det_sq, frob
from universe.choi_kraus import factor
from universe.kraus_channels import (
    IDENTITY,
    ONE,
    PAULI_Z,
    ZERO,
    Matrix,
    Term,
    Vector,
    act,
    check_matrix,
    dagger,
    gain,
    identity,
    is_isometry,
    kron,
    matmul,
    norm,
    trace,
)
from universe.ring import Gauss, g, norm_sq
from universe.visibility_optimum import rational_sqrt, two_squares

Piece = tuple[Fraction, Vector, Vector]


def twin_terms(p: int | Fraction) -> list[Term]:
    """Flip di fase correlato su due registri: con probabilità p agisce
    Z ⊗ Z. `Universe.ProductOptimum.twinKraus`."""
    if type(p) not in (int, Fraction) or not 0 <= p <= 1:
        raise ValueError("serve una probabilità razionale")
    p = Fraction(p)
    return [(1 - p, identity(4)), (p, kron(PAULI_Z, PAULI_Z))]


def value(gate: Matrix, block: Matrix) -> Fraction:
    """V² = |tr(C W†)|² per una porta isometrica di qualunque dimensione:
    `Universe.ProductOptimum.value2` su due registri."""
    n = check_matrix(block)
    check_matrix(gate, n)
    if not is_isometry(gate):
        raise ValueError("serve una porta isometrica")
    return norm_sq(gain(gate, block))


def product_value(u1: Matrix, c1: Matrix, u2: Matrix, c2: Matrix) -> Fraction:
    """`Universe.ProductOptimum.product_value`: sulle porte prodotto V² è
    il prodotto dei due valori."""
    return value(u1, c1) * value(u2, c2)


def _pieces(pieces: object, n: int) -> list[Piece]:
    if not isinstance(pieces, (list, tuple)):
        raise TypeError("serve una lista di termini (peso, a, b)")
    out: list[Piece] = []
    for piece in pieces:
        if not isinstance(piece, tuple) or len(piece) != 3:
            raise TypeError("ogni termine è una terna (peso, a, b)")
        w, a, b = piece
        if type(w) not in (int, Fraction):
            raise TypeError("peso: serve un razionale esatto")
        if w < 0:
            raise ValueError("i pesi devono essere non negativi")
        for v in (a, b):
            if not isinstance(v, tuple) or len(v) != n:
                raise ValueError("vettore di dimensione sbagliata")
        out.append((Fraction(w), a, b))
    return out


def bil(pieces: Sequence[Piece], n: int) -> Matrix:
    """Σ w |a><b|, `Universe.ProductOptimum.bil`."""
    out = [[ZERO] * n for _ in range(n)]
    for w, a, b in _pieces(pieces, n):
        for r in range(n):
            for c in range(n):
                out[r][c] = out[r][c] + g(w) * a[r] * b[c].conj()
    return tuple(tuple(row) for row in out)


def bound(block: Matrix, pieces: Sequence[Piece]) -> Fraction:
    """Il limite (Σ w ‖a‖²)(Σ w ‖b‖²) di `Universe.ProductOptimum.certificate`.

    Rifiuta un certificato che non ricompone il blocco o ha pesi negativi.
    """
    n = check_matrix(block)
    checked = _pieces(pieces, n)
    if bil(checked, n) != block:
        raise ValueError("il certificato non ricompone il blocco")
    left = sum((w * norm(a) for w, a, _ in checked), Fraction())
    right = sum((w * norm(b) for w, _, b in checked), Fraction())
    return left * right


def tensor(first: Sequence[Piece], second: Sequence[Piece]) -> list[Piece]:
    """Il certificato del prodotto tensore: `Universe.ProductOptimum.bil_kron`."""
    return [
        (
            w1 * w2,
            tuple(x * y for x in a1 for y in a2),
            tuple(x * y for x in b1 for y in b2),
        )
        for w1, a1, b1 in first
        for w2, a2, b2 in second
    ]


def polar_certificate(block: Matrix, gate: Matrix) -> list[Piece]:
    """Il certificato di C = P G: `Universe.ProductOptimum.polar_certificate`.

    Chiede G isometrica e P = C G† hermitiano e positivo; altrimenti
    solleva `ValueError`. I due costi valgono tr P.
    """
    n = check_matrix(block)
    check_matrix(gate, n)
    if not is_isometry(gate):
        raise ValueError("serve una porta isometrica")
    p = matmul(block, dagger(gate))
    return [(w, a, act(dagger(gate), a)) for w, a in factor(p)]


def polar_maximum(block: Matrix, gate: Matrix) -> Fraction:
    """(tr P)², il limite superiore di V² su tutte le porte isometriche
    quando C = P G: `Universe.ProductOptimum.polar_upper`."""
    polar_certificate(block, gate)
    t = trace(matmul(block, dagger(gate))).re
    return t * t


def cut_certificate(block: Matrix, delta: int | Fraction) -> list[Piece]:
    """Un certificato razionale di costo al più F + 2δ per un blocco due
    per due, con δ ≥ 0 e δ² ≥ D: `Universe.ProductOptimum.cut_cost`.

    Con K = C C† + δ e κ = det K = D + δF + δ² > 0, i termini sono
    (w/κ, a, C† adj(K) a) per a fra le colonne di C, con w = 1, e i vettori
    di base, con w = δ. I costi sono (F + 2δ)/κ e 2D + δF.
    """
    check_matrix(block, 2)
    if type(delta) not in (int, Fraction) or delta < 0:
        raise ValueError("serve δ razionale non negativo")
    delta = Fraction(delta)
    f, d = frob(block), det_sq(block)
    if delta * delta < d:
        raise ValueError("serve δ² ≥ D")
    kappa = d + delta * f + delta * delta
    if kappa == 0:
        raise ValueError("serve κ > 0: con D = 0 prendere δ > 0")
    k = matmul(block, dagger(block))
    k = tuple(
        tuple(k[r][c] + (g(delta) if r == c else ZERO) for c in range(2))
        for r in range(2)
    )
    adj: Matrix = ((k[1][1], ZERO - k[0][1]), (ZERO - k[1][0], k[0][0]))
    b = matmul(dagger(block), adj)
    columns: list[tuple[Fraction, Vector]] = [
        (Fraction(1), (block[0][0], block[1][0])),
        (Fraction(1), (block[0][1], block[1][1])),
        (delta, (ONE, ZERO)),
        (delta, (ZERO, ONE)),
    ]
    return [(w / kappa, a, act(b, a)) for w, a in columns if w != 0]


#: 1 ⊗ X, `Universe.ProductOptimum.flipSecond`.
FLIP_SECOND: Matrix = kron(IDENTITY, ((ZERO, ONE), (ONE, ZERO)))


def above(block: Matrix, t: int | Fraction) -> bool:
    """t ≥ F + 2√D, senza radici: `Universe.ProductOptimum.Above`."""
    if type(t) not in (int, Fraction):
        raise TypeError("serve un razionale esatto")
    f = frob(block)
    return t >= f and 4 * det_sq(block) <= (t - f) ** 2


def pair_bound(
    c1: Matrix, c2: Matrix, t1: int | Fraction, t2: int | Fraction
) -> Fraction:
    """Il limite t₁ t₂ di `Universe.ProductOptimum.product_upper`, per due
    razionali sui due tagli o sopra; altrimenti solleva `ValueError`."""
    if not (above(c1, t1) and above(c2, t2)):
        raise ValueError("servono due razionali sui tagli o sopra")
    return Fraction(t1) * Fraction(t2)


def polar_matrix(block: Matrix) -> tuple[Fraction, Matrix] | None:
    """Per un blocco due per due con D = δ² e δ > 0 razionale, il valore
    t = F + 2δ e la matrice W = C + (det C / δ) adj(C)†, con W†W = t e
    tr(C W†) = t. `None` se D non è un quadrato razionale positivo.

    `Universe.ProductOptimum.halvedPolar` è il caso del blocco `halved`.
    """
    check_matrix(block, 2)
    delta = rational_sqrt(det_sq(block))
    if delta is None or delta == 0:
        return None
    det = block[0][0] * block[1][1] - block[0][1] * block[1][0]
    phase = det * g(1 / delta)
    cofactor: Matrix = (
        (block[1][1].conj(), ZERO - block[1][0].conj()),
        (ZERO - block[0][1].conj(), block[0][0].conj()),
    )
    w = tuple(
        tuple(block[r][c] + phase * cofactor[r][c] for c in range(2)) for r in range(2)
    )
    return frob(block) + 2 * delta, w


def _inverse(c: Gauss) -> Gauss:
    return c.conj() * g(1 / norm_sq(c))


def pair_gate(c1: Matrix, c2: Matrix) -> Matrix | None:
    """Una porta razionale sulla coppia che raggiunge t₁ t₂, se i due
    estremi superiori sono razionali e il loro prodotto è somma di due
    quadrati razionali: (W₁ ⊗ W₂)/c con |c|² = t₁ t₂.

    Basta il prodotto: i singoli tᵢ possono non essere somme di due
    quadrati, e allora nessuna porta razionale locale li raggiunge.
    `Universe.ProductOptimum.halved_pair` è l'esempio.
    """
    first, second = polar_matrix(c1), polar_matrix(c2)
    if first is None or second is None:
        return None
    c = two_squares(first[0] * second[0])
    if c is None:
        return None
    scale = _inverse(c)
    return tuple(tuple(scale * z for z in row) for row in kron(first[1], second[1]))
