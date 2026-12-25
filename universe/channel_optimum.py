"""Il massimo del recupero dopo un canale qualunque su un registro.

Il blocco C = E(|u><v|) è una matrice due per due. Il guadagno della porta
U è tr(C U†) e V² il suo modulo quadro. L'estremo superiore su tutte le
porte isometriche razionali è il taglio F + 2√D, con F la somma dei moduli
quadri di C e D il modulo quadro del determinante. I teoremi sono in
`Universe.ChannelOptimum`, che li ricava da `Universe.RationalCut`.

Qui il valore di ogni porta è calcolato direttamente da tr(C U†). Le porte
ottime e quelle che superano una soglia vengono da
`universe.visibility_optimum` e `universe.visibility_rational_cut`, con il
ponte W = conj(U).
"""

from fractions import Fraction

from universe.kraus_channels import (
    IDENTITY,
    PAULI_X,
    Matrix,
    Term,
    check_matrix,
    gain,
    is_isometry,
)
from universe.ring import g, norm_sq
from universe.visibility_optimum import det_norm, frobenius, optimum, rational_sqrt
from universe.visibility_rational_cut import below as _below
from universe.visibility_rational_cut import threshold_gate

#: La porta di fase diag(1, i), `Universe.ChannelOptimum.phaseGate`.
PHASE_GATE: Matrix = ((g(1), g(0)), (g(0), g(0, 1)))
#: [[1, 1], [1, −1]], `Universe.ChannelOptimum.hadamard`.
HADAMARD: Matrix = ((g(1), g(1)), (g(1), g(-1)))
#: `Universe.ChannelOptimum.kicked`: ¼ ρ + ¼ SρS† + ½ XρX.
KICKED: list[Term] = [
    (Fraction(1, 4), IDENTITY),
    (Fraction(1, 4), PHASE_GATE),
    (Fraction(1, 2), PAULI_X),
]
#: `Universe.ChannelOptimum.halved`: ½ SρS† + ½ HρH, con il peso ¼ su [[1,1],[1,−1]].
HALVED: list[Term] = [(Fraction(1, 2), PHASE_GATE), (Fraction(1, 4), HADAMARD)]


def _block(c: Matrix) -> Matrix:
    check_matrix(c, 2)
    return c


def _conj(m: Matrix) -> Matrix:
    return tuple(tuple(z.conj() for z in row) for row in m)


def frob(c: Matrix) -> Fraction:
    """F, `Universe.ChannelOptimum.frob`."""
    return frobenius(_block(c))


def det_sq(c: Matrix) -> Fraction:
    """D, `Universe.ChannelOptimum.detSq`."""
    return det_norm(_block(c))


def value(gate: Matrix, c: Matrix) -> Fraction:
    """V² = |tr(C U†)|², `Universe.ChannelOptimum.value`.

    Chiede una porta isometrica.
    """
    _block(c)
    check_matrix(gate, 2)
    if not is_isometry(gate):
        raise ValueError("serve una porta isometrica")
    return norm_sq(gain(gate, c))


def within_cut(v: Fraction, c: Matrix) -> bool:
    """Il limite senza radici: V² ≤ F oppure (V² − F)² ≤ 4D."""
    f = frob(c)
    return v <= f or (v - f) ** 2 <= 4 * det_sq(c)


def below(c: Matrix, q: int | Fraction) -> bool:
    """q < F + 2√D, senza radici: `Universe.ChannelOptimum.Below`."""
    return _below(_block(c), q)


def beating_gate(c: Matrix, q: int | Fraction) -> Matrix | None:
    """Una porta isometrica razionale con V² > q, o `None` se q non sta
    sotto il taglio: `Universe.ChannelOptimum.gate_cut`."""
    w = threshold_gate(_block(c), q)
    return None if w is None else _conj(w)


def maximum(c: Matrix) -> tuple[Fraction, Matrix] | None:
    """Il massimo e una porta che lo raggiunge, se il criterio aritmetico
    vale; altrimenti `None`: `Universe.ChannelOptimum.gate_maximum_iff`.

    La ricerca dei due quadrati è esaustiva e costa la radice del prodotto
    di numeratore e denominatore di F + 2δ.
    """
    best = optimum(_block(c))
    if best is None:
        return None
    return best.value, _conj(best.gate)


def supremum_is_rational(c: Matrix) -> bool:
    """Vero se D è un quadrato razionale, cioè se F + 2√D è razionale."""
    return rational_sqrt(det_sq(c)) is not None
