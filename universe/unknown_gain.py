"""Guadagno ignoto: che cosa dicono le quadrature senza calibrazione.

Le leggi degli esiti dipendono da guadagno e fase solo attraverso la coerenza
a = g z. Con n prove di X e n di Y la media complessa stima a senza conoscere
il guadagno. Le formule chiuse sono dimostrate in `Universe.UnknownGain`; qui
sono confrontate con l'enumerazione esatta delle leggi.
"""

from collections.abc import Sequence
from fractions import Fraction

from universe.ring import Gauss, g, norm_sq
from universe.sampling import Word, error_weight, law, score

Pair = tuple[Word, Word]


def quadrature(c: Gauss, a: Gauss) -> Fraction:
    """Media della quadratura di direzione c, con |c| = 1, sulla coerenza a."""
    if norm_sq(c) != 1 or norm_sq(a) > 1:
        raise ValueError("servono direzione unitaria e coerenza al più uno")
    return (c.conj() * a).re


def hidden(c: Gauss, a: Gauss, t: Fraction) -> Gauss:
    """Coerenza a + i t c: stessa media lungo c, modulo diverso."""
    return a + c * g(0, t)


def joint_law(a: Gauss, n: int) -> dict[Pair, Fraction]:
    """Legge di n prove di X e n prove di Y, tutte indipendenti."""
    if n <= 0:
        raise ValueError("serve almeno una prova per asse")
    x = law([quadrature(g(1), a)] * n)
    y = law([quadrature(g(0, 1), a)] * n)
    return {(u, v): p * q for u, p in x.items() for v, q in y.items()}


def amplitude(x: Word, y: Word) -> Gauss:
    """Media complessa delle due quadrature. Non usa il guadagno."""
    if not x or len(x) != len(y):
        raise ValueError("servono due campioni non vuoti di uguale taglia")
    return g(Fraction(score(x), len(x)), Fraction(score(y), len(y)))


def expected_amplitude(a: Gauss, n: int) -> Gauss:
    """Media della stima, per enumerazione."""
    table = joint_law(a, n)
    return g(
        sum((p * amplitude(x, y).re for (x, y), p in table.items()), Fraction()),
        sum((p * amplitude(x, y).im for (x, y), p in table.items()), Fraction()),
    )


def risk(a: Gauss, n: int) -> Fraction:
    """E|â − a|² = (2 − |a|²)/n, `Universe.UnknownGain.amplitude_risk`."""
    if norm_sq(a) > 1 or n <= 0:
        raise ValueError("servono coerenza al più uno e almeno una prova")
    return (2 - norm_sq(a)) / n


def enumerated_risk(a: Gauss, n: int) -> Fraction:
    """Lo stesso rischio, sommato sulla legge esatta."""
    return sum(
        (p * norm_sq(amplitude(x, y) - a) for (x, y), p in joint_law(a, n).items()),
        Fraction(),
    )


def second_moment(a: Gauss, n: int) -> Fraction:
    """E|â|² = |a|² + (2 − |a|²)/n, `Universe.UnknownGain.amplitude_second`."""
    return norm_sq(a) + risk(a, n)


def enumerated_second_moment(a: Gauss, n: int) -> Fraction:
    return sum(
        (p * norm_sq(amplitude(x, y)) for (x, y), p in joint_law(a, n).items()),
        Fraction(),
    )


def visibility(x: Word, y: Word) -> Fraction:
    """Stimatore corretto di |a|²: (n |â|² − 2)/(n − 1). Può essere negativo."""
    n = len(x)
    if n < 2:
        raise ValueError("servono almeno due prove per asse")
    return (n * norm_sq(amplitude(x, y)) - 2) / (n - 1)


def expected_visibility(a: Gauss, n: int) -> Fraction:
    """Media dello stimatore corretto, per enumerazione."""
    return sum(
        (p * visibility(x, y) for (x, y), p in joint_law(a, n).items()), Fraction()
    )


def decision_weight(a: Gauss, b: Gauss, directions: Sequence[Gauss]) -> Fraction:
    """Somma minima dei due errori fra le coerenze a e b, direzioni fissate."""
    p = law([quadrature(c, a) for c in directions])
    q = law([quadrature(c, b) for c in directions])
    return error_weight(p, q)
