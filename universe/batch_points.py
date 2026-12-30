"""Exact examples of the RC4 modules and of the ten modules added after RC4.

The certificate and the shared table use the same calls.
"""

from fractions import Fraction as F

from universe import (
    certificate_cut,
    channel_optimum,
    choi_kraus,
    correlated_records,
    diagonal_words,
    direction_risk,
    effects_dimension,
    even_readers,
    four_squares,
    mixed_cut,
    observer_information,
    parity_readers,
    product_optimum,
    rank_one,
    redundancy_squares,
    spectral_cut,
    two_stage_gain,
    witness_bound,
)
from universe import collective_harmonic as ch
from universe import collective_joint as cj
from universe import collective_measurements as cm
from universe import collective_separation as cs
from universe import collective_tightness as ct
from universe import complete_positivity as cp
from universe import kraus_channels as kc
from universe.ring import g, norm_sq

LEAD = ((g(), g()), (g(), g(-1)))
CUT = ((g(F(1, 6), F(-1, 6)), g()), (g(), g(F(2, 3))))


def batch_points() -> dict[str, F]:
    return {
        "minor": LEAD[1][1].re,
        "shrink": F(int(effects_dimension.is_psd(LEAD))),
        "parity": observer_information.information(
            parity_readers.parity_table(5, F(9, 25), F(1, 100))
        ),
        "redundancy": F(
            redundancy_squares.redundancy_sq([2, 2, 1], F(2), F(1), F(1, 3))
        ),
        "mixed": mixed_cut.tv((F(1), F(1), F(0)), (F(0), F(1), F(1))) / 2,
        "four": sum((x * x for x in four_squares.rational_four_squares(F(3, 4))), F()),
        "scale": certificate_cut.scale(CUT, F(79, 500)),
        "fidelity": ct.certified_fidelity(g(F(3, 5)), g(), F(5, 4)),
        "majority": cj.rule_gain(F(3, 5), F(-3, 5), cj.majority_rule, 5),
        "overlap": cm.trace_product(cm.projector(cj.TWIN), cm.projector((g(1),) * 4)),
        "bell": kc.form(cp.SINGLET, cp.ampliate(cp.transpose, cp.BELL, 2, 2)).re,
        "flip": norm_sq(sum(correlated_records.ends(3, F(2, 5)), g())),
        "channel": channel_optimum.frob(
            kc.apply(channel_optimum.HALVED, kc.outer(kc.KET0, kc.KET1))
        ),
        "risk": direction_risk.risk(g(F(3, 5)), g(1), g(1), F(1, 2)),
        **_after_rc4(),
    }


def _after_rc4() -> dict[str, F]:
    halved = kc.apply(channel_optimum.HALVED, kc.outer(kc.KET0, kc.KET1))
    pair = product_optimum.pair_gate(halved, halved)
    diagonal = diagonal_words.maximum((g(1), g(0, 1), g(2)))
    if pair is None or diagonal is None:
        raise ArithmeticError("expected a rational gate")
    least = even_readers.floor(4, F(1, 100))
    return {
        "even": parity_readers.reader_errors(
            even_readers.even_table(4, least, F(1, 100))
        )[0],
        "spectral": spectral_cut.gain(
            spectral_cut.RHO,
            spectral_cut.TAU,
            spectral_cut.accept(spectral_cut.AXES, 3),
        ),
        "witness": F(
            witness_bound.certificate_bound(*witness_bound.integer_form(CUT), 1)
        ),
        "diagonal": diagonal.value,
        "rank": rank_one.value(rank_one.outer((g(1), g(), g()), (g(F(1, 2)),) * 3)),
        "separation": cs.gain(cs.JOINT_A, cs.JOINT_B, cs.joint_effect())
        - cs.majority_value(F(1, 2)),
        "harmonic": ch.harmonic_infidelity(g(F(3, 5)), g()),
        "choi": cp.choi(lambda m: kc.apply(choi_kraus.THIRD, m), 2)[0][0].re,
        "product": product_optimum.value(pair, kc.kron(halved, halved)),
        "gain": two_stage_gain.enumerated_risk(
            F(3, 5), g(1), two_stage_gain.largest(F(1, 2)), 2, 1
        ),
    }


CLAIMS = {
    "minor": ("2.0: minore negativo con minori iniziali non negativi", F("-1")),
    "shrink": ("2.0: riduzione PSD respinge diag(0,−1)", F("0")),
    "parity": ("2.0: informazione di parità con cinque lettori", F("2401/2500")),
    "redundancy": ("2.0: tre blocchi alla soglia 1/3", F("3")),
    "mixed": ("2.0: distanza di due miscele diagonali normalizzate", F("1/2")),
    "four": ("2.0: massa 3/4 con quattro quadrati", F("3/4")),
    "scale": ("2.0: scala del certificato a 79/500", F("2605271/20250000")),
    "fidelity": ("2.0: fedeltà certificata a 5/4", F("9/10")),
    "majority": ("2.0: voto di maggioranza su cinque copie", F("2763/3125")),
    "overlap": ("2.0: probabilità di ++ nello stato correlato", F("4/5")),
    "bell": (
        "2.0: trasposta parziale dello stato di Bell, forma −1 sul singoletto",
        F("-1"),
    ),
    "flip": ("2.0: inversione comune di tre registri", F("16/25")),
    "channel": ("2.0: norma di Frobenius al quadrato dopo halved", F("1/2")),
    "risk": ("2.0: rischio direzionale a scala 1/2", F("61/100")),
    "even": ("2.0: errore individuale minimo di quattro lettori pari", F("53/400")),
    "spectral": ("2.0: massimo razionale del taglio spettrale", F("2")),
    "witness": ("2.0: limite dei numeri del certificato piccolo", F("45453312")),
    "diagonal": ("2.0: massimo di diag(1, i, 2)", F("16")),
    "rank": ("2.0: rango uno di valore 3/4 senza porta massima", F("3/4")),
    "separation": ("2.0: scarto fra ottimo locale ed effetto congiunto", F("9/872")),
    "harmonic": ("2.0: infedeltà armonica a 3/5", F("9/82")),
    "choi": ("2.0: elemento di Choi del canale third", F("1/3")),
    "product": (
        "2.0: due canali halved, 9/16 raggiunto ma non da prodotti razionali",
        F("9/16"),
    ),
    "gain": ("2.0: rischio a due stadi con la regola largest", F("321/125")),
}

#: The keys added after RC4, in the order of the certificate.
AFTER_RC4 = tuple(CLAIMS)[14:]
