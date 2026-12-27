"""Exact RC4 examples. The certificate and the shared table use the same calls."""

from fractions import Fraction as F

from universe import (
    certificate_cut,
    channel_optimum,
    correlated_records,
    direction_risk,
    effects_dimension,
    four_squares,
    mixed_cut,
    observer_information,
    parity_readers,
    redundancy_squares,
)
from universe import collective_joint as cj
from universe import collective_measurements as cm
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
    "bell": ("2.0: trasposta parziale sul singoletto", F("-1")),
    "flip": ("2.0: inversione comune di tre registri", F("16/25")),
    "channel": ("2.0: norma di Frobenius al quadrato dopo halved", F("1/2")),
    "risk": ("2.0: rischio direzionale a scala 1/2", F("61/100")),
}
