from __future__ import annotations

from fractions import Fraction

from universe.angle import (
    addition_scan,
    born_scan,
    circle_at_one,
    circle_scan,
    group_scan,
    remainder_small_scan,
)
from universe.certificate.model import Checks


def time_checks(rows: Checks) -> None:
    holds, detail = addition_scan()
    cited = "Universe.Angle.angle_add_cos, Universe.Angle.angle_add_sin"
    rows.add(
        "Tempo",
        "la legge di addizione di coseno e seno, a ogni grado",
        holds,
        f"{detail}\n{cited}" if holds else detail,
    )
    holds, detail = circle_scan()
    cited = (
        "Universe.Angle.circle_tail, Universe.Angle.circle_bound, "
        "Universe.Angle.exp_add"
    )
    rows.add(
        "Tempo",
        "per N ≤ 12, C_N² + S_N² − 1 è la coda e |scarto| ≤ resto",
        holds,
        f"{detail}\n{cited}" if holds else detail,
    )
    cosine_8, sine_8, gap_8, bound_8 = circle_at_one()
    example_ok = (
        cosine_8 == Fraction(4357, 8064)
        and sine_8 == Fraction(4241, 5040)
        and gap_8 == Fraction(-6991, 1625702400)
        and bound_8 == Fraction(373426, 212837625)
        and abs(gap_8) <= bound_8
    )
    rows.add(
        "Tempo",
        "a φ = 1, N = 8: C = 4357/8064, S = 4241/5040, "
        "scarto = −6991/1625702400, resto = 373426/212837625",
        example_ok,
        "Universe.Angle.circle_eight" if example_ok else "il punto non torna",
    )
    holds, detail = group_scan()
    cited = (
        "Universe.Angle.group_cos_tail, Universe.Angle.group_sin_tail, "
        "Universe.Angle.group_bound_cos, Universe.Angle.group_bound_sin, "
        "Universe.Angle.group_half"
    )
    rows.add(
        "Tempo",
        "per N ≤ 12, lo scarto della legge di gruppo sta sotto "
        "la coda di exp(|x| + |y|)",
        holds,
        f"{detail}\n{cited}" if holds else detail,
    )
    holds, detail = remainder_small_scan()
    cited = "Universe.Angle.remainder_small, Universe.Angle.remainder_half"
    rows.add(
        "Tempo",
        "se 2|x| ≤ (N + 2) / 2, il resto sta sotto il doppio del primo termine",
        holds,
        f"{detail}\n{cited}" if holds else detail,
    )
    holds, detail = born_scan()
    cited = (
        "Universe.Angle.angle_born, Universe.Angle.angle_half, "
        "Universe.Evaluation.born_axis_x, Universe.Evaluation.eval_bracket_axis_x, "
        "Universe.Evaluation.eval_columnBorn, Universe.Angle.circle_bound"
    )
    rows.add(
        "Tempo",
        "lungo e_x, i pesi di U|0⟩ in (C_N(φ), S_N(φ)) sono C_N² e S_N², "
        "entro il resto da 1",
        holds,
        f"{detail}\n{cited}" if holds else detail,
    )
