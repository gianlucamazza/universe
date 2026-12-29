from __future__ import annotations

from fractions import Fraction

from universe.certificate.model import Theorem
from universe.ring import Gauss
from universe.worlds.qubit import QubitUniverse

ANALYTIC_PREMISE = (
    "Universe.Qubit.expCoeff_hamiltonian: H² = I nel quoziente, quindi "
    "il coefficiente di φⁿ/n! in exp(−iφ H) è quello di cos φ · I + (−i sin φ) · H. "
    "U = c I − i s H è la forma chiusa di quel collasso."
)


def render(theorems: list[Theorem], world: QubitUniverse) -> str:
    evolved = world.evolve(world.ground())
    alpha, beta = evolved.amplitudes
    lines = [
        "Universo — primo mondo, il qubit",
        "X = ℂ²    Φ = cos φ · I − i sin φ · (n·σ)    φ = ωt/2",
        "Vincoli del quoziente:  c² + s² = 1,   nx² + ny² + nz² = 1",
        f"Φ|0⟩ = ({alpha}, {beta})",
        "",
    ]
    section = ""
    passed = 0
    for theorem in theorems:
        if theorem.section != section:
            section = theorem.section
            lines.append(section)
        mark = "dimostrato" if theorem.holds else "FALLITO"
        lines.append(f"  [{mark}] {theorem.name}")
        if theorem.detail:
            for detail in theorem.detail.splitlines():
                lines.append(f"             {detail}")
        if theorem.holds:
            passed += 1
    lines.append("")
    lines.append(f"{passed}/{len(theorems)} righe dimostrate.")
    lines.append("")
    lines.append("Collasso della serie, teorema Universe.Qubit.expCoeff_hamiltonian")
    lines.append(f"  {ANALYTIC_PREMISE}")
    lines.append(
        "Se a³ = a, i coefficienti sono quelli di (1 − a²) + cos φ · a² − i sin φ · a"
    )
    lines.append("  (Universe.Series.expCoeff_idem).")
    return "\n".join(lines)


def _format_fraction(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def _format_matrix(matrix: list[list[Gauss]]) -> str:
    rendered = [[_format_gauss(entry) for entry in row] for row in matrix]
    return "\n".join("[" + "   ".join(row) + "]" for row in rendered)


def _format_gauss(value: Gauss) -> str:
    if value.im == 0:
        return str(value.re)
    if value.re == 0:
        if value.im == 1:
            return "i"
        if value.im == -1:
            return "−i"
        return f"{value.im} i"
    sign = "+" if value.im > 0 else "−"
    imag = abs(value.im)
    imag_s = "i" if imag == 1 else f"{imag} i"
    return f"{value.re}{sign}{imag_s}"
