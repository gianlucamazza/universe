from __future__ import annotations

from dataclasses import dataclass

from universe.certificate.operators import _first_certificate
from universe.ontology import Operator
from universe.ring import Poly


@dataclass(frozen=True)
class Theorem:
    section: str
    name: str
    holds: bool
    detail: str = ""


class Checks(list[Theorem]):
    """Collect ordered certificate lines, including diagnostics on failure."""

    def add(self, section: str, name: str, holds: bool, detail: str = "") -> None:
        self.append(Theorem(section, name, holds, detail))

    def poly_zero(self, section: str, name: str, poly: Poly, detail: str = "") -> None:
        reason = poly.certification()
        self.add(section, name, reason is None, detail if reason is None else reason)

    def op_zero(
        self, section: str, name: str, operator: Operator, detail: str = ""
    ) -> None:
        reason = _first_certificate(operator)
        self.add(section, name, reason is None, detail if reason is None else reason)
