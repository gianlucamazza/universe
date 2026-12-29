from __future__ import annotations

from universe.ontology import Operator


def _certified(operator: Operator) -> bool:
    return all(entry.certification() is None for row in operator.rows for entry in row)


def _power(operator: Operator, n: int) -> Operator:
    result = Operator.eye(operator.ring, operator.n)
    for _ in range(n):
        result = operator.matmul(result)
    return result


def _free_zero(operator: Operator) -> bool:
    """Ogni entrata ha origine nulla, prima di `reduce`."""
    return all(entry.origin.is_zero() for row in operator.rows for entry in row)


def _first_certificate(operator: Operator) -> str | None:
    for i, row in enumerate(operator.rows):
        for j, entry in enumerate(row):
            reason = entry.certification()
            if reason is not None:
                return f"({i},{j}): {reason}"
    return None
