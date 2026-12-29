from __future__ import annotations

from universe.certificate.model import Theorem


def batch_theorems() -> list[Theorem]:
    from universe import batch_points as batch

    try:
        values = batch.batch_points()
    except (ValueError, ArithmeticError) as reason:
        return [
            Theorem("Ricerca 2.0", label, False, str(reason))
            for label, _ in batch.CLAIMS.values()
        ]
    return [
        Theorem("Ricerca 2.0", label, values.get(key) == target)
        for key, (label, target) in batch.CLAIMS.items()
    ]
