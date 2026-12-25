"""Measured size of the explicit witnesses. A measurement, not a theorem."""

from fractions import Fraction as F

import pytest

from universe.ring import g
from universe.witness_size import bits, bracket, certificate_bits, gate_bits

ATTAINED = ((g(F(12, 25)), g()), (g(), g(0, F(12, 25))))
IRRATIONAL = ((g(F(1, 6), F(-1, 6)), g()), (g(), g(F(2, 3))))
OBSTRUCTED = ((g(F(1, 4), F(1, 4)), g(F(-1, 4))), (g(F(1, 4)), g(F(1, 4), F(-1, 4))))
RANK_ONE = ((g(1, 1), g(1)), (g(), g()))

# digits -> (gate bits, certificate bits), as measured with these formulas.
MEASURED = {
    "attained": (
        ATTAINED,
        {10: (679, 155), 20: (1277, 288), 40: (2473, 554), 80: (4865, 1085)},
    ),
    "irrational": (
        IRRATIONAL,
        {10: (701, 157), 20: (1303, 280), 40: (2486, 550), 80: (4887, 1074)},
    ),
    "obstructed": (
        OBSTRUCTED,
        {10: (75, 145), 20: (133, 277), 40: (274, 543), 80: (540, 1075)},
    ),
    "rank one": (
        RANK_ONE,
        {10: (76, 137), 20: (142, 269), 40: (269, 535), 80: (542, 1067)},
    ),
}


def test_bits():
    assert bits(F(0)) == 1 and bits(F(-8, 3)) == 4 and bits(F(1, 1024)) == 11


@pytest.mark.parametrize("name", sorted(MEASURED))
def test_recorded_measurement(name):
    m, table = MEASURED[name]
    for digits, expected in table.items():
        lo, hi = bracket(m, digits)
        assert hi - lo == F(3, 10**digits)
        assert (gate_bits(m, digits), certificate_bits(m, digits)) == expected


@pytest.mark.parametrize("name", sorted(MEASURED))
def test_growth_is_linear_on_the_measured_range(name):
    # Observed envelope on 1..120 digits; no bound of this kind is proved.
    m, _ = MEASURED[name]
    for digits in (1, 3, 7, 15, 30, 60, 120):
        assert gate_bits(m, digits) <= 61 * digits + 260
        assert 12 * digits <= certificate_bits(m, digits) <= 14 * digits + 60


def test_validation():
    for bad in (-1, 1.5, True):
        with pytest.raises(ValueError):
            bracket(ATTAINED, bad)
