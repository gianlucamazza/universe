from fractions import Fraction as F
from pathlib import Path

from universe.attainment import Status, classify
from universe.ring import g


def test_reading_examples():
    page = (Path(__file__).parents[1] / "docs/inizia.html").read_text()
    for a, b, d in [(1, 0, 1), (1, 2, 3), (7, 6, 11)]:
        x, y = F(a, d), F(b, d)
        assert x * x + 2 * y * y == 1
        score = (x + 2 * y) ** 2
        assert f'">{score}<' in page
        assert 3 - score == 2 * (x - y) ** 2
    # The classifier expects C transposed.
    result = classify(((g(1), g(1, 1)), (g(), g())))
    assert result.value == 3 and result.status is Status.SUPREMUM_ONLY
