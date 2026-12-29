from fractions import Fraction
from pathlib import Path

from universe.attainment import Status, classify
from universe.ring import g


def test_engineer_answer_key():
    guide = (Path(__file__).parents[1] / "plans/reading-study.md").read_text()
    h = Fraction(1, 2)
    result = classify(((g(h), g(h, h)), (g(), g())))
    assert result.status == Status.SUPREMUM_ONLY
    assert result.value == Fraction(3, 4)
    assert f"{result.value}, ancora irraggiungibile" in guide
