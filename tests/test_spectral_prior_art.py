from collections import Counter
from itertools import combinations
from pathlib import Path


def test_extremal_resolvent_can_have_other_collisions():
    sums = Counter(map(sum, combinations([1, 2, 3, 4], 2)))
    assert sums[5] == 2 and sums[max(sums)] == 1 and max(sums) == 7
    text = (Path(__file__).parents[1] / "researches/spectral-prior-art.md").read_text()
    assert "5 twice" in text and "sum 7" in text
