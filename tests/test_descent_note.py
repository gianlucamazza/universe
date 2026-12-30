from itertools import product
from pathlib import Path


def test_opening_matrix():
    note = (Path(__file__).parents[1] / "papers/positive-descent/main.md").read_text()
    assert "(5,3) and (3,2)" in note
    a = ((2, 1), (1, 1))
    assert [
        sum(a[i][k] * a[k][j] for k in range(2)) for i, j in product(range(2), repeat=2)
    ] == [5, 3, 3, 2]
    assert (a[0][0] + a[1][1]) ** 2 - 4 * (a[0][0] * a[1][1] - a[0][1] ** 2) == 5
