"""Recompute the rational examples printed in the SVGs from the kernel."""

import xml.etree.ElementTree as ET
from fractions import Fraction as F
from itertools import product
from pathlib import Path

from universe.angle import circle_gap, remainder
from universe.effects import diagonal_weight
from universe.interaction import controlled
from universe.observer import purity, reduced
from universe.ontology import Operator, State, tensor_state
from universe.qubits import fanout
from universe.readers import affinity
from universe.records import record_coherence
from universe.recovery import undo_records
from universe.ring import Ring, g

FIGURES = Path(__file__).resolve().parents[1] / "papers" / "figures"
ring = Ring(())
c = ring.constant(g(F(3, 5)))
v = ring.constant(g(0, -F(4, 5)))
psi = State((c, v))


def figure(name):
    return ET.parse(FIGURES / f"{name}.svg").getroot()


def labels(group, css_class=None):
    return [
        el.text.replace("−", "-")
        for el in group.findall(".//{*}text")
        if css_class is None or css_class in el.get("class", "").split()
    ]


def entries(matrix):
    return [str(value).replace("−", "-") for row in matrix.rows for value in row]


def test_angle_table_and_successive_bounds():
    svg = figure("angolo")
    table = svg.find("{*}g[@class='num']")
    expected = []
    for n in range(3, 9):
        expected.extend([str(n), str(circle_gap(n, F(1))), str(remainder(n, F(1)))])
    assert labels(table) == expected
    phi = F(3, 4)
    ratio = remainder(2, phi) / remainder(1, phi)
    assert ratio > F(1, 2)
    assert f"r₂/r₁ = {ratio}" in " ".join(labels(svg))


def test_reduced_state_and_probe_weights():
    svg = figure("ridotto")
    zero, one = ring.zero(), ring.one()
    identity = Operator.eye(ring, 2)
    u = Operator.from_rows([[c, v], [v, c]])
    projection = Operator.from_rows([[one, zero], [zero, zero]])
    pair = controlled(u).apply(tensor_state(psi, State((one, zero))))
    for group, gate in zip(svg.findall("{*}g"), [identity, u, projection], strict=True):
        state = identity.tensor(gate).apply(pair)
        system, probe = (reduced(state, k, 2, 2) for k in (0, 1))
        numbers = labels(group, "num")
        assert numbers[:4] == entries(system)
        assert " ".join(numbers[4:]).split(", ") == entries(probe)[::3]
        if gate == projection:
            trace = system.rows[0][0] + system.rows[1][1]
            assert f"trace {trace}" in " ".join(labels(svg))


def test_partial_probes():
    svg = figure("sonde")
    for n in range(6):
        coherence = record_coherence(psi, [psi] * n).evaluate({})
        assert coherence.re == 0
        assert labels(svg, f"l{n}") == [str(abs(coherence.im))]


def test_all_recovery_masks():
    joint = fanout(psi, 4)
    masks = []
    for group in figure("accesso").findall("{*}g"):
        mask = tuple(
            cell.get("class") == "on"
            for cell in group.findall("{*}rect")
            if cell.get("class") in ("on", "off")
        )
        if not mask:
            continue
        masks.append(mask)
        rho = reduced(undo_records(joint, mask), 0, 2, 8)
        assert labels(group, "num") == entries(rho)
        assert f"purity {purity(rho)}" in [s.split(":")[0] for s in labels(group)]
    assert sorted(masks) == list(product([False, True], repeat=3))


def test_effect_levels_and_marked_point():
    svg = figure("effetti")
    square = svg.find("{*}rect[@class='square']")

    def coordinates(x, y):
        return (
            (F(x) - F(square.get("x"))) / F(square.get("width")),
            1 - (F(y) - F(square.get("y"))) / F(square.get("height")),
        )

    p = F(9, 25)
    point = svg.find("{*}circle")
    x, y = coordinates(point.get("cx"), point.get("cy"))
    assert (x, y) == (F(1, 2), F(1, 4))
    assert f"= {diagonal_weight(p, x, y)}" in " ".join(labels(svg))
    lines = svg.findall("{*}line[@class='level']")
    levels = labels(svg.find("{*}g[@class='tiny accent']"))
    assert len(lines) == 4
    for line, level in zip(lines, levels, strict=True):
        for end in ("1", "2"):
            x, y = coordinates(line.get("x" + end), line.get("y" + end))
            # The drawing rounds coordinates to a tenth of a pixel.
            assert abs(diagonal_weight(p, x, y) - F(level)) <= F(1, 6000)


def test_correlated_readers_bounds_and_trial_factors():
    svg = figure("lettori")
    e = F(9, 25)

    def table(a, b):
        # a, b: probability that both readers are wrong in branch 0 and in branch 1.
        return {
            "00": (1 - 2 * e + a, b),
            "01": (e - a, e - b),
            "10": (e - a, e - b),
            "11": (a, 1 - 2 * e + b),
        }

    for key, both in (("copies", e), ("independent", e * e), ("never", F(0))):
        low, high = affinity(table(both, both))
        assert low == high
        assert labels(svg, key) == [str(low**2), str(1 / low**2)]
    # Different correlations in the two branches: the bound is irrational, its square is not.
    low, high = affinity(table(F(0), e))
    least = e * (1 - 2 * e)
    assert low**2 < least < high**2 and high - low <= F(4, 10**30)
    assert labels(svg, "split") == [str(least), str(1 / least)]
    assert F(576, 625) > F(331776, 390625) > F(324, 625) > least == F(63, 625)
