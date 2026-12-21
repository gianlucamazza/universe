"""Each CNOT snapshot must show one complete reduced state and its own purity."""

import xml.etree.ElementTree as ET
from fractions import Fraction as F
from pathlib import Path

from universe.observer import cnot, purity, reduced
from universe.ontology import State, tensor_state
from universe.ring import Ring, g


def test_cnot_snapshots():
    root = Path(__file__).resolve().parents[1]
    svg = ET.parse(root / "papers/figures/decoerenza.svg")
    ring = Ring(())
    psi = State((ring.constant(g(F(3, 5))), ring.constant(g(0, -F(4, 5)))))
    before = tensor_state(psi, State((ring.one(), ring.zero())))
    after = cnot(ring).apply(before)

    for name, state, factor in [
        ("before", before, 0),
        ("after", after, 0),
        ("app", after, 1),
    ]:
        panel = svg.find(f"{{*}}g[@class='{name}']")
        assert panel is not None
        rho = reduced(state, factor, 2, 2)
        cells = [
            el for el in panel.findall("{*}text") if "val" in el.get("class").split()
        ]
        assert len({(el.get("x"), el.get("y")) for el in cells}) == 4
        assert [el.text.replace("−", "-") for el in cells] == [
            str(entry).replace("−", "-") for row in rho.rows for entry in row
        ]
        if factor == 0:
            assert f"purity {purity(rho)}" in [
                el.text.split(" < ")[0] for el in panel.findall("{*}text")
            ]
