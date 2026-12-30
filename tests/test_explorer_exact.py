"""Cross-check browser arithmetic and the unitary with integer identities."""

import json
import shutil
import subprocess
from itertools import product
from pathlib import Path

import pytest

from universe.attainment import Status, classify
from universe.ring import g

ENGINE = Path(__file__).parents[1] / "docs/explorer/exact.js"


def check(m, den, c, score):
    a, b, d, e = m
    assert a * a.conjugate() + b * b.conjugate() == den**2
    assert d * d.conjugate() + e * e.conjugate() == den**2
    assert a * d.conjugate() + b * e.conjugate() == 0
    z = a * c[0] + b * c[2] + d * c[1] + e * c[3]
    assert z * z.conjugate() == score * den**2


@pytest.mark.skipif(not shutil.which("node"), reason="requires Node")
def test_browser_matches_exact_classifier():
    entries = [0, 1, -1, 1j, -1j, 1 + 1j]
    cases = list(product(entries, repeat=4)) + [(9 + 9j, -9 - 9j, 8 - 7j, 2j)]
    inputs = [[int(u) for z in row for u in (z.real, z.imag)] for row in cases]
    script = """const {solve,approach}=require(process.argv[1]);
    const v=JSON.parse(require('fs').readFileSync(0,'utf8'));
    console.log(JSON.stringify(v.map(x=>[solve(x,7),approach(x,7)])))"""
    result = json.loads(
        subprocess.check_output(
            ["node", "-e", script, str(ENGINE)], input=json.dumps(inputs), text=True
        )
    )
    for row, (m, steps) in zip(cases, result, strict=True):
        a, b, c, d = [g(int(z.real), int(z.imag)) for z in row]
        ref = classify(((a, c), (b, d)))
        assert m["s"] == 49
        assert m["t"] == ref.value
        assert ref.status != Status.UNDETERMINED
        assert (m["kind"] == "exact") == (ref.status == Status.EXACT_ATTAINABLE)
        if m["kind"] == "exact":
            check([complex(*z) for z in m["matrix"]], m["den"], row, m["t"])
        last = 0
        for step in steps:
            x, y, z, w = step["q"]
            den = step["den"]
            assert x * x + y * y + z * z + w * w == den**2
            score = (
                complex(x, y) * row[0]
                + complex(z, w) * row[2]
                + complex(-z, w) * row[1]
                + complex(x, -y) * row[3]
            )
            assert step["val"] == pytest.approx(abs(score) ** 2 / (den * 7) ** 2)
            assert last <= step["val"] <= m["limit"] + 1e-10
            last = step["val"]
