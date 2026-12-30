"""Keep the teaching examples tied to the exact Python/Lean bridge."""

import re
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GUIDE = ROOT / "papers/guida.md"
NOTE = GUIDE.with_name("universe-2.md")


def test_guide_links_and_declarations():
    text = GUIDE.read_text()
    for link in re.findall(r"\]\(([^)]+)\)", text):
        path, _, anchor = link.partition("#")
        target = GUIDE.parent / path
        assert target.is_file(), link
        if anchor:
            headings = re.findall(r"^#+ (.+)$", target.read_text(), re.M)
            assert anchor in {
                re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings
            }, link

    for module, name in {
        "Universe/Recoverability": "levels",
        "Universe/RecordSeparation": "separation",
        "Universe/DecoderRobustness": "decoder_samples",
        "Universe/TwoStageGain": "two_stage_risk",
        "Universe/VisibilityOptimum": "criterion",
        "descent/Descent/Root": "root_mem",
        "descent/Descent/Criterion": "maximum_iff",
    }.items():
        assert f"../{module}.lean" in text
        source = (ROOT / f"{module}.lean").read_text()
        assert re.search(rf"^theorem {name}\b", source, re.M), module


def test_examples_match_shared_points():
    text = GUIDE.read_text()
    rows = (ROOT / "points.txt").read_text().splitlines()
    points = {k: (Fraction(x), Fraction(y)) for k, x, y in map(str.split, rows)}
    e = Fraction(9, 25)
    assert str(4 * e * (1 - e)) in text
    for key, value in {
        "copied.purity": e**2 + (1 - e) ** 2,
        "research.joint.least": min(4 * e**2, e * (1 - 2 * e)),
        "research.obstructed.value": Fraction(3, 4) - Fraction(1, 324),
    }.items():
        assert points[key] == (value, 0)
        assert str(value) in text


def test_release_table():
    rows = re.findall(
        r"^\| (v2\.0\.0-rc\.\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|",
        NOTE.read_text(),
        re.M,
    )
    assert rows[:4] == [
        ("v2.0.0-rc.2", "98", "135"),
        ("v2.0.0-rc.3", "113", "177"),
        ("v2.0.0-rc.4", "113", "177"),
        ("v2.0.0-rc.5", "137", "201"),
    ]
