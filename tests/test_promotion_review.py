"""Cross-check the 39 release-gate rows against the tagged RC2 to RC5 delta."""

from fractions import Fraction
from pathlib import Path

from rc5_labels import corrected

from universe.batch_points import CLAIMS
from universe.certificate.evidence import point_links
from universe.lean_map import LEAN

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "tests/data"


def _snapshot(version):
    lines = corrected((DATA / f"certificate-{version}.txt").read_text()).splitlines()
    points = {}
    for row in (DATA / f"points-{version}.txt").read_text().splitlines():
        key, real, imag = row.split()
        assert key not in points
        points[key] = Fraction(real), Fraction(imag)
    return lines, points


def _rows(text, header):
    table = text.split(header, 1)[1].split("\n\n", 1)[0]
    for line in table.splitlines()[2:]:
        assert line.startswith("|") and line.endswith("|")
        yield [cell.strip().strip("`") for cell in line[1:-1].split("|")]


def test_promotions_match_release_tables():
    gates = (ROOT / "plans/release-2.0-gates.md").read_text()
    tests = (ROOT / "tests/test_research_certificate.py").read_text()
    links = point_links()
    old, before = _snapshot("rc2")
    new, after = _snapshot("rc5")
    assert new[: len(old)] == old and before.items() <= after.items()
    labels, keys = [], []
    for module, name, refs, point, suffixes, test in _rows(gates, "| Module "):
        label = f"2.0: {name}"
        general = refs.split("`, `")
        assert all(ref.startswith(f"Universe.{module}.") for ref in general)
        assert LEAN[label] == (point, *general)
        assert f"def {test}(" in tests
        group = [f"research.{suffix}" for suffix in suffixes.split("`, `")]
        assert sorted(links[point]) == sorted(group)
        labels.append(label)
        keys.extend(group)
    assert (len(labels), len(keys)) == (15, 42)

    sections = gates.split("## Unreleased coverage of the ")[1:]
    assert len(sections) == 2
    for section, size in zip(sections, (14, 10), strict=True):
        rows = list(_rows(section, "| Suffix "))
        assert len(rows) == size
        for suffix, result, value in rows:
            point = f"Universe.BatchPoints.{suffix}_point"
            label, target = CLAIMS[suffix]
            general = [f"Universe.{name}" for name in result.split("`, `")]
            assert LEAN[label] == (point, *general)
            (key,) = links[point]
            assert after[key] == (Fraction(value), 0)
            assert target == Fraction(value)
            labels.append(label)
            keys.append(key)

    assert [f"Ricerca 2.0: {label}" for label in labels] == new[len(old) :]
    assert sorted(keys) == sorted(after.keys() - before.keys())
