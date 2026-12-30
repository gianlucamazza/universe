"""Labels reworded after v2.0.0-rc.5. The RC fixtures keep the published text."""

from pathlib import Path

_TABLE = Path(__file__).parent / "data/label-corrections-rc5.tsv"
CORRECTIONS = dict(
    line.split("\t") for line in _TABLE.read_text(encoding="utf-8").splitlines()
)


def corrected(text: str) -> str:
    """Apply the wording corrections to a published certificate or CLI output."""
    for old, new in CORRECTIONS.items():
        text = text.replace(old, new)
    return text
