import re
from pathlib import Path


def test_spectral_review_revisions():
    packet = Path(__file__).parents[1] / "audits/spectral-review"
    text = (packet / "README.md").read_text()
    heads = re.findall(
        r"\[([a-f0-9]{40})\]\(https://github.com/gianlucamazza/universe/blob/([a-f0-9]{40})/",
        text,
    )
    assert len(heads) == len(set(heads)) == 4
    assert all(public == target for public, target in heads)
    assert "Unsent drafts" in text
    assert "Descent.Spectral.top_iff" in (packet / "Statements.lean").read_text()
