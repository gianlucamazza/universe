"""Offline publication checks. Hosted Linux runners also have Chrome."""

import re
import shutil
import subprocess
from pathlib import Path

import pytest

PAPERS = Path(__file__).resolve().parents[1] / "papers"
PAGE = (PAPERS / "index.html").read_text()


def test_publication_links():
    links = re.findall(r'href="([^"]+)"', PAGE)
    local = [url for url in links if not url.startswith("https://")]
    assert len({url for url in local if url.endswith(".pdf")}) == 8
    for url in local:
        target = (PAPERS / url).resolve()
        assert target.is_relative_to(PAPERS) and target.is_file()
        if target.suffix == ".pdf":
            assert target.read_bytes().startswith(b"%PDF-")


@pytest.mark.parametrize("width", [360, 768, 1280])
def test_reading_width(width, tmp_path):
    chrome = shutil.which("google-chrome")
    if not chrome:
        pytest.skip("Google Chrome unavailable")
    page = tmp_path / "layout.html"
    page.write_text(
        PAGE
        + """<script>
        const w = document.documentElement.scrollWidth;
        if (w <= innerWidth && document.querySelectorAll('article').length === 4)
          document.body.dataset.layout = 'fits';
        </script>"""
    )
    result = subprocess.run(
        [
            chrome,
            "--headless",
            "--disable-gpu",
            "--disable-background-networking",
            f"--user-data-dir={tmp_path / 'profile'}",
            f"--window-size={width},920",
            "--dump-dom",
            page.as_uri(),
        ],
        capture_output=True,
        text=True,
        timeout=45,
        check=True,
    )
    assert 'data-layout="fits"' in result.stdout
