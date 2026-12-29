from html.parser import HTMLParser
from pathlib import Path


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.targets = []

    def handle_starttag(self, tag, attrs):
        for name, value in attrs:
            if name in ("href", "src") and value and not value.startswith("https://"):
                self.targets.append(value)


def test_local_navigation():
    root = Path(__file__).parents[1] / "docs"
    pages = [root / "index.html", root / "inizia.html", root / "explorer/index.html"]
    for path in pages:
        parser = Links()
        parser.feed(path.read_text())
        for url in parser.targets:
            assert (path.parent / url).is_file()
        if path == pages[0]:
            assert set(parser.targets) == {"inizia.html", "explorer/index.html"}
