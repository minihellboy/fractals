"""Generate offline book menus and the chapter search index from pages.json."""
from html import escape
import hashlib
from html.parser import HTMLParser
import json
from pathlib import Path
import re

SITE = Path(__file__).resolve().parents[1] / 'memory-lab'
def version(name):
    """A short hash of a shared file. It changes the address when the file changes, so no browser
    keeps an old copy of the menu styles or script."""
    return hashlib.sha256((SITE / name).read_bytes()).hexdigest()[:10]


HEAD = f'<script src="/theme.js?v={version("theme.js")}"></script>\n<link rel="stylesheet" href="/navigation.css?v={version("navigation.css")}">'
OLD_HEAD = re.compile(r'<script src="/theme\.js(?:\?v=\w+)?"></script>\n<link rel="stylesheet" href="/navigation\.css(?:\?v=\w+)?">')
HEADER = re.compile(r'<header class="(?:masthead|proof-nav)">.*?</header>|<!-- book header -->', re.S)


def catalogue():
    return json.loads((SITE / 'pages.json').read_text())


def routes(group):
    """The pages of a menu group, in order. A nested object is a subheading with its own pages."""
    for key, value in group.items():
        if isinstance(value, dict):
            yield from routes(value)
        else:
            yield key, value


def all_routes():
    return [route for group in catalogue().values() for route in routes(group)]


def menu_links(group, path):
    html = []
    for key, value in group.items():
        if isinstance(value, dict):
            html.append(f'<strong>{escape(key)}</strong>' + menu_links(value, path))
        else:
            current = ' aria-current="page"' if key == path else ''
            html.append(f'<a href="{escape(key)}"{current}>{escape(value)}</a>')
    return ''.join(html)


def with_navigation(page, path):
    title = dict(all_routes()).get(path, 'Overview')
    menus = []
    for group, entries in catalogue().items():
        here = ' class="menu here"' if path in dict(routes(entries)) else ' class="menu"'
        menus.append(f'<details{here}><summary>{escape(group)}</summary><div class="topics">{menu_links(entries, path)}</div></details>')
    previous = HEADER.search(page)
    if not previous:
        raise ValueError(f'Missing book header on {path}')
    progress = re.search(r'<nav class="progress".*?</nav>', previous[0], re.S)
    progress_line = "\n    " + progress[0] if progress else ""
    current = ' aria-current="page"' if path == '/' else ''
    header = f'''<header class="masthead">
    <a class="brand" href="/" aria-label="Self-similarity overview"{current}><svg viewBox="0 0 28 28" aria-hidden="true"><path d="M2 2h10v10H2zM16 2h10v10H16zM2 16h10v10H2zM16 16h4v4h-4zM22 16h4v4h-4zM22 22h4v4h-4z" fill="currentColor"/></svg><span>Self-similarity</span></a>
    <nav class="menus" aria-label="Book pages">{"".join(menus)}</nav>
    <span class="page-name">{escape(title)}</span>{progress_line}
    <label class="theme-choice" hidden><span class="sr-only">Color theme</span><select aria-label="Color theme"><option value="system">System</option><option value="light">Light</option><option value="dark">Dark</option></select></label>
  </header>'''
    page = page[:previous.start()] + header + page[previous.end():]
    if OLD_HEAD.search(page):
        page = OLD_HEAD.sub(lambda m: HEAD, page, count=1)
    else:
        page = page.replace('</head>', HEAD + '\n</head>', 1)
    return page


class Chapters(HTMLParser):
    def __init__(self):
        super().__init__()
        self.entries = []
        self.pending = None
        self.heading = None
        self.words = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag in ('section', 'article'):
            self.pending = (attrs.get('id'), attrs.get('data-short'))
        if tag in ('h2', 'h3') and (attrs.get('id') or self.pending):
            anchor, short = self.pending or (None, None)
            self.heading = (attrs.get('id') or anchor, short)
            self.pending = None
            self.words = []

    def handle_data(self, text):
        if self.heading:
            self.words.append(text)

    def handle_endtag(self, tag):
        if tag in ('h2', 'h3') and self.heading:
            anchor, short = self.heading
            title = ' '.join(''.join(self.words).split())
            title = re.sub(r'^\d+(?=[A-Z])', '', title)
            if anchor and title:
                self.entries.append((anchor, short or title, title))
            self.heading = None
        if tag in ('article', 'section'):
            self.pending = None


def main():
    index = []
    for path, label in [('/', 'Overview'), *all_routes()]:
        directory = SITE / path.strip('/')
        for file in [directory / 'index.html', directory / 'template.html']:
            if file.name == 'template.html' and not file.exists():
                continue
            source = file.read_text()
            rendered = with_navigation(source, path)
            if source != rendered:
                file.write_text(rendered)
        parser = Chapters()
        parser.feed((directory / 'index.html').read_text())
        index.append({'title': label, 'url': path})
        for anchor, chapter, heading in parser.entries:
            index.append({'title': chapter, 'url': f'{path}#{anchor}', 'topic': label, 'terms': heading})
    (SITE / 'overview/search-index.json').write_text(json.dumps(index, indent=2, ensure_ascii=False) + '\n')


if __name__ == '__main__':
    main()
