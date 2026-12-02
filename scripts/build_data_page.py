"""Build the page "Fractals with data" from its template and one set of files for each exhibit.

    memory-lab/data/template.html             the frame of the page
    memory-lab/data/sections/_lede.html       the opening paragraph
    memory-lab/data/sections/_coda.html       the closing text
    memory-lab/data/sections/<key>.html       one exhibit: lead, figure, deeper text
    memory-lab/data/sections/<key>.sources.html   its sources, as <li> elements
    memory-lab/data/sections/<key>.css        optional rules for its figure

It writes memory-lab/data/index.html and memory-lab/data/page.css, and stops if a section breaks a
rule that keeps the exhibits apart: the ids of a section start with its key, and no id occurs twice.

Run:  python scripts/build_data_page.py
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'memory-lab/data'
SECTIONS = DATA / 'sections'
KEYS = ['search', 'attractor', 'roughness', 'spectrum', 'interpolate', 'subdivide']


def build():
    page = (DATA / 'template.html').read_text()
    sections, contents, sources, css, seen = [], [], [], [], {}
    for number, key in enumerate(KEYS, 1):
        text = (SECTIONS / f'{key}.html').read_text().strip()
        assert text.startswith(f'<section class="chapter exhibit" id="{key}"'), f'{key}: the section must start with its own tag'
        assert f'<figure class="exhibit-figure not-typeset" id="fig-{key}"' in text, f'{key}: no figure fig-{key}'
        for found in re.findall(r'\sid="([^"]+)"', text):
            assert found in (key, f'fig-{key}') or found.startswith(f'{key}-'), f'{key}: the id {found} does not start with {key}-'
            assert found not in seen, f'the id {found} is in {seen.get(found)} and in {key}'
            seen[found] = key
        heading = re.search(r'<h2><span class="cell-no">(\d+)</span>(.*?)</h2>', text, re.S)
        assert heading and int(heading[1]) == number, f'{key}: the heading must carry the number {number}'
        contents.append(f'        <li><a href="#{key}"><span class="cell-no">{number}</span>{heading[2].strip()}</a></li>')
        sections.append('    ' + text)
        items = (SECTIONS / f'{key}.sources.html').read_text().strip()
        assert items.startswith('<li>') and items.endswith('</li>'), f'{key}: the sources must be <li> elements only'
        sources.extend('          ' + line.strip() for line in items.splitlines() if line.strip())
        rules = SECTIONS / f'{key}.css'
        if rules.exists():
            css.append(f'/* {heading[2].strip()} */\n' + rules.read_text().strip())
    # a source that two exhibits name appears once
    unique = list(dict.fromkeys(sources))
    for mark, value in [('<!-- lede -->', (SECTIONS / '_lede.html').read_text().strip()),
                        ('<!-- coda -->', (SECTIONS / '_coda.html').read_text().rstrip()),
                        ('<!-- contents -->', '\n'.join(contents)),
                        ('<!-- sections -->', '\n\n'.join(sections)),
                        ('<!-- sources -->', '\n'.join(unique))]:
        assert page.count(mark) == 1, mark
        page = page.replace(mark, value)
    # every link into the book must lead to a page and to an anchor that exist
    for path, anchor in re.findall(r'href="(/[a-z/]*)(?:#([^"]+))?"', page):
        target = DATA / 'index.html' if path == '/data/' else ROOT / 'memory-lab' / path.strip('/') / 'index.html'
        html = page if path == '/data/' else target.read_text()
        assert path == '/data/' or target.exists(), f'no page {path}'
        assert not anchor or f'id="{anchor}"' in html, f'no anchor #{anchor} on {path}'
    for anchor in re.findall(r'href="#([^"]+)"', page):
        assert f'id="{anchor}"' in page, f'no anchor #{anchor} on this page'
    (DATA / 'index.html').write_text(page)
    (DATA / 'page.css').write_text('/* Fractals with data: what this topic adds to the shared stylesheet.\n   Made by scripts/build_data_page.py from the files in sections/. */\n' + '\n\n'.join(css) + '\n')
    return len(sections), len(unique)


if __name__ == '__main__':
    print('Built %d exhibits and %d sources' % build())
