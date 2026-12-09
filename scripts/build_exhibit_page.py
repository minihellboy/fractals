"""Build a topic page that is made of exhibits, from its template and one set of files for each exhibit.

    memory-lab/<topic>/template.html             the frame of the page
    memory-lab/<topic>/sections/_lede.html       the opening paragraph
    memory-lab/<topic>/sections/_coda.html       the closing text
    memory-lab/<topic>/sections/<key>.html       one exhibit: lead, figure, deeper text
    memory-lab/<topic>/sections/<key>.sources.html   its sources, as <li> elements
    memory-lab/<topic>/sections/<key>.css        optional rules for its figure

A topic whose template has <main class="article"> is one long page with many figures (see memory-lab/article.mjs):
each section is <section class="chapter" id="<key>">, its live figures are <figure class="live" data-fig="name">
with the code in memory-lab/<topic>/figs/name.mjs, and buttons <button class="set" data-for="id"> must point at a
figure of the page.

It writes memory-lab/<topic>/index.html and memory-lab/<topic>/page.css, and stops if a section breaks a
rule that keeps the exhibits apart: the ids of a section start with its key, and no id occurs twice.
The order of the exhibits is the list KEYS in memory-lab/<topic>/app.mjs.

Run:  python scripts/build_exhibit_page.py data
      python scripts/build_exhibit_page.py chaos
      python scripts/build_exhibit_page.py open/research/pointwise-spectrum    (a result page in the same form)
      python scripts/build_exhibit_page.py open/research/pointwise-further     (the second result page on this subject)
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / 'memory-lab'


def keys(topic):
    found = re.search(r"export const KEYS = \[([^\]]*)\]", (SITE / topic / 'app.mjs').read_text())
    assert found, f'{topic}/app.mjs has no list KEYS'
    return re.findall(r"'([a-z-]+)'", found[1])


def build(topic, name):
    home, route = SITE / topic, f'/{topic}/'
    sections_dir = home / 'sections'
    page = (home / 'template.html').read_text()
    article = '<main class="article"' in page      # a long page with many figures, see memory-lab/article.mjs
    sections, contents, sources, css, seen = [], [], [], [], {}
    for number, key in enumerate(keys(topic), 1):
        text = (sections_dir / f'{key}.html').read_text().strip()
        if article:
            assert text.startswith(f'<section class="chapter" id="{key}"'), f'{key}: the section must start with its own tag'
            for fig in re.findall(r'data-fig="([a-z0-9-]+)"', text):
                assert (home / 'figs' / f'{fig}.mjs').exists(), f'{key}: no figure module figs/{fig}.mjs'
        else:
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
        items = (sections_dir / f'{key}.sources.html').read_text().strip()
        assert items.startswith('<li>') and items.endswith('</li>'), f'{key}: the sources must be <li> elements only'
        sources.extend('          ' + line.strip() for line in items.splitlines() if line.strip())
        rules = sections_dir / f'{key}.css'
        if rules.exists():
            css.append(f'/* {heading[2].strip()} */\n' + rules.read_text().strip())
    # a source that two exhibits name appears once
    unique = list(dict.fromkeys(sources))
    for mark, value in [('<!-- lede -->', (sections_dir / '_lede.html').read_text().strip()),
                        ('<!-- coda -->', (sections_dir / '_coda.html').read_text().rstrip()),
                        ('<!-- contents -->', '\n'.join(contents)),
                        ('<!-- sections -->', '\n\n'.join(sections)),
                        ('<!-- sources -->', '\n'.join(unique))]:
        assert page.count(mark) == 1, mark
        page = page.replace(mark, value)
    # every value in the text must point at a figure of the page
    for target in re.findall(r'data-for="([^"]+)"', page):
        assert f'id="{target}"' in page, f'a button points at the figure {target}, which is not on the page'
    # every link into the book must lead to a page and to an anchor that exist
    for path, anchor in re.findall(r'href="(/[a-z/]*)(?:#([^"]+))?"', page):
        target = home / 'index.html' if path == route else SITE / path.strip('/') / 'index.html'
        assert path == route or target.exists(), f'no page {path}'
        html = page if path == route else target.read_text()
        assert not anchor or f'id="{anchor}"' in html, f'no anchor #{anchor} on {path}'
    for anchor in re.findall(r'href="#([^"]+)"', page):
        assert f'id="{anchor}"' in page, f'no anchor #{anchor} on this page'
    (home / 'index.html').write_text(page)
    (home / 'page.css').write_text(f'/* {name}: what this topic adds to the shared stylesheet.\n   Made by scripts/build_exhibit_page.py from the files in sections/. */\n' + '\n\n'.join(css) + '\n')
    return len(sections), len(unique)


NAMES = {'data': 'Fractals with data', 'chaos': 'Chaos from one rule', 'scaling': 'Scaling laws', 'noise': 'Noise and chance', 'zoom': 'Zooming in',
         'open/research/pointwise-spectrum': 'The Assouad spectrum at one point',
         'open/research/pointwise-further': 'The spectrum at one point: five further results'}

if __name__ == '__main__':
    topic = sys.argv[1] if len(sys.argv) > 1 else 'data'
    print('Built %d exhibits and %d sources' % build(topic, NAMES[topic]))
