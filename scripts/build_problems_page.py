#!/usr/bin/env python3
"""Build the page "The open problems, stated exactly" from its Markdown source.

Source:  research/2026-12-03-problems/problems.md
Page:    memory-lab/open/research/problems/index.html
The Markdown is rendered by the renderer of the deeper note (scripts/build_deeper_note.py).
Run this script again after every change of the source; do not edit the page by hand.
"""
import html
import re
import runpy
import shutil
from pathlib import Path
from build_navigation import with_navigation

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT/'research/2026-12-03-problems/problems.md'
DEST = ROOT/'memory-lab/open/research/problems'

# where each part of the list is treated in the book
WHERE = {
    'part-a': [('/open/#graphs', 'Open problems, chapters 1 to 6')],
    'part-b': [('/open/#shadows', 'Open problems, chapter 7'), ('/open/research/profiles/', 'Which shadow profiles exist'), ('/open/research/fixed-dimension/', 'Shadows of a set of given dimension'), ('/open/research/local-shadows/', 'Local shadows and sums of finite sets')],
    'part-c': [('/open/#beyond', 'Open problems, chapter 8'), ('/open/research/carpet-bounds/', 'How many transitions a carpet can have'), ('/open/research/four-crossings/', 'Four crossings and the six-map maximum')],
    'part-d': [('/overlaps/#frontier', 'Overlaps: what is open'), ('/open/#beyond', 'Open problems, chapter 8')],
    'part-e': [('/projections/#favard', 'Favard length'), ('/julia/', 'Julia and Mandelbrot'), ('/chance/#frontier', 'By chance: what is open'), ('/work/#growth', 'Growth by diffusion')],
    'part-f': [('/open/#machines', 'Open problems, chapter 9')],
    'part-g': [('/open/research/', 'Research guide')],
    'part-i': [('/open/research/', 'Research guide'), ('/open/#frontier', 'Open problems: work to do')],
    'part-h': [('/open/research/pointwise-spectrum/', 'The Assouad spectrum at one point'), ('/open/research/pointwise-further/', 'The spectrum at one point: five further results')],
}

HEAD = '''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>The open problems, stated exactly — Self-similarity</title>
<meta name="description" content="Each open problem of the research part of the book as a mathematical statement: the objects, the question, what is known with numbers, and the first open case.">
<link rel="icon" href="/assets/favicon.svg" type="image/svg+xml"><link rel="stylesheet" href="/style.css"><link rel="stylesheet" href="../contributions/page.css"><link rel="stylesheet" href="../structural/page.css"><link rel="stylesheet" href="../deeper/page.css"><link rel="stylesheet" href="page.css"></head>
<body><a class="skip-link" href="#notation">Skip to the list</a><!-- book header -->
<main><header class="opening"><p class="eyebrow">Problem list · 3 December 2026, updated 9 December 2026</p><h1>The open problems,<br>stated exactly.</h1>
<p class="lede">__LEDE__</p>
<p class="note">Results marked “ours” are written proofs of this project. Nobody outside the project has refereed them. The list says where a Lean file covers a result.</p>
<p><a href="problems.md">This list as plain text</a></p></header>
<nav class="contents" aria-label="On this page">__CONTENTS__</nav>
'''


def build():
    render = runpy.run_path(str(ROOT/'scripts/build_deeper_note.py'))
    lines = SRC.read_text().split('\n')
    start = next(k for k, x in enumerate(lines) if x.startswith('## Notation'))
    lede = ' '.join(x.strip() for x in lines[2:start] if x.strip())
    lede = lede.split('. ', 1)[1]  # drop "Written on ..."
    body = render['blocks'](lines[start:], {})
    # one <section> for each part; a short id for each part and each problem
    parts = []

    def section(m):
        title = re.sub(r'<[^>]+>', '', m.group(2))
        ident = 'notation' if title == 'Notation' else 'part-' + title[5].lower()
        parts.append((ident, title))
        links = ''.join(f'<a href="{href}">{html.escape(text)}</a>' for href, text in WHERE.get(ident, []))
        where = f'<p class="where">In the book: {links}</p>' if links else ''
        return f'</section>\n<section id="{ident}"><h2>{m.group(2)}</h2>{where}'

    body = re.sub(r'<h2 id="([^"]*)">(.*?)</h2>', section, body)
    body = body.replace('</section>\n', '', 1) + '\n</section>'
    body = re.sub(r'<h4 id="problem-([a-i]\d)[^"]*">', lambda m: f'<h4 class="problem" id="{m.group(1)}">', body)
    contents = ''.join(f'<a href="#{ident}">{html.escape(title.split(". ", 1)[-1])}</a>' for ident, title in parts)
    page = HEAD.replace('__LEDE__', render['inline'](lede)).replace('__CONTENTS__', contents) + body + '\n</main></body></html>\n'
    DEST.mkdir(parents=True, exist_ok=True)
    (DEST/'index.html').write_text(with_navigation(page, "/open/research/problems/"))
    shutil.copyfile(SRC, DEST/'problems.md')
    return page, len(re.findall(r'<h4 class="problem"', page))


if __name__ == '__main__':
    page, count = build()
    print(f'wrote {DEST/"index.html"}: {count} problems, {len(page)} characters')
