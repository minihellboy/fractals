"""Build memory-lab/open/research/deeper/print.html from research/2026-11-15-deeper/proofs.md.

Run:  python scripts/build_deeper_note.py

proofs.md is the one source of the proofs. This script turns its small subset of Markdown into
HTML (headings, paragraphs, lists, block quotes, pipe tables, `math`, *emphasis*, **bold**) and puts
it into template.html at the marker <!-- proofs -->. Lines of the form <!-- figure:NAME --> in
proofs.md are replaced by the figure of that name from the template (<template id="figure-NAME">).
"""
from pathlib import Path
import html
import re

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT/'research/2026-11-15-deeper/proofs.md'
DEST = ROOT/'memory-lab/open/research/deeper'
SUB_WORDS = ('min', 'max')


def math(src):
    """`x_{i,n}^2` -> x<sub>i,n</sub><sup>2</sup>. Braces nest."""
    out, i, n = [], 0, len(src)

    def group(j):
        """Return (inner, next index) for the argument that starts at j."""
        if j < n and src[j] == '{':
            depth, k = 1, j + 1
            while k < n and depth:
                depth += src[k] == '{'
                depth -= src[k] == '}'
                k += 1
            return math(src[j + 1:k - 1]), k
        return None, j

    while i < n:
        ch = src[i]
        if ch in '_^' and i + 1 < n:
            tag = 'sub' if ch == '_' else 'sup'
            inner, k = group(i + 1)
            if inner is None:
                rest = src[i + 1:]
                word = next((w for w in SUB_WORDS if ch == '_' and rest.startswith(w)), None)
                if word:
                    inner, k = word, i + 1 + len(word)
                elif ch == '^' and (m := re.match(r'[0-9]+', rest)):
                    inner, k = m.group(0), i + 1 + m.end()
                elif re.match(r'[^\W_]|[₀-₉]', rest):
                    inner, k = html.escape(rest[0]), i + 2
                else:
                    out.append(html.escape(ch))
                    i += 1
                    continue
            out.append(f'<{tag}>{inner}</{tag}>')
            i = k
        else:
            out.append(html.escape(ch))
            i += 1
    return ''.join(out)


def inline(text):
    # mathematics and code first, kept aside, so that bold and italic text can hold a formula
    kept = []

    def keep(m):
        body = m.group(1)
        # a file name or a Lean/Python identifier (long, with an underscore) is code; the rest is mathematics
        if re.fullmatch(r'[A-Za-z][A-Za-z0-9_./δ-]*', body) and (
                re.search(r'\.(py|lean|md|mjs|txt|json)$', body) or (len(body) >= 8 and '_' in body)):
            kept.append(f'<code>{html.escape(body)}</code>')
        else:
            kept.append(f'<span class="m">{math(body)}</span>')
        return f'\x00{len(kept) - 1}\x00'

    def link(match):
        label, url = match.groups()
        label = re.sub(r"\x00(\d+)\x00", lambda token: kept[int(token[1])], html.escape(label))
        kept.append(f'<a href="{html.escape(url, quote=True)}">{label}</a>')
        return f'\x00{len(kept) - 1}\x00'

    t = re.sub(r'`([^`]+)`', keep, text)
    t = html.escape(re.sub(r'\[([^\[\]]+)\]\((https?://[^\s()]+)\)', link, t), quote=False)
    t = re.sub(r'\*\*([^*]+)\*\*', r'<b>\1</b>', t)
    t = re.sub(r'\*([^*]+)\*', r'<i>\1</i>', t)
    return re.sub(r'\x00(\d+)\x00', lambda m: kept[int(m.group(1))], t)


def slug(text):
    return re.sub(r'[^a-z0-9]+', '-', re.sub(r'`', '', text).lower()).strip('-')


def blocks(lines, figures):
    out, i, n = [], 0, len(lines)
    while i < n:
        line = lines[i]
        if not line.strip() or line.strip() == '---':
            i += 1
        elif m := re.match(r'<!-- figure:(\w+) -->', line.strip()):
            out.append(figures[m.group(1)])
            i += 1
        elif m := re.match(r'(#{1,4}) (.*)', line):
            level = len(m.group(1))
            out.append(f'<h{level} id="{slug(m.group(2))}">{inline(m.group(2))}</h{level}>')
            i += 1
        elif line.startswith('>'):
            j = i
            while j < n and lines[j].startswith('>'):
                j += 1
            inner = [re.sub(r'^> ?', '', x) for x in lines[i:j]]
            out.append('<div class="theorem">' + blocks(inner, figures) + '</div>')
            i = j
        elif line.startswith('|'):
            j = i
            while j < n and lines[j].startswith('|'):
                j += 1
            rows = [[c.strip() for c in x.strip().strip('|').split('|')] for x in lines[i:j]]
            head, body = rows[0], rows[2:]
            out.append('<div class="table-wrap"><table><thead><tr>' + ''.join(f'<th>{inline(c)}</th>' for c in head)
                       + '</tr></thead><tbody>' + ''.join('<tr>' + ''.join(f'<td>{inline(c)}</td>' for c in r) + '</tr>'
                                                          for r in body) + '</tbody></table></div>')
            i = j
        elif re.match(r'(- |\d+\. )', line):
            ordered = line[0].isdigit()
            items, j = [], i
            while j < n and (re.match(r'(- |\d+\. )', lines[j]) or (lines[j].startswith('  ') and lines[j].strip())):
                if re.match(r'(- |\d+\. )', lines[j]):
                    items.append([re.sub(r'^(- |\d+\. )', '', lines[j])])
                else:
                    items[-1].append(lines[j].strip())
                j += 1
            tag = 'ol' if ordered else 'ul'
            out.append(f'<{tag}>' + ''.join(f'<li>{inline(" ".join(it))}</li>' for it in items) + f'</{tag}>')
            i = j
        else:
            j = i
            while j < n and lines[j].strip() and not re.match(r'(#{1,4} |>|\||- |\d+\. |<!-- figure|---$)', lines[j]):
                j += 1
            text = ' '.join(x.strip() for x in lines[i:j])
            # a paragraph that is one formula
            cls = ' class="equation"' if re.fullmatch(r'`[^`]*`[,.]?', text) else ''
            out.append(f'<p{cls}>{inline(text)}</p>')
            i = j
    return '\n'.join(out)


def build():
    template = (DEST/'template.html').read_text()
    figures = {m.group(1): m.group(2).strip()
               for m in re.finditer(r'<template id="figure-(\w+)">(.*?)</template>', template, re.S)}
    template = re.sub(r'<template id="figure-\w+">.*?</template>\n?', '', template, flags=re.S)
    lines = SRC.read_text().split('\n')
    start = next(k for k, x in enumerate(lines) if x.startswith('## Part I.'))
    body = blocks(lines[start:], figures)
    # sections: one <section> per part
    body = re.sub(r'<h2 id="(part-[a-z]+)[^"]*">', lambda m: f'</section>\n<section id="{m.group(1)}"><h2>', body)
    body = body.replace('</section>\n', '', 1) + '\n</section>'
    assert '<!-- proofs -->' in template
    page = template.replace('<!-- proofs -->', body)
    (DEST/'print.html').write_text(page)
    return page


if __name__ == '__main__':
    page = build()
    print(f'wrote {DEST/"print.html"}: {len(page)} characters')
