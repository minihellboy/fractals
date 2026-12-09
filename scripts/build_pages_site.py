"""Copy the book for a host that serves it under a path, such as GitHub Pages at /fractals/.

The book links with root paths (/noise/, /article.mjs, /overview/search-index.json). Under a path prefix
these must become /fractals/noise/ and so on. This script copies memory-lab/ to an output folder and puts
the prefix in front of every root path that names a top-level entry of the book, in HTML, scripts, styles
and JSON. Text shown to the reader is not changed: only paths in quotes, backticks or url(…) are.

Other authors' papers are kept out of the copy (they are not in Git either): a link to an offline copy in
open/research/papers/ goes to the online copy that the manifest of the papers names, or to arXiv.

    uv run python scripts/build_pages_site.py --base /fractals/ --out _site
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / 'memory-lab'
MANIFEST = ROOT / 'research/2026-11-15-open-problems/manifest.json'
# offline copies of other authors' work: never published
PRIVATE = ('open/research/papers/', 'open/research/structural/pettie-ds.pdf')
ONLINE = {'pettie-ds.pdf': 'https://web.eecs.umich.edu/~pettie/papers/DS-JACM.pdf'}


def online_copies() -> dict[str, str]:
    """File name of each offline paper → its URL."""
    urls = dict(ONLINE)
    for paper in json.loads(MANIFEST.read_text()):
        if paper.get('pdf') and paper.get('url'):
            urls[Path(paper['pdf']).name] = paper['url']
    return urls


def online(name: str, urls: dict[str, str]) -> str:
    if name in urls:
        return urls[name]
    stem = name.removesuffix('.pdf')
    if re.fullmatch(r'\d{4}\.\d{4,5}(v\d+)?', stem):
        return f'https://arxiv.org/pdf/{stem}'
    if re.fullmatch(r'[a-z-]+-\d{7}', stem):           # math-0212178 → math/0212178
        return 'https://arxiv.org/pdf/' + re.sub(r'-(?=\d{7}$)', '/', stem)
    raise SystemExit(f'no online copy known for the offline paper {name}')


def is_private(link: str) -> bool:
    if re.match(r'[a-z]+:', link):                      # an online link, not an offline copy
        return False
    return '/papers/' in link or link.startswith('papers/') or link.endswith('pettie-ds.pdf')


TEXT = {'.html', '.mjs', '.js', '.css', '.json', '.svg', '.webmanifest'}
SKIP = {'node_modules', '__pycache__', '.DS_Store'}


def rewrite(text: str, suffix: str, base: str, top: set[str], urls: dict[str, str]) -> str:
    # links to offline papers → online copies
    text = re.sub(r'(?<=["\'])[^"\'\s<>]*?([\w.-]+\.pdf)(?=["\'])',
                  lambda m: online(m.group(1), urls) if is_private(m.group(0)) else m.group(0), text)
    names = '|'.join(sorted(map(re.escape, top), key=len, reverse=True))
    # "/name…", '/name…', `/name…`, (/name…) where name is a top-level entry of the book
    text = re.sub(rf'(?<=["\'`(])/(?=(?:{names})(?:[/"\'`#?)]))', base, text)
    if suffix in {'.html', '.json', '.svg'}:
        # the root itself: href="/" or "/#part" (not in scripts, where '/' is also a separator)
        text = re.sub(r'(?<=["\'])/(?=["\'#?])', base, text)
    return text


def build(base: str, out: Path) -> int:
    if not base.startswith('/') or not base.endswith('/'):
        raise SystemExit('--base must start and end with /')
    top = {p.name for p in SITE.iterdir() if p.name not in SKIP}
    urls = online_copies()
    if out.exists():
        shutil.rmtree(out)
    changed = 0
    for src in SITE.rglob('*'):
        rel = src.relative_to(SITE).as_posix()
        if any(part in SKIP for part in src.relative_to(SITE).parts) or not src.is_file() or rel.startswith(PRIVATE):
            continue
        dest = out / src.relative_to(SITE)
        dest.parent.mkdir(parents=True, exist_ok=True)
        if src.suffix in TEXT:
            text = src.read_text(encoding='utf-8')
            new = rewrite(text, src.suffix, base, top, urls) if base != '/' else text
            changed += new != text
            dest.write_text(new, encoding='utf-8')
        else:
            shutil.copy2(src, dest)
    (out / '.nojekyll').write_text('')
    return changed


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--base', default='/fractals/', help='path the site is served under, e.g. /fractals/')
    parser.add_argument('--out', default='_site', type=Path, help='output folder (replaced)')
    args = parser.parse_args()
    changed = build(args.base, args.out)
    print(f'Copied the book to {args.out} for {args.base}; {changed} files got the prefix.')


if __name__ == '__main__':
    main()
