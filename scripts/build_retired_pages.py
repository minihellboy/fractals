"""Write short forwarding pages at the addresses of the four retired research notes.

Run:  python scripts/build_retired_pages.py

The long notes (overview, contributions, structural, deeper) were walls of text. Their content now lives
on five short result pages, and the full proofs are downloads. Each note keeps its HTML as print.html: the
source from which its PDF is printed. This script writes index.html at each old address. With JavaScript,
an old link to a section (#part-i, #carpets, ...) goes on to the new page for that section. Without
JavaScript, the page lists the new pages and the downloads.
"""
from pathlib import Path
import html
import json

ROOT = Path(__file__).resolve().parents[1]
RESEARCH = ROOT / 'memory-lab/open/research'

PAGES = {
    'profiles': 'Which shadow profiles exist',
    'fixed-dimension': 'Shadows of a set of given dimension',
    'local-shadows': 'Local shadows and sums of finite sets',
    'carpet-bounds': 'How many transitions a carpet can have',
    'four-crossings': 'Four crossings and the six-map maximum',
    'problems': 'Problem list',
}

# old anchor -> new page; an anchor not listed goes nowhere (the reader picks from the list)
NOTES = {
    'deeper': dict(
        title='Projection profiles and carpet bounds',
        downloads=[('deeper-note.pdf', 'Full proof (PDF), Parts I–VII'), ('proofs.md', 'Full proof (Markdown source)'),
                   ('reproduction-sources.zip', 'Scripts, certificates and Lean files'),
                   ('provenance.json', 'Where each file comes from, with checksums')],
        anchors={
            'results': 'profiles', 'review': 'profiles', 'checked': 'profiles',
            'part-i': 'profiles', 'i-1-statement': 'profiles', 'i-2-proof-of-3-4': 'profiles',
            'i-3-proof-of-3-2': 'profiles', 'i-4-remarks': 'profiles',
            'i-5-the-dimension-of-the-set-itself': 'fixed-dimension',
            'part-ii': 'carpet-bounds',
            'ii-1-descartes-rule-for-exponential-sums': 'four-crossings',
            'ii-2-a-two-map-column-and-a-three-map-column-can-change-four-times': 'four-crossings',
            'ii-3-several-two-map-columns-around-one-three-map-column-f-n-3n-9': 'carpet-bounds',
            'ii-4-evidence-that-four-is-the-maximum-for-this-pair-so-that-f-6-10': 'four-crossings',
            'part-iii': 'problems',
            'part-iv': 'fixed-dimension', 'december': 'fixed-dimension',
            'iv-1-two-projections-control-the-original-set': 'fixed-dimension',
            'iv-2-exact-answer-when-one-shadow-has-dimension-zero': 'fixed-dimension',
            'iv-3-exact-answer-with-at-most-one-exceptional-direction': 'fixed-dimension',
            'iv-4-two-exceptional-directions-when-the-ambient-dimension-is-at-least-one': 'fixed-dimension',
            'iv-5-a-tight-pair-of-shadows-forces-every-third-shadow-to-be-larger': 'fixed-dimension',
            'iv-6-exact-answer-with-at-most-three-special-directions': 'fixed-dimension',
            'iv-7-what-is-open-for-profiles-after-theorem-10': 'problems',
            'iv-8-scope-of-the-review-of-15-november': 'fixed-dimension',
            'part-v': 'local-shadows', 'local': 'local-shadows',
            'v-1-the-local-profile': 'local-shadows',
            'v-2-a-dictionary-between-finite-sets-and-local-profiles': 'local-shadows',
            'v-3-sums-and-differences': 'local-shadows',
            'v-4-any-finite-number-of-special-directions-with-algebraic-cross-ratios': 'fixed-dimension',
            'v-5-a-transcendental-cross-ratio-and-the-uniform-exponent': 'fixed-dimension',
            'v-6-theorem-9-is-a-statement-about-the-local-profile': 'local-shadows',
            'v-7-what-is-open-after-part-v': 'problems',
            'part-vi': 'fixed-dimension',
            'vi-1-rescaling-copies-of-a-finite-alphabet': 'fixed-dimension',
            'vi-2-a-uniform-gap-for-a-fixed-set': 'fixed-dimension',
            'vi-3-a-rectangle-of-the-six-map-problem': 'four-crossings',
            'vi-4-an-unbounded-region-with-at-most-two-pressure-intersections': 'four-crossings',
            'vi-5-the-sharp-sums-differences-constant-at-fixed-dimension': 'local-shadows',
            'part-vii': 'four-crossings',
            'vii-1-the-exact-dependence-of-the-sums-differences-constant-on-ambient-dimension': 'local-shadows',
            'vii-2-purely-local-cores-with-finitely-many-algebraic-exceptional-directions': 'local-shadows',
            'vii-3-four-pressure-intersections-and-the-exact-six-map-maximum': 'four-crossings',
            'vii-4-no-finite-sums-differences-witness-attains-the-numerical-optimum': 'local-shadows',
            'vii-5-a-product-obstruction-for-the-first-open-core-case': 'fixed-dimension',
        }),
    'contributions': dict(
        title='Earlier contributions',
        downloads=[('proof-note.pdf', 'The note of 15 November 2026, with the audit of what is new (PDF)'),
                   ('Shadows.lean', 'Lean: shadow profiles have Gδ level sets'), ('lean-sources.zip', 'Lean sources')],
        anchors={'shadows': 'profiles', 'carpets': 'carpet-bounds', 'sharp': 'carpet-bounds',
                 'results': 'carpet-bounds', 'next': 'problems'}),
    'structural': dict(
        title='Structural proofs',
        downloads=[('structural-note.pdf', 'The structural note of 15 November 2026 (PDF)'),
                   ('reproduction-sources.zip', 'Scripts that reproduce its checks')],
        anchors={'binary': 'profiles', 'gluing': 'profiles', 'carpets': 'carpet-bounds',
                 'six': 'four-crossings', 'open': 'problems'}),
    'overview': dict(
        title='Research overview',
        downloads=[('overview.pdf', 'The overview of 2 December 2026 (PDF)')],
        anchors={'fixed': 'fixed-dimension', 'open': 'problems', 'binary': 'profiles', 'carpets': 'carpet-bounds'}),
}


def page(name, note):
    targets = {k: f'/open/research/{v}/' for k, v in note['anchors'].items()}
    items = '\n'.join(f'      <li><a href="/open/research/{slug}/">{html.escape(title)}</a></li>' for slug, title in PAGES.items())
    files = '\n'.join(f'      <li><a href="{href}" download>{html.escape(label)}</a></li>' for href, label in note['downloads'])
    return f'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="robots" content="noindex">
<title>Self-similarity — {html.escape(note['title'])} (moved)</title>
<link rel="icon" href="/assets/favicon.svg" type="image/svg+xml">
<script src="/theme.js"></script>
<link rel="stylesheet" href="/style.css">
<link rel="stylesheet" href="/typeset.css">
<script>
  const moved = {json.dumps(targets, indent=None)};
  const to = moved[location.hash.slice(1)];
  if (to) location.replace(to);
</script>
</head>
<body class="retired">
<main class="typeset" style="max-width: 40rem; margin: 3rem auto; padding: 0 1.25rem">
  <p><a href="/">Self-similarity</a> · <a href="/open/research/">Research guide</a></p>
  <h1>{html.escape(note['title'])}</h1>
  <p>This long note is retired. Its results are now on short pages, one page per result:</p>
  <ul>
{items}
  </ul>
  <p>The full text and its files stay available as downloads:</p>
  <ul>
{files}
  </ul>
</main>
</body>
</html>
'''


def main():
    for name, note in NOTES.items():
        d = RESEARCH / name
        assert (d / 'print.html').exists(), f'{d}/print.html is missing: move the old index.html first'
        for href, _ in note['downloads']:
            assert (d / href).exists(), f'{d / href} is missing'
        (d / 'index.html').write_text(page(name, note))
        print(f'wrote {d / "index.html"}')


if __name__ == '__main__':
    main()
