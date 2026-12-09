"""Build the readable, offline research index from its reviewed catalogue."""
from pathlib import Path
from build_navigation import with_navigation
import html, json

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'memory-lab/open/research'
questions = json.loads((DEST / 'catalogue.json').read_text())
escape = html.escape
header = '<!-- book header -->'

cards = []
for q in questions:
    sources = []
    for key, label in q['sources']:
        url = 'https://jonathan-fraser.github.io/homepage/Chapter17.pdf' if key == 'fraser-open-problems' else 'https://arxiv.org/abs/' + key
        pdf = DEST / 'papers' / (key + '.pdf')
        if not pdf.exists():
            raise FileNotFoundError(pdf)
        sources.append(f'<li><a href="{url}">{escape(label)}</a><a class="pdf" href="papers/{pdf.name}">PDF · offline</a></li>')
    for url, label in q.get('external', []):
        sources.append(f'<li><a href="{escape(url)}">{escape(label)}</a></li>')
    cards.append(f'''<article class="question" id="{q['id']}" data-topic="{q['topic']}" data-status="{q['status']}">
      <div><div class="question-meta">{q['topic']} · {q['status']}</div><h3>{escape(q['title'])}</h3><p>{escape(q['question'])}</p><a href="{q['chapter']}">Explore the chapter →</a></div>
      <div><h4>What has changed</h4><p>{escape(q['progress'])}</p><h4>What remains</h4><p>{escape(q['remaining'])}</p><ul class="source-list">{''.join(sources)}</ul></div>
    </article>''')

def options(key):
    return ''.join(f'<option>{escape(value)}</option>' for value in sorted({q[key] for q in questions}))

template = '''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="description" content="A source-backed guide to open problems in fractal geometry: rough graphs, projections, overlaps and random fractals, with interactive experiments and offline papers.">
<meta name="theme-color" content="#faf9f6"><title>Self-similarity — The research frontier</title>
<link rel="icon" href="/assets/favicon.svg" type="image/svg+xml"><link rel="stylesheet" href="/style.css"><link rel="stylesheet" href="../page.css"><link rel="stylesheet" href="page.css"></head>
<body class="topic-open"><a class="skip-link" href="#catalogue">Skip to the questions</a>__HEADER__
<main class="atlas research-guide"><header class="opening"><p class="eyebrow">Research notebook · checked 15 November 2026</p>
<h1>Where the questions<br>live now.</h1>
<p class="lede">Some problems have moved. Others have changed shape. Start with the difference between a global dimension and the most crowded view, then follow each question to the paper that advances it.</p>
<p class="note">Sources were checked against their hypotheses and available versions. “Claimed solution” identifies an available proof claim; it does not report independent verification here. The local Lean developments were freshly rebuilt on 15 November; the completed projection proof and new carpet arguments are explained in the contribution note.</p></header>
<nav class="route-list" aria-label="Research guide"><a href="profiles/">Which shadow profiles exist</a><a href="fixed-dimension/">Shadows of a set of given dimension</a><a href="local-shadows/">Local shadows and sums of finite sets</a><a href="carpet-bounds/">How many transitions a carpet can have</a><a href="four-crossings/">Four crossings and the six-map maximum</a><a href="pointwise-spectrum/">The Assouad spectrum at one point</a><a href="pointwise-further/">The spectrum at one point: five further results</a><a href="problems/">The open problems, stated exactly</a><a href="#parameter-map">Explore the parameters</a><a href="#uniformity">Compare graph tilts</a><a href="#claim-audit">Test a claimed bound</a><a href="#catalogue">Browse __COUNT__ questions</a><a href="/open/">Read the full arguments →</a></nav>

<section class="exhibit" id="parameter-map"><div class="exhibit-lead"><h2>One function. Three regimes.</h2>
<p>Build the Takagi function by adding a tent wave at successively doubled frequencies. Each new wave is <i>a</i> times as tall. When <i>a</i> passes ½, vertical roughness starts to outpace horizontal shrinkage.</p>
<p class="lead-equation">T<sub>a</sub>(x) = Σ a<sup>n</sup> dist(2<sup>n</sup>x, ℤ)</p>
<p><b>Below ½:</b> the slopes form an absolutely convergent series, so the function is Lipschitz and its graph has dimension 1. <b>At ½:</b> the classical graph is no longer Lipschitz, but Jiang proves its Assouad dimension is still 1. <b>Above ½:</b> the box dimension rises along the blue curve; the exact Assouad dimension remains unknown in general.</p>
<p>The shaded band is uncertainty, not an estimate of the answer. Its upper edge is excluded by the published base-2 Takagi theorem. The ochre marks add two results from this book: a lower bound at one algebraic parameter and the explicit certificate at 0.7.</p>
<p class="note"><a href="papers/2502.01140.pdf">Jiang, 2025</a> · <a href="papers/2305.08181.pdf">Anttila–Bárány–Käenmäki, 2024</a> · <a href="/open/#gap">The local gap example</a></p></div>
<figure class="exhibit-figure" id="fig-evidence"><div class="tile-switch" role="group" aria-label="Parameter examples"><button data-parameter="0.5">Classical boundary</button><button data-parameter="gap">A strict gap</button><button data-parameter="0.7">A certificate</button><button data-parameter="0.9">Near the box dimension</button></div>
<canvas id="evidence-canvas" width="720" height="400" role="img" aria-label="Known range of the base-2 Takagi Assouad dimension versus amplitude; the shaded range is uncertainty, not a measured curve."></canvas>
<div class="figure-label"><label for="evidence-a">Amplitude a</label><output id="evidence-a-value" for="evidence-a">0.700</output></div><input id="evidence-a" type="range" min="0.35" max="0.98" step="0.001" value="0.7" data-play="14">
<dl class="readings"><div><dt>Box dimension D</dt><dd id="evidence-box">1.4854</dd></div><div><dt>Known range for A</dt><dd id="evidence-range">1.4854 ≤ A ≤ 1.5736</dd></div><div><dt>Evidence at this parameter</dt><dd id="evidence-status">Local formal upper bound</dd></div></dl><p class="note" id="evidence-note"></p>
<label class="numerics"><input type="checkbox" id="evidence-numerics"> Overlay the local floating-point grid estimates</label><p class="note" id="evidence-load"></p>
<figcaption>Blue: box dimension. Ochre: selected range. Optional dashed line: the book’s numerical upper estimates, which have not all been certified in Lean. The plot does not upgrade those estimates to exact values.</figcaption></figure></section>

<section class="exhibit" id="uniformity"><div class="exhibit-lead"><h2>One nice curve is not every zoom.</h2>
<p>A small column of the base-2 Takagi graph, rescaled to unit width and height scale, has the form T<sub>a</sub>(x) + tx plus a vertical shift. The limiting tilts fill the interval from −1/(2a − 1) to +1/(2a − 1).</p>
<p>Every row of this image is one tilt. A darker blue patch means that the curve spends a large share of its horizontal time near that height. Move the selection through the rows to inspect the estimated density, then increase the resolution. The height axis and density units stay the same across all rows.</p>
<p><b>The missing quantifier is “every”.</b> A theorem that gives a finite density norm for each curve can still allow those norms to grow without bound as the tilt varies. The desired estimate must survive all tilts, all heights, and arbitrarily fine scales.</p>
<p>If a height distribution has density ρ and ‖ρ‖<sub>p</sub> ≤ C, Hölder’s inequality gives mass in an interval of length 2s at most C(2s)<sup>1−1/p</sup>. A single C across the family is the bridge to the book’s proposed dimension bound. This finite heatmap cannot establish it.</p>
<p class="note"><a href="papers/2107.07185.pdf">Local times, v4: Theorems 4.18 and 4.23</a>. The almost-everywhere parameter result concerns a particular drift-corrected curve; the undrifted theorem covers a = 2<sup>−1/m</sup>, m ≥ 7.</p></div>
<figure class="exhibit-figure" id="fig-uniform"><div class="figure-label"><label for="uniform-a">Amplitude a</label><output id="uniform-a-value" for="uniform-a">0.70</output></div><input id="uniform-a" type="range" min="0.55" max="0.95" step="0.01" value="0.7">
<canvas id="uniform-canvas" width="720" height="330" role="img" aria-label="Heatmap of sampled height density versus height horizontally and tilt vertically. The selected tilt is outlined in ochre."></canvas>
<div class="figure-label"><label for="uniform-tilt">Selected tilt</label><output id="uniform-tilt-value" for="uniform-tilt">0</output></div><input id="uniform-tilt" type="range" min="0" max="40" step="1" value="20" data-play="12">
<svg id="uniform-profile" viewBox="0 0 640 180" role="img" aria-label="Estimated height density for the selected tilt"></svg>
<div class="figure-label"><label for="uniform-resolution">Resolution</label><output id="uniform-resolution-value" for="uniform-resolution"></output></div><input id="uniform-resolution" type="range" min="5" max="8" step="1" value="7">
<dl class="readings"><div><dt>L² norm · selected row</dt><dd id="uniform-one">—</dd></div><div><dt>Largest L² norm · sampled rows</dt><dd id="uniform-all">—</dd></div><div><dt>Largest density · sampled grid</dt><dd id="uniform-peak">—</dd></div></dl><p id="uniform-description"></p>
<figcaption>Numerical quadrature with 8,193 samples per row. A vertical translation centers the added line: T<sub>a</sub>(x) + t(x − ½). Blue intensity uses a logarithmic density scale. Neither a density nor a uniform bound follows from a finite histogram.</figcaption></figure></section>

<section class="exhibit" id="claim-audit"><div class="exhibit-lead"><h2>A straight line tests a new theorem.</h2>
<p>Shah–Jha’s September 2026 preprint announces new lower bounds. Before applying them to a rough graph, test its general Theorem 4.2 on a graph whose dimension is known.</p>
<p>Choose two intervals, constant vertical scaling a = 2<sup>−1/2</sup>, and all three interpolation heights equal to zero. Both auxiliary interpolation functions in equation (2.4) are zero. The unique resulting function is f = 0: a horizontal segment.</p>
<p>The stated hypotheses hold: its lower box dimension is D<sub>*</sub> = 1 and ½ &lt; a &lt; 2<sup>1−D<sub>*</sub></sup> = 1. With γ = ½, the theorem predicts</p>
<p class="lead-equation">dim<sub>A</sub><sup>θ</sup> graph(0) ≥ 1 + θ / [2(1 − θ)].</p>
<p>At θ = ¼, the claimed lower bound is 7/6. The segment has spectrum exactly 1. Thus <b>Theorem 4.2 is false as stated</b>. This is a counterexample found in this review, not a published correction. It does not independently disprove every specialized claim; their derivation needs repair before those bounds can be used.</p>
<p class="note"><a href="papers/2609.39524.pdf">Shah–Jha v1, pp. 6 and 14</a>. Its classical-Takagi result concerns ab = 1, already covered by Jiang; it does not resolve the rough regime.</p></div>
<figure class="exhibit-figure" id="fig-audit"><svg id="audit-plot" viewBox="0 0 640 340" role="img" aria-label="The horizontal segment has constant spectrum one; the claimed general lower bound is strictly above it."></svg>
<div class="figure-label"><label for="audit-theta">Scale parameter θ</label><output id="audit-theta-value" for="audit-theta">0.25</output></div><input id="audit-theta" type="range" min="0.01" max="0.49" step="0.01" value="0.25" data-play="10">
<dl class="readings"><div><dt>Actual spectrum · segment</dt><dd>1</dd></div><div><dt>Claimed lower bound</dt><dd id="audit-false">1.1667</dd></div></dl><figcaption>Blue: the exact spectrum. Ochre: the theorem’s claimed lower bound. The contradiction occurs for every θ between 0 and ½, without relying on the book’s computed estimates.</figcaption></figure></section>

<section class="catalogue" id="catalogue"><h2>Follow a question.</h2><p>Read the question, the progress, and the remaining obstruction together. Each paper link has an offline PDF alongside it. “Open” means no resolution was found in this targeted search; it is not a claim that every possible source has been checked.</p>
<div class="research-filters"><label for="research-search">Search questions and sources<input id="research-search" type="search" placeholder="Try Takagi, Markov, percolation…"></label><label for="research-topic">Topic<select id="research-topic"><option value="">All topics</option>__TOPICS__</select></label><label for="research-status">Status<select id="research-status"><option value="">All statuses</option>__STATUSES__</select></label><button id="research-reset" type="button">Reset</button></div><p id="research-count" role="status">__COUNT__ questions</p><p id="research-empty" hidden>No matching question. Clear a filter or try a different word.</p>
__CARDS__</section><footer><p>Research checked 15 November 2026. Relevant theorem statements, hypotheses, versions and selected proof steps were read; the papers were not all verified proof by proof. Offline PDFs are unmodified author manuscripts. The accompanying repository archive records download URLs and SHA-256 hashes.</p><p><a href="/open/">Back to Open problems</a> · <a href="/">Self-similarity</a></p></footer></main>
<noscript><p class="noscript">All questions and sources are readable below. Enable JavaScript to use the experiments and filters.</p></noscript><script type="module" src="app.mjs"></script></body></html>
'''
for key, value in {'HEADER': header, 'COUNT': str(len(questions)), 'TOPICS': options('topic'), 'STATUSES': options('status'), 'CARDS': '\n'.join(cards)}.items():
    template = template.replace('__' + key + '__', value)
(DEST / 'index.html').write_text(with_navigation(template, "/open/research/"))
print(f'Built {len(questions)} questions and {len(list((DEST / "papers").glob("*.pdf")))} offline papers')
