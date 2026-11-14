# Self-similarity — an interactive book

A local interactive book with an overview page and ten topics in two parts, and an
accompanying Manim film.
The first part builds the theory. The second part, *Research*, reports current
mathematics and says how settled each statement is.

- **IFS** (`/ifs/`): iterated function systems from the ground up. Contractions, the
  Hutchinson operator, the attractor theorem, addresses, the chaos game, Moran's
  equation and the open set condition, and the collage theorem.
- **IFS with memory** (`/memory/`): four square contractions, forbidden symbol sequences, and
  the geometry that emerges when the past constrains the future.
- **Julia & Mandelbrot** (`/julia/`): escape-time fractals, and how a Julia set is the
  attractor of the two inverse branches of one quadratic map.
- **In space** (`/space/`): the same theory in three dimensions, with shadows, slices
  and ray-marched solids.
- **At work** (`/work/`): measurement, physics and computing. Box counting, growth by
  diffusion, percolation, the Lorenz attractor, fractal image compression, the Hilbert
  order, and terrain.

Research:

- **Zooming in** (`/zoom/`): the Assouad dimension. Two-scale counting, weak tangents,
  self-affine carpets, the Assouad spectrum, overlaps, Assouad's embedding theorem and
  the Heisenberg group.
- **Overlaps** (`/overlaps/`): what happens to dimension when the pieces of a
  self-similar set overlap. Bernoulli convolutions and the exact overlaps conjecture.
- **Projections** (`/projections/`): shadows, slices and sums of fractals, and the
  Kakeya problem.
- **By chance** (`/chance/`): random fractals. Brownian motion, loop-erased walks,
  Schramm–Loewner evolution and percolation interfaces.
- **Open problems** (`/open/`): what is not known in November 2026, and work of this
  book on one question: a formula for the Assouad dimension of Weierstrass and Takagi
  graphs, computed bounds close to the box dimension, ratios for which the Assouad
  dimension is larger than the box dimension, and proofs that the proof checker Lean
  accepted: the formula for the Takagi function with b = 2, one bound, and one such ratio.

## Open the lab

```sh
uv sync
uv run fractals serve --port 8765
```

Visit **http://127.0.0.1:8765**. It opens on the overview; the top bar leads to the
topics, and the wordmark in the top bar leads back. The server binds only to loopback by
default. Use a different `--port` if that port is occupied. No account, cloud service,
build step, or network connection is needed to use the app once the files are installed.
Fonts, mathematical engine, presets, film, and imagery are all local. Links to papers in
the reading lists lead outside only when clicked.

## The overview

`/` is a feed of about forty tiles across the whole width of the window. Each tile
shows one idea of the book and leads to its chapter.

- Most tiles carry a small live picture. The picture is computed in the browser by the
  engine of the chapter it belongs to: the chaos game, a Julia set that changes shape, a
  carpet under magnification, a random walk and its frontier, and so on.
- Three tiles play video: a small copy of the film and two short loops cut from it.
  `sh scripts/make_clips.sh` makes these files from the film with `ffmpeg`. The folder
  `memory-lab/media/` is not in Git. If a video file is missing, a live picture takes
  its place.
- Three tiles carry words: the contents, the meaning of the marks Proved, Preprint and
  Open, and the places where the reader can build something.
- The tiles are dealt into columns in reading order, each to the column that is
  shortest at that moment. Without JavaScript the same tiles flow into CSS columns.
- A picture runs only while it is on the screen, and all pictures share a time budget
  for each frame. On a slow machine they take their turns less often.
- **Pause the pictures** stops everything, and the choice is remembered. With the
  reduced-motion setting of the system the page starts paused: every tile shows one
  finished picture.
- The buttons All, The theory, Research and Film choose which tiles are shown.

"IFS with memory" was at `/` before the overview existed. A link to `/` that carries a
saved state, such as `/#rules=41&depth=8`, is passed on to `/memory/`.

## IFS with memory

The page is two panes. On the left, eight chapters build the idea in order:
addresses, one forbidden word, the transition graph, counting and dimension, longer
memory, the Rome construction, chance, and a free lab. On the right, one square stays
in view and shows whatever the passage you are reading is about. Scroll and it follows;
inside a passage it is yours to change. **Follows the text** in its top bar pins it.

The following is deliberately polite. The square changes only when you settle on a
passage, not while you scroll past it, and the new figure fades in. If you have built
your own rules (or, in the IFS topic, typed in your own maps), scrolling never replaces
them: a **Show this passage** button appears instead, and the lab chapter gives your
system back when you return to it.

- Every address printed in the text is a place on the square: point at it to see the
  nested squares that lead there, click to pin it. Addresses turn red when the current
  rules forbid them.
- Inline actions in the sentences (grow, trace holes, colour by memory) act on the
  square without leaving the paragraph.
- **Memory** colours each cell by the state the suffix machine is in after 1–3 digits.
  Cells of one colour have the same future, so they contain the same picture; cells in
  the start state are scaled copies of the whole.
- Six preset systems in chapter 8, including the square, forbidden `41`, no repeats,
  longer memory, two horizontal lines, and the eight-map Rome example. The lab keeps
  the system you build there if you scroll back into the text and return.
- Add or remove forbidden spatial words (1–6 symbols; up to 32 words).
- Edit the chronological transition matrix, or inspect the suffix automaton for
  longer restrictions.
- Change resolution, animate the construction, trace holes, and click a cell to
  see the first forbidden substring in its address.
- Follow addresses both as nested locations and as reversed map executions.
- See exact finite-depth counts, a growth chart, area, and spectral dimension, and
  whether the measure of the limit set in its own dimension is finite.
- Change the random renderer's probabilities without changing its allowed maps.
  Add samples or change the reproducible random seed.
- Inspect all eight copies in the finite Rome decomposition.
- Follow one run of the chaos game step by step: a token moves along the transition
  graph while the newest point and its address appear on the square.
- Move a marked cell with the arrow keys when the square has the focus.
- Investigate three hidden data streams in the Hole Detective challenge. Compare
  finite absence with a counterexample, add observations, then reveal the actual
  generator and its limiting dimension.
- Export a high-resolution PNG annotated with its rules and dimension.
- The local URL records the current forbidden words, depth, and mode, so it can be
  bookmarked or copied. Random seed, probability weight, and sample count are
  deliberately not encoded in the URL; exported random images include them.

The app supports keyboard tab navigation, keyboard access to the address inspector,
reduced-motion preferences, and desktop/mobile layouts. The canvas has a text
inspector; the same key results appear as text and tables.

## The IFS topic

`/ifs` is the technical chapter that the memory topic builds on. It uses the same two
panes; its square draws any system of up to eight affine maps, either by iterating a
seed set exactly (every piece is one composite map applied to the seed) or by the chaos
game.

- **A map that shrinks.** One contraction, its matrix, ratio and fixed point; click to
  drop a point and watch its orbit. Banach's fixed-point theorem.
- **Several maps at once.** The Hutchinson operator applied step by step.
- **One limit, any start.** Square, disc, letter or single point as the seed; Hutchinson's
  theorem with the Hausdorff distance and a live error bound rⁿ.
- **Every point has an address.** Pieces named by words, the address map, and why it is
  not one-to-one. Addresses in the text and under the pointer outline their pieces.
- **The chaos game.** From 3 points to 100,000, with a movable starting point; why it
  works; probabilities proportional to |det A|.
- **Dimension from the ratios.** Moran's equation solved for six classics, and a ratio
  slider that pushes four corner maps past ½ until the equation reports more than 2.
- **Design by collage.** The collage theorem, Barnsley's fern, and an editable table of
  every map's six coefficients.
- **Your own system.** Eight presets, add or remove maps, export, bookmarkable link.

The text can also play: an orbit followed step by step, the chaos game from its first
point, the address 132 built one map at a time, and the fern turned by a slider with the
error bound of the collage theorem beside it. Sliders marked with ▷ run by themselves.

Conventions: a map is `[a, b, c, d, e, f]` for `(x, y) ↦ (ax + by + e, cx + dy + f)`.
Addresses read outermost map first, as in the memory topic, so the first digit is the
map applied last. The similarity dimension is reported only when every map is a
similarity and a contraction; it is the Hausdorff dimension under the open set
condition, which the page does not test, and an upper bound otherwise. The frame is the
centred bounding square of the attractor, estimated from a random orbit together with
the fixed points and their first images, which are exact points of the attractor.

## The Julia and Mandelbrot topic

`/julia/` connects escape-time fractals to the IFS topic: a Julia set is the attractor of
the two inverse branches of z ↦ z² + c, and the Mandelbrot set is the map of which of
those attractors are connected. The square is drawn by a WebGL fragment shader (ink for
the bounded set, a distance-estimated line for its edge), with a processor fallback.

- **One map, iterated.** Orbits of z² + c, shown step by step, and the escape lemma with
  its proof.
- **The set that stays.** Filled Julia sets, complete invariance, twelve classic c.
- **An attractor in disguise.** The backward-orbit chaos game over the escape-time
  picture; when the inverse branches contract; why the points crowd the tips.
- **A complex ratio.** Kœnigs' linearisation: magnify by the multiplier λ at a repelling
  fixed point and the picture repeats, turned by arg λ.
- **One piece or dust.** The Fatou–Julia dichotomy on a slider through c = ¼, then the
  Mandelbrot set with a live Julia set for the c under the pointer.
- **Inside the Mandelbrot set.** Cardioid, period-2 disc, bulbs and their
  Newton-computed centres; the orbit of 0 drawn for any c; two sliders for the multiplier
  of the fixed point; period doubling and Feigenbaum's constant.
- **Where the two sets look alike.** Tan Lei's similarity at c = i with a button that
  magnifies both pictures by the true ratio 4 + 4i, a small copy of M,
  what is proved about dimension, and what is still open.
- **Your own parameter.** Typed or dragged c, exponent d in z^d + c, export, bookmarks.

Conventions: a complex number is `[re, im]`. `engine.mjs` holds the iteration, the
escape-time sample that the shader mirrors line for line, fixed points and multipliers,
the fate of the critical orbit (escape, attracting cycle and its multiplier, or bounded),
Newton's method for component centres, and the backward orbit. "Bounded" always means
"not escaped within the iteration limit". Zoom stops near ×15,000, where single
precision on the graphics card runs out. The wheel zooms only after the square has been
clicked, so it never captures page scrolling. Here the reader's "own system" is a view
they panned or zoomed by hand; choosing c is part of the text.

## The In space topic

`/space/` carries the IFS topic into three dimensions. Its plate is WebGL (no libraries)
with two ways of drawing: **Points**, the chaos game as a depth-shaded cloud, and
**Solid**, sphere tracing against a distance estimate in a fragment shader. Drag to
turn; pinch or Ctrl + wheel to zoom; a plain wheel scrolls the page.

- **The same theorem, one dimension up.** Sierpiński tetrahedron, dimension exactly 2.
- **A shadow that fills a square.** Along a cube axis its shadow is the whole square,
  because projection commutes with the maps; a tilt slider leaves the axis by up to 20°
  and the shadow breaks up.
- **The Menger sponge.** Stage-by-stage solid, volume (20/27)ⁿ and area
  2(20/9)ⁿ + 4(8/9)ⁿ, and the star-pierced hexagonal cut with a plane that can be
  moved by hand or played.
- **Dimension in space.** Moran for seven classics; eight corner maps whose ratio
  passes through a dust of dimension 2.
- **Shadows and slices.** The projection theorem, and exceptional directions of the
  sponge, the dust and the tetrahedron. The tetrahedron has infinitely many directions
  with a solid shadow, and a gasket as its shadow along each edge.
- **Drawing without points.** Fold-and-expand distance estimates (kaleidoscopic IFS)
  and why they are lower bounds.
- **Beyond affine maps.** The Mandelbulb, with its heuristic estimate labelled as such.
- **Your own view.** Nine presets including an affine tree, cut, views, export, link.

Conventions: a map is `[a11 … a33, t1, t2, t3]`; every classic lives in the unit cube.
`engine.mjs` holds JavaScript mirrors of the shader's distance estimates, and
`tests/space.test.mjs` checks them against exact or sampled distances. Without WebGL the
page says so and the text, tables and readouts still work. Solid frames were timed only
on software rendering (about half a second each); they have not been tried on a phone.

## The applications topic

`/work/` does not use a pinned square, because its seven subjects have nothing to share
one. Each exhibit has its own figure, which stays beside its own text and leaves with
it. Every figure runs the real method:

- **How long is a coast?** Box counting on the Koch curve, a random coast, the gasket
  and a Cantor dust, with the log–log fit and the exact value; the measured length
  grows as the boxes shrink.
- **Growth by diffusion.** Diffusion-limited aggregation grown walker by walker, with a
  live mass–radius exponent (about 1.7). One walker can be followed on its way.
- **Percolation at the threshold.** Site percolation with one random number per site,
  the largest cluster, whether it crosses, and its box dimension against 91/48.
- **A strange attractor.** Two Lorenz orbits started 10⁻⁶ apart, a figure that turns by
  dragging, and the measured separation rate against the Lyapunov exponent 0.906.
- **Pictures stored as maps.** A working fractal image coder (range and domain blocks,
  eight symmetries, quantised contrast and brightness), decoded from black, noise or a
  letter, at the original size or twice it, with honest byte counts and PSNR. A third
  choice cuts the picture into blocks of several sizes (a quadtree).
- **An order for the plane.** Hilbert, Z-order and row order compared on range queries:
  runs under a movable window, averages over all positions, and pages touched.
- **Mountains from one number.** Diamond–square terrain with a Hurst exponent slider,
  sea level, and a landscape that turns by dragging or slowly by itself. A second
  method, spectral synthesis, builds the surface from its power spectrum; the exponent
  measured on the landscape is shown beside the chosen one.

Numbers quoted from the literature (the DLA exponent 1.71, the site threshold 0.5927,
91/48, the Lorenz exponents and dimensions, the Hilbert constant 6) are stated as such
in the text. The node tests check the ones a short computation can reach.

## The research topics

The five research topics use the exhibit layout of `/work/`: each section has its own
figure. Every statement about current research carries one of three marks.

- **Proved**: published in a refereed journal or book, or accepted by one.
- **Preprint**: a public manuscript, usually on arXiv, not yet refereed as far as the
  book knows in November 2026.
- **Open**: no proof is known.

The topic *Open problems* adds two marks. **Ours**: an argument or a computation made
for this book, which nobody else has checked. **Formal**: an argument of this book that
the proof checker Lean accepted; no person has refereed it.

Some results of 2026 were found by AI models. Where a source says so, the page reports
it as a statement of that source, and the mark does not change: a manuscript that has
not been refereed is a Preprint, whoever wrote it.

Each page ends with a chapter called *The frontier* that lists results and open
problems with these marks. Every cited result was checked against its arXiv or journal
page when the page was written. The figures compute what they show; where a figure
measures an exponent at a finite size, its caption says so.

### Zooming in

`/zoom/` has eight exhibits:

- **Two scales.** A window that can be moved over a gasket, a Sierpiński carpet or a
  Cantor dust, a mesh inside it, and the exponent fitted in that window.
- **A sequence that hides a line.** The points 1/nᵖ: Hausdorff dimension 0, box
  dimension 1/(1 + p), Assouad dimension 1. Each row enlarges a quarter of the row above.
- **Tangents.** A carpet with two columns and three rows under magnification, at its
  thickest and its thinnest place, beside the limit picture.
- **Carpets.** An editable Bedford–McMullen pattern with its lower, Hausdorff, box and
  Assouad dimensions and its thickest and thinnest tangents.
- **The spectrum.** The Assouad spectrum of the sequence and of a carpet, with the
  exponent measured on the sequence itself.
- **Overlaps.** Fraser's three-map example on the line. With independent ratios the
  window next to 0 fills up under magnification; with dependent ratios it repeats.
- **Why Assouad asked.** The embedding theorem, with the Koch curve as a picture of the
  snowflaked interval.
- **A space that does not fit.** The Heisenberg group: a path drawn on a pad is lifted
  into a figure that turns by dragging, and the height gained is the area swept.

The node tests check the covering counts against a direct count, the box dimension and
the spectrum of the sequence against measurement, the carpet formulas against a count
of approximate squares one by one, the snowflake bounds, and the fourth-power growth of
balls in the integer Heisenberg group.

### Overlaps

`/overlaps/` has five exhibits:

- **Two maps, one parameter.** The Bernoulli convolution as a histogram with a slider
  for the ratio, checked against its exact variance and against the cases with a known
  density.
- **Two words, one point.** The tree of level-n points at the inverse golden ratio in
  exact whole-number arithmetic, with coincidences marked, and the dimension 0.9957
  from the entropy.
- **Shadows of a gasket.** The sets with digits 0, 1 and u in base 3 as shadows of a
  gasket. Kenyon's test for fractions beside a direct count of the pieces.
- **How close can two pieces come?** The smallest distance between two pieces, level by
  level, and Hochman's theorem.
- **A fat gasket.** Three maps of ratio above one half in the plane, with what is
  proved for the ratio shown.

The last chapter states the exact overlaps conjecture on the line and reports the
preprint of October 2026 that proves it.

### Projections

`/projections/` has six exhibits:

- **Shadows in almost every direction.** Marstrand's theorem on a four-corner Cantor
  set that turns under a fixed light, with the exponent measured in every direction.
- **A shadow that fades.** The Favard length of the four-corner set stage by stage,
  with the two proved bounds and lines thrown at random.
- **Sums of Cantor sets.** Sums as shadows of products: a pair of sets with a common
  base, where sums collide, and a pair without one.
- **Slices by every line.** A line that can be moved across a product of Cantor sets,
  and a search for the most crowded line.
- **Needles in every direction.** A Perron tree whose area falls as the triangles are
  cut and slid together, and the Kakeya conjecture.
- **How many directions can be special?** The bounds for exceptional directions and
  for Furstenberg sets.

### By chance

`/chance/` has six exhibits:

- **Brownian motion.** A path with a window that can be moved. The window is enlarged
  with the two different factors for time and height, and the graph and level-set
  dimensions are measured against 3/2 and 1/2.
- **The outer boundary.** A random walk, the regions it closes off, and its frontier,
  with a box count against the proved value 4/3.
- **Erasing loops.** A uniform spanning tree by Wilson's algorithm, with the branch
  between two corners and its growth exponent against 5/4.
- **Schramm's curves.** A simulated Schramm–Loewner evolution with a slider for κ, and
  a table of the lattice models that give each value.
- **A percolation interface.** The exploration path on random hexagons and its growth
  exponent against 7/4.
- **Random Cantor sets.** Mandelbrot percolation with sliders for the probability and
  the depth, the exact chance of extinction, and whether a crossing exists.

The exponents measured in these figures come from finite simulations. Each caption
says so and prints the proved value beside the measured one.

### Open problems

`/open/` has eight exhibits and a closing list of work to do. The first five work on
one question.

- **Rough graphs.** The Assouad dimension of the Weierstrass and Takagi graphs is open
  (Question 17.11.1 of Fraser's book). The figure takes a window of the graph and a
  finer mesh of columns, and finds the horizontal line that meets the most mesh
  columns. It shows the count against the count for an average line, and the number of
  squares that cover the graph inside a square window.
- **A formula.** A statement of this book, with its proof: the Assouad dimension of
  such a graph is 1 plus the growth rate of the largest number of columns, inside one
  column, on which the function takes a common value. The figure shows the tilts of
  the zoomed columns of the Takagi function, which form the set of a Bernoulli
  convolution. A table gives computed upper bounds for the Takagi function.
- **The spectrum.** A second statement of this book: the Assouad spectrum of such a
  graph rises from the box dimension and is level from θ = α on, and the quasi-Assouad
  dimension equals the Assouad dimension. The figure draws the spectrum for a chosen
  Assouad dimension inside the region of all spectra that the theorem allows.
- **Where the graph spends its time.** A third statement: the Assouad dimension is
  2 − αδ, where δ measures how evenly the heights of the zoomed pieces of the graph
  are spread. The figure shows the density of the heights, its largest value and its
  root mean square. This links the question to recent work on local times.
- **A count on a grid.** The count of columns on a slice of a zoomed column obeys a
  rule: the count of one level is the sum of two counts of the level before. On a grid
  of cells of tilt and height, a table that one step of this rule raises by at most a
  factor ρ bounds the count of every level, and the Assouad dimension is at most
  1 + log₂ ρ. The figure computes such a table in the browser. For the Takagi function
  with a = 7/10 Lean accepted the bound 1.58 (`lean/`). Finer grids, computed by
  `compute/slicecert.c`, give 1.503 for a = 0.7 and bounds within 0.003 of the box
  dimension for a = 0.8, 0.85 and 0.9. The same program bounds the Weierstrass
  function, whose zoomed columns are bent as well as tilted. A run for each short
  interval of a gives a bound for every a from 0.52 to 0.98.
  Chapter 6 uses Han Yu's construction for b = 2: when 2a is a root of a polynomial
  with k coefficients +1 and −1 and (2a)^k < 2, one level set has Hausdorff dimension
  at least 1/k and the Assouad dimension is above the box dimension. The largest such
  ratio is a = 0.54314 (k = 7); Lean accepted this case.
- **Shadows.** A square in space whose shadow collapses for a whole circle of planes,
  the example that refutes a bound asked for in Fraser's book, and the questions on
  projections that stay open.
- **Overlaps beyond the line.** A table of where the dimension formula stands for
  self-similar and self-affine sets, and the open questions.
- **Proofs written by machines.** The claims of autumn 2026 that touch this book, and
  the formal statement of the Kakeya claim read line by line.

The statements marked Ours have not been refereed. Three scripts repeat the numbers of
the first four chapters:

```sh
node scripts/fattest_slices.mjs cos 0.7 2 25 6   # counts for the Weierstrass function, about 1 GB
node scripts/takagi_bound.mjs 0.7 13 9          # upper bound for the Takagi function, some minutes
node scripts/height_density.mjs                 # densities of the heights, about 200 MB
```

The bounds of the chapter *A count on a grid* come from a program in C. It needs `gcc`
with OpenMP. The first two numbers after the name of the model are the base b and the
ratio a; for the Takagi function a second ratio gives a bound for a whole interval.

```sh
gcc -O3 -march=native -fopenmp -o slicecert compute/slicecert.c -lm
./slicecert takagi 2 0.7 0.7 6400 12800 600      # 6,400 cells of tilt, 12,800 of height: 1.517
./slicecert takagi 2 0.7 0.70025 3125 6945 400   # one bound for every a in the interval
./slicecert weier 2 0.7 10 200 4000 600          # Weierstrass: 10 digits, 200 cells of slope: 1.526
sh compute/sweep.sh 0.52 0.98 0.00025 > compute/results/takagi_sweep.tsv   # one run for each interval of a; hours
node compute/sweep_json.mjs compute/results/takagi_sweep.tsv > memory-lab/open/takagi-sweep.json
```

The folder `lean/` holds the formal proof. Its `README.md` says what is proved, what the
proof rests on and how to check it. `node compute/lean_cert.mjs 7 10 800 1600 0.002`
makes the table that Lean tests.

## The Manim film

The rendered film is `memory-lab/media/memory.mp4`, embedded in the lab. It is a
silent, captioned 1080p / 30 fps film. To render it again:

```sh
uv run python scripts/render_film.py
```

This renders the scene, creates a browser-friendly MP4 with fast-start metadata,
and extracts the poster frame. It requires FFmpeg and Manim's platform libraries.
The film uses the locally installed **STIX Two Text** and **Geist Mono** fonts; the browser
ships its own copies under their OFL license. If rendering on another machine,
install these fonts from `memory-lab/assets/` first. No LaTeX is needed.

For a quick low-resolution render during editing:

```sh
uv run manim -ql scripts/memory_film.py MemoryFilm
```

## Mathematical conventions

A spatial address `a₁a₂…aₙ` denotes
`T_a₁ ∘ T_a₂ ∘ … ∘ T_aₙ(S)`. Read left to right when zooming into a cell;
execute transformations right to left. In particular, forbidding spatial `41`
removes chronological edge **1 → 4**, not 4 → 1.

Quadrants: `1 = bottom left`, `2 = bottom right`, `3 = top left`,
`4 = top right`. Symbols supply binary coordinate bits `(0,0), (1,0), (0,1), (1,1)`.

The suffix automaton remembers the longest suffix that is a proper prefix of a
forbidden word. Transitions completing a forbidden word are rejected. States with
no infinite continuation are pruned from counts and rendering. Dead finite prefixes
therefore do not appear as surviving cells of the attractor.

At depth n the deterministic renderer fills the dyadic cylinders of length n that
have infinite legal continuations. This is a finite outer approximation, not the
infinite set. Boundary addresses need not be unique; the interactive coordinate
inspector chooses the cell above/right of a dyadic boundary (clamped at the outer
square edge). Forbidden-cell *interiors* are empty, but boundaries can survive.

The dimension is `log₂ ρ(A)`, using the maximum spectral radius of reachable
recurrent components of the suffix automaton's symbol-count matrix. This is the
separated dyadic graph-directed setting; the formula should not be applied without
qualification to overlapping IFS or unequal contraction ratios. An empty attractor
is explicitly displayed as `∅`, with no claimed dimension.

The chaos-game renderer reverses forbidden spatial words into chronological words.
Positive weights preserve graph edges, but do not imply equal visitation density.
A finite irreducible chain visits every legal finite path almost surely; a single
orbit in a reducible graph can miss components. Finite sampling cannot prove a
pattern impossible. The faint deterministic backdrop makes the distinction visible.

The Rome compiler implements the chapter's **sufficient** construction: incoming
edges from every state, reachability of non-Romes from Romes, and no non-Rome cycles.
A failure is not a claim that no other finite memoryless IFS can exist.

## Typography and visual design

The book uses the supplied `~/typecss` stylesheet, copied without modification
into `memory-lab/typeset.css`. Prose is marked `.typeset`; interactive controls opt
out with `.not-typeset`. Explicit cascade layers keep resets below the supplied
component styles, with layout rules above them.

Local STIX Two Text provides the book typography; Geist and Geist Mono are used
for controls and numerical readouts. The light paper and blue/red figure palette
is consistent across browser canvases, graphs, downloaded PNGs, and the re-rendered
Manim film. Both font families include their OFL licenses in `memory-lab/assets/`.
A print layout suppresses controls and preserves the mathematical figures.

The layout follows the order of the ideas rather than the inventory of controls. A 44px
bar holds the logo, the book's topics, and one tick per chapter. Below it the reading
column (about 38rem) carries the explanation and the figures that belong to single
chapters: symbol key, transition graph and matrix, growth chart, suffix machine, Rome
pieces, hole detective, film. The rest of the width is the plate: the square sized to
the window height, a one-line caption, the address inspector, and a three-part legend
(forbidden words, depth and overlays, dimension). Each `.step` in `index.html` declares
its scene in `data-scene`; `app.mjs` applies it when the passage reaches the upper part
of the text. A link that carries rules opens on exactly that system. Below 900px the
plate rides at the top of the screen above the text and its legend folds behind
**Controls**; a very wide, short window moves the legend beside the square.

## Source map

- `memory-lab/index.html`, `overview/app.mjs`, `overview/page.css`: the overview.
  `scripts/make_clips.sh` cuts its video files out of the film.
- `memory-lab/memory/index.html`, `app.mjs`, `page.css`: the *IFS with memory* topic.
- `memory-lab/ifs/index.html`, `app.mjs`, `engine.mjs`, `presets.mjs`: the *IFS* topic.
  `engine.mjs` holds affine maps, contraction ratios, fixed points, the chaos game,
  composite maps and addresses, and the Moran solver.
- `memory-lab/julia/index.html`, `app.mjs`, `engine.mjs`, `presets.mjs`, `page.css`: the
  *Julia & Mandelbrot* topic.
- `memory-lab/space/index.html`, `app.mjs`, `engine.mjs`, `presets.mjs`, `shaders.mjs`,
  `page.css`: the *In space* topic.
- `memory-lab/work/index.html`, `app.mjs`, `engine.mjs`: the *At work* topic.
  `engine.mjs` holds box counting, DLA, percolation clusters, the Lorenz integrator,
  Hilbert and Z-order indices with range-query measures, diamond–square terrain, and the
  fractal image coder.
- `memory-lab/zoom/index.html`, `app.mjs`, `engine.mjs`, `page.css`: the *Zooming in*
  topic. `engine.mjs` holds covering counts on the line, the sequence sets, carpets
  (dimensions, spectrum, pictures at any magnification, approximate squares), the
  overlap example, the Koch parametrisation, and the Heisenberg group.
- `memory-lab/overlaps/`, `memory-lab/projections/`, `memory-lab/chance/`: the other
  research topics, each with `index.html`, `app.mjs`, `engine.mjs` and `page.css`.
- `memory-lab/open/index.html`, `app.mjs`, `engine.mjs`, `page.css`: the *Open problems*
  topic. `engine.mjs` holds exact samples of Weierstrass-type functions, the range of
  the function on each column, the largest number of columns that one line meets, in
  the whole graph and in the fattest window, the count of squares in a window, the
  formula for the spectrum, the density of the heights, and the count on a grid
  (`sliceGrid`). `scripts/fattest_slices.mjs`, `scripts/takagi_bound.mjs` and
  `scripts/height_density.mjs` run it at greater depth. `takagi-sweep.json` holds the
  bound for each interval of the ratio a.
- `compute/slicecert.c`: the count on a grid for fine grids, for the Takagi and the
  Weierstrass function. `compute/sweep.sh` runs it over intervals of a,
  `compute/sweep_json.mjs` turns the result into the data file of the page, and
  `compute/lean_cert.mjs` makes a table of whole numbers for the Lean checker.
- `lean/Fractals/`: the formal proofs of chapters 2, 5 and 6 for the Takagi function with
  b = 2, for Lean 4 with Mathlib. `lean/README.md` describes it.
- `memory-lab/exhibit.mjs`: what the exhibit pages share: figures that are built when
  they come near the screen, a small plot, dragging to turn a figure, and `playable`,
  which gives a slider marked `data-play` a button that runs it through its range.
- `memory-lab/book.mjs`: what every topic shares. `createReading` lets the passage being
  read decide the scene (settle delay, fade, never replacing the reader's own system,
  lab memory, pinning); `trackReading` drives chapter ticks and in-page links for pages
  without a pinned figure; plus the palette.
- `memory-lab/style.css`, `typeset.css`: one stylesheet for all topics.
- `memory-lab/engine.mjs`: address geometry, suffix automata, exact counts, SCC
  spectral radius, deterministic and random rendering, Rome compilation.
- `memory-lab/presets.json`: one preset definition shared by browser and film.
- `src/fractals/model.py`: Python model for Manim; parity-tested against JavaScript.
- `scripts/memory_film.py`: the complete animated exposition.
- `SOURCES.md`: every source the book relies on, what the code takes from it, where,
  how far the source was read, and what the comparison found.
- `tests/`: mathematical checks, browser/Python parity, browser interactions.
- `artifacts/`: generated local screenshots and QA artifacts; ignored by Git.

## Checks

```sh
npm install
npm test
uv run python -m unittest discover -s tests -p 'test_*.py'
# With the local server running on port 8765 (runs every topic):
npm run test:browser
```

Browser checks use local Google Chrome at `/usr/bin/google-chrome`; set
`CHROME_PATH` for another compatible executable, and `LAB_URL` for another server
URL. Playwright is only a development dependency. The app has no runtime JavaScript
dependencies. Tests cover exact counts, asymmetric address orientation, periodic
and empty systems, random samples, the eight-map reconstruction, browser/Python
pixel parity, the square following the text on desktop and phone, the lab keeping its
world, pinning, live address tokens, memory colouring, controls, URL restoration,
overflow at four widths, and keyboard tabs. For the IFS topic they cover composition
and inversion, contraction ratios, fixed points and the rⁿ rate, the classical dimensions,
the overlap case, chaos-game points landing on the gasket, addresses, every chapter's
scene, map editing, link restoration, and navigation between topics. Each further topic
has its own pair of files, `tests/<topic>.test.mjs` for the mathematics and
`tests/browser-<topic>.mjs` for the page; the npm scripts run all of them. The overview
has `tests/browser-overview.mjs`. The tests of
the research topics check each engine function against a fact that does not depend on
it: an exact value, a proved identity or a scaling law.

## References

- R. D. Mauldin & S. C. Williams, [Hausdorff Dimension in Graph Directed
  Constructions](https://www.ams.org/tran/1988-309-02/S0002-9947-1988-0961615-4/S0002-9947-1988-0961615-4.pdf).
- M. Barnsley & A. Vince, [The Chaos Game on a General Iterated Function
  System](https://arxiv.org/abs/1005.0322).
