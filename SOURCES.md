# Sources and where the code uses them

This file lists the sources that the book relies on. For each one it says what the pages
or the code take from it, where that lives in the code, how far the source was read,
and what the comparison found. It was written on 12 November 2026.

"Full text" means that the relevant theorems, definitions and examples were read in the
paper itself. "Abstract" means that only the abstract page was read. "Secondary" means
that the statement was checked only in a later paper or survey that quotes it.

The original 12 November source comparison did not check full proofs. A historical
row that says "agrees" means that the page and code match the source. The subsequent
proof development and remote Lean replay below have a different, explicit scope.

## Proof development — 15 November 2026

The latest note is `memory-lab/open/research/deeper/index.html` (built from
`research/2026-11-15-deeper/proofs.md`), with its verification scope in
`research/2026-11-15-deeper/provenance.json`. Sources checked for it:

- **Profiles:** Fraser–Käenmäki, [arXiv:1811.00951](https://arxiv.org/abs/1811.00951), Theorem 2.1
  (upper semicontinuous profiles; finite Cantor sets `E_n(c)`; the question in their Section 4).
  Fraser's list of updates to Chapter 17 (version of 8 January 2025): Bonus question 1 is listed
  as open. The literature check of 15 November 2026 found no classification (also not in
  arXiv:2610.23295, which treats Questions 17.8.1 and 17.8.2). Absence is not proof of priority.
- **Carpets:** Banaji–Fraser–Kolossváry–Rutar, [arXiv:2401.07168](https://arxiv.org/abs/2401.07168)
  (Adv. Math. 484 (2026)): Definition 1.1, Sections 1.2–1.3, Corollary B, Corollary D, and the
  question about f(N) (Question 2.5 in the version stored here; the number differs between
  versions). No later paper on f(N) was found.
- **Zeros of sums of exponentials:** the rule of signs is classical (Laguerre; Pólya–Szegő,
  Part V). The crossings of a two-map and a three-map pressure are the solutions of a system of
  a trinomial and a four-term polynomial with real exponents. Known general bounds: 14
  (Li–Rojas–Wang, [arXiv:math/0212178](https://arxiv.org/abs/math/0212178), Theorem 1(a):
  `2^m − 2` for a trinomial and an m-term polynomial; the theorem and real-exponent definitions
  were read directly in the full text) and 62 (Koiran–Portier–Tavenas,
  [arXiv:1205.1015](https://arxiv.org/abs/1205.1015), Corollary 16, better only for many terms).
  Thus 62 is not the best available general bound in this case. The project's own bound
  for pressures is 6, and the examples have 4.
- **Fixed ambient dimension:** Wu, [arXiv:2503.21923v2](https://arxiv.org/abs/2503.21923v2),
  Theorem 1.15, gives countably many directions below min(1, dim_A F). The theorem was read
  directly. Part IV of the deeper note adds the elementary product obstruction
  dim_A F ≤ φ(θ)+φ(ψ), refuting sufficiency of that countability condition alone, and derives
  three exact special cases from the local classification. The obstruction is formalized
  for coordinate directions; the new Cantor/product realization arguments are written.

The structural note before it is
`memory-lab/open/research/structural/index.html`, with explicit verification scope in
`research/2026-11-15-structural/provenance.json`.

- **Binary profiles:** Fraser–Käenmäki, [arXiv:1811.00951v3](https://arxiv.org/abs/1811.00951v3),
  Theorem 2.1 and its proof supply the earlier upper-semicontinuous realization
  theorem and the thin-block/parabola placement idea. The new local proof uses
  distance-to-complement localization, fixed per-level cardinality, and a direct
  logarithmic gluing estimate to realize precisely the Gδ zero–one profiles.
  The {α,1} corollary additionally uses their constant-profile theorem. The
  earlier Gδ necessity method remains credited to Fraser–Miao–Troscheit §6.4.
- **Envelope combinatorics:** Seth Pettie,
  [Sharp Bounds on Davenport–Schinzel Sequences of Every Order](https://web.eecs.umich.edu/~pettie/papers/DS-JACM.pdf),
  JACM 62 (2015), gives the classical order-two bound λ₂(k)=2k−1. The local
  application combines it with the entropy lemma and a realizable extremal
  pressure family to prove the sharp 4k−2 subclass bound. The combinatorial
  theorem is not new; a short proof is included for completeness.
- **Six-map example:** `scripts/research/carpets/certify_six.py` certifies three
  transverse negative-envelope crossings using only integers and fractions.
  A rescaled derivative has four strictly negative exponential coefficients,
  ruling out further crossings by Rolle's theorem. The published carpet formula
  then gives exactly eight transitions for this example, hence f(6) ≥ 8.
  The rational computation and the written proof are not Lean formalizations.

Targeted searches on 15 November 2026 found no matching binary Gδ realization
theorem or sharp two-map-column result. This is not a proof of novelty or priority.
At that stage the general profile characterization remained open; the deeper note above
now supplies it. The exact f(N) for N ≥ 6 remains open here.

The complete written arguments and interactive illustrations are in
`memory-lab/open/research/contributions/index.html`. The fresh build log is
`research/2026-11-15-contributions/lean-replay.log`.

- **Carpets:** §2.1 and Corollary D of Banaji–Fraser–Kolossváry–Rutar,
  arXiv:2401.07168v4, supply the pressure partition and endpoint description.
  The existing `scripts/research/carpets/gl.py` already derives the exponential
  numerator and its n_i n_j zero bound. The new written proof uses that observation
  to obtain an initial quadratic bound, then sharpens two-map crossings using a
  binary-entropy ratio lemma. This gives f(N) ≤ N² − 5N + 8 with a modulo-3
  improvement, f(3)=f(4)=2, f(5)=6, a sharp
  floor((N−1)/2) corner count and a bound on odd transition orders. The all-k
  construction includes an inactive column and strict geometric separation.
  The six-transition five-map example is already in the paper's §2.4.2: the
  additional result for f(5) is the matching upper bound, with an alternative
  tangent-based construction supplied locally, not a claim of the first example.
  These are local, unrefereed proofs, not Lean theorems. Targeted searches of the
  question, exponential-zero argument and quantitative bounds found no prior stated
  uniform bound; this does not establish priority.
- **Projections:** all six placeholders in `lean/Fractals/Shadows.lean` were replaced.
  The Gδ necessary condition passed Lean with standard axioms only. The Baire-2
  counterexample is explained in prose. Fraser–Miao–Troscheit, *The Assouad dimension
  of randomly generated fractals*, author manuscript dated 14 June 2016, §6.4,
  already uses the Gδ superlevel argument. This source was downloaded and read;
  the method must not be claimed as new. The added formalization is direct and
  includes the finite packing/covering equivalence.
- **Fresh replay:** all 15 project modules compiled in an isolated directory with
  Lean 4.35.0 and the remote Mathlib installation. Source SHA-256 hashes and axiom
  reports are recorded. The concrete Takagi table additionally uses native_decide;
  its bound is 1 + log₂(1.4882), not merely the rounded 1.58. General-base, cosine,
  density and spectrum claims are outside these Lean modules.
- **Cross-checks:** `transition_bounds.py` exhausts 22,995 active-map allocations
  through N=30 using integers and checks exact cancellation cases using rational
  logarithmic parameters. `proof_checks.py` independently differentiates pressures
  and checks geometric realizations at high precision. These calculations support
  the written proof but are not interval certificates of floating roots.


## Additions of 3 December 2026 to the proof note

Theorem 9, Theorem 10 and Proposition E are in `research/2026-11-15-deeper/proofs.md`
(IV.5, IV.6 and II.3). The problem list is `research/2026-12-03-problems/problems.md`.
Sources checked for them, in the TeX source of the arXiv versions:

- **Hochman**, [arXiv:1212.1873](https://arxiv.org/abs/1212.1873) (Annals of Mathematics 180
  (2014), 773–822): Theorem 2.8, the inverse theorem for entropy on the line in the form "if
  most components of μ are not (ε, m)-uniform and `H_n(ν) > ε`, then
  `H_n(μ ∗ ν) ≥ H_n(μ) + δ`", and the definitions of components and of `H_n`. This is the
  tool of Theorem 9.
- **Fraser–Howroyd–Yu**, [arXiv:1802.03324](https://arxiv.org/abs/1802.03324) (Math. Z. 293
  (2019)): Corollary 2.4 (`dim_A F < dim_A (F + F)` for `0 < dim_A F < 1`), which is Theorem 9
  for a product `A × A`; Theorem 2.1 (two sets, upper box dimension).
- **Wu**, [arXiv:2503.21923v2](https://arxiv.org/abs/2503.21923v2): Theorem 1.15 (at most
  countably many exceptional directions).
- **Falconer**, [arXiv:2602.22002](https://arxiv.org/abs/2602.22002) (survey): the sentence
  that at most one direction has `dim_A` of the projection below half of `dim_A E`. So the
  pair bound of Proposition 5 is known, and the pages do not call it ours.
- **Fraser**, [arXiv:2605.20412](https://arxiv.org/abs/2605.20412), Section 4.1: the same fact
  for the upper box dimension, called "a well-known folklore result".
- **Orponen**, [arXiv:1504.07189](https://arxiv.org/abs/1504.07189), introduction: the
  description of the three-direction step in Bourgain's discretized projection theorem, and
  the four corners Cantor set with three small projections. Bourgain's paper was not read.
- **Anttila–Fraser**, [arXiv:2610.26119](https://arxiv.org/abs/2610.26119), introduction: the
  sentence that the only results on Assouad dimensions of sumsets known to the authors are
  Corollary 2.4 above and the general projection theorems.

Literature search of 3 December 2026: no statement of Theorem 9 or 10 and no condition on
three or more directions for the Assouad dimension was found (arXiv metadata searches, every
title of the 278 arXiv records that mention "Assouad", zbMATH Open, OpenAlex, and the papers
that cite four of the sources above). Not checked: Bourgain 2010 and Dyatlov–Zahl in the
original, MathSciNet, full text across arXiv. Absence is not proof of priority.

The problem list quotes further sources. Their statements were read on the arXiv pages on
2 and 3 December 2026: Banaji–Fraser–Kolossváry–Rutar, arXiv:2401.07168v4, Question 2.5;
Falconer–Fraser–Käenmäki, arXiv:2606.28830, Question 2.12; Selmi, arXiv:2610.23295. The
number 1.3402 in Problem A2 is a floating-point result of this project, not a proved bound.

## Part V of the proof note (local profiles), 3 December 2026

A project agent read these statements in the sources (arXiv TeX or PDF) on 3 December 2026.

- **Katz–Tao**, [arXiv:math/9906097](https://arxiv.org/abs/math/9906097) (Math. Res. Lett. 6
  (1999), 625–630): Theorem 1.1, the bounds `N^{2−1/6}` and, with `a + 2b`, `N^{2−1/4}`; the
  example with digits in `{0, 1, 3}` that gives `log 6/log 3`. Used in Corollary 13.
- **Katz–Tao**, [arXiv:math/0102135](https://arxiv.org/abs/math/0102135) (J. Anal. Math. 87
  (2002)): Definition 3.1 of `SD(R, α)`; not used in a proof.
- **Green–Ruzsa**, [arXiv:1712.02108](https://arxiv.org/abs/1712.02108) (Period. Math. Hungar.
  78 (2019)): Conjecture 3 (the form of the arithmetic Kakeya conjecture in V.3); the
  sentence of the abstract on Besicovitch sets; Theorem 1.1 lists five equivalent forms, none
  with fractal sets.
- **Lemm**, [arXiv:1404.3745](https://arxiv.org/abs/1404.3745) (Proc. AMS 143 (2015)):
  Theorem 2.1, the lower bound 1.77898 (numerical).
- **Tao**, [arXiv:2511.15135](https://arxiv.org/abs/2511.15135): Theorem 1.3 (entropy form;
  a fourth rational slope). Preprint; proof not checked.
- **Farnamfar**, [arXiv:2611.19594](https://arxiv.org/abs/2611.19594): claims an upper bound
  near 1.8263 from a computer search. Preprint of 14 November 2026; not checked.
- **Bugeaud–Laurent**, [arXiv:math/0406064](https://arxiv.org/abs/math/0406064) (Ann. Inst.
  Fourier 55 (2005)): Definition 1.1 of `ŵ_n`; Theorems 2.3–2.5 (`ŵ_n = n` almost everywhere,
  after Bugeaud 2000; `ŵ_n ≤ 2n − 1` for transcendental numbers, after Davenport–Schmidt 1969).
  The two original papers were not read.
- **Poëls**, [arXiv:2405.07219](https://arxiv.org/abs/2405.07219): Theorem 1.1
  (`ŵ_n ≤ 2n − 2` for `n ≥ 4`), and the sentence that for `n ≥ 3` it is still open whether
  `ŵ_n(ξ) > n` can occur.
- **Fraser–Orponen**, [arXiv:1509.01128](https://arxiv.org/abs/1509.01128) (Proc. LMS 114
  (2017)), and **Fraser**, [arXiv:2605.20412](https://arxiv.org/abs/2605.20412), Theorem 2.5:
  their proofs bound the shadow of the part of the set in a ball. These are the nearest
  earlier statements to Proposition 11.
- **Cowen-Breen and co-authors**, [arXiv:2011.07056](https://arxiv.org/abs/2011.07056):
  forms of the arithmetic Kakeya conjecture with box and packing dimensions of sets that
  contain progressions.
- **Conlon–Lim**, [arXiv:2212.10128](https://arxiv.org/abs/2212.10128) (Bull. LMS 55 (2023)):
  Theorem 1.1; the sets of Konyagin and Łaba (Israel J. Math. 152 (2006)), which are the digit
  sets of V.5.

Literature search for Part V: no definition of the local profile, no statement of Theorem 12,
no paper that connects the Assouad dimension with sums-differences, the arithmetic Kakeya
conjecture or sums of dilates, and nothing on four projections that uses algebraic or
Diophantine properties of the cross-ratio. Not checked: whether the proofs of Orponen (2021)
and of Wu give bounds for the local profile; MathSciNet; full text across arXiv. Absence is
not proof of priority.

## Sources for Part VII of the proof note, 3 December 2026

Theorem 23 applies Theorem 1.11 on dynamically driven convolutions. The proof checks the circle-rotation hypotheses and the required exponential separation for every direction outside the chosen number field. [Shmerkin](https://arxiv.org/abs/1609.07802)

Corollary 26a uses Theorem 2.4 and Proposition 7.1 of Fraser and Orponen. Their Section 6 gives the earlier sparse-series construction underlying the commensurable case. [Fraser and Orponen](https://arxiv.org/abs/1509.01128)

Proposition 26 uses the weak separation criterion on the line for commensurable homogeneous ratios and Theorem 2.1 on sums of self-similar sets for multiplicatively independent ratios. [Fraser, Henderson, Olson and Robinson](https://arxiv.org/abs/1404.1016) · [Anttila and Fraser](https://arxiv.org/abs/2610.26119)

Theorem 24 uses the spectrum formula and the lower-envelope transition count from the original carpet paper. The binary–ternary upper bound is the project's computer-assisted argument in Part VII. [Banaji, Fraser, Kolossváry and Rutar](https://arxiv.org/abs/2401.07168)

## Research update — 2 December 2026

Papers that appeared between 27 October and 2 December 2026, and what the pages now
take from them. No PDF of these papers is stored in the repository.

| Source | Scope read | Update |
|---|---|---|
| Rapaport, arXiv:2612.02048v1 | Source: abstract, introduction, Theorems 1.1 and 1.3 | Dimension formula min{d, affinity dimension} for diagonal systems with no exact overlap on any coordinate and with coordinates of different factor sizes. The measure version assumes one common linear part. The paper calls the conjecture on the line resolved; the book keeps the mark Preprint. Added to `/overlaps/` (text and list) and to the catalogue. |
| Kittle–Kogler, arXiv:2611.17277v1 | Source: abstract, introduction, Theorems 1.1 to 1.3, Corollary 1.4, the statement on the contribution of a model | A self-similar measure with a density has a density in L^p for some p > 1 (every dimension). Continuous density of the Bernoulli convolution for λ = 1 − 1/n, n ≥ 588. The repository github.com/ckkogler/lpselfsimilar-lean exists and is public; it was not built. Added to `/overlaps/` and `/open/#machines`. |
| Kulkarni, arXiv:2611.41538v1 | Abstract | Sticky Kakeya sets in dimension n ≥ 5 have Hausdorff dimension at least 0.60376707287 n + O(1). The abstract says that the OpenAI manuscript on local smoothing resolves the Kakeya conjecture; the pages report this as the view of the author. |
| Altaf, arXiv:2611.30622v1 | Abstract | Kakeya sets in ℝ^d whose δ-neighbourhoods have measure at most a constant times \|log δ\|^−(d−1). Added beside Keich's bound in the plane. |
| Joseph–Keleti–Kökényesi–Máthé–Schmidt, arXiv:2611.21316v1 | Abstract | A continuous motion of a needle whose centre covers a bounded set up to area ε while the other points sweep area below ε. Added as an aside to the Kakeya exhibit. |
| Małysz, arXiv:2611.33516v2 | Abstract | Common Hausdorff and box dimension of every linear image of the graph of a vector-valued affine fractal interpolation function with positive vertical factors. Added to the list of `/projections/` and named in `/data/#interpolate`. |
| Falconer, arXiv:2602.22002v1; Bright–Taylor, arXiv:2611.18250v1 | Abstracts | Two surveys, added to the reading list of `/projections/`. |
| Sienicki–Sienicki, arXiv:2608.14673v3 | Abstract | An audit by people of 18 reviews of the ten results that OpenAI announced on 1 August 2026. It does not cover the manuscripts of the autumn. Added to `/open/#machines`. |
| Bihan, arXiv:2611.12613 | Abstract only | A Budan–Fourier rule for functions with positive Wronskians. Our scan (`scripts/research/carpets/budan_fourier_probe.py`) uses our own reading of the rule and is not a proof; see Part III of the note at `/open/research/deeper/`. |

Checked and not changed: Fraser's list of open problems still carries the date 8 January
2025; the repository `openai/math` added no manuscript on fractal geometry on 23 and 24
November 2026; no paper found in this window treats projection profiles of the Assouad
dimension, the number of phase transitions of carpets, or the Assouad dimension of Takagi
graphs above the classical boundary.

## Research update — 15 November 2026

This dated addition supersedes the older rows where noted. The new guide is
`memory-lab/open/research/`; its structured catalogue records the question, progress,
remaining obstruction, and sources separately. The archive at
`research/2026-11-15-open-problems/manifest.json` records 38 PDF downloads with URLs,
hashes and extracted first-page headers. Full searchable texts are beside the manifest;
PDFs are served from `memory-lab/open/research/papers/`. Relevant statements,
hypotheses and selected proof steps were read; this is not a full proof verification.

| Source | Scope read | Update |
|---|---|---|
| Jiang, arXiv:2502.01140v2 | Abstract and main statements | Takagi Assouad dimension 1 for a ≤ 1/b, including the classical boundary. Does not solve ab > 1. Added to open/zoom and the parameter explorer. |
| Shah–Jha, arXiv:2609.39524v1 | Definitions §2.3, Theorems 4.2/5.1/5.2, selected proof steps and examples | Theorem 4.2 is false as stated: the zero interpolation data below give a counterexample. Specialized lower bounds are not adopted. Classical boundary spectrum was already implied by Jiang. |
| Chrontsios Garitsis, arXiv:2608.11145v2 | Main theorems and assumptions | A < 2 for cosine and tent, integer b and ab > 1. General periodic waves require the positive-difference condition. Theorem 1.4 is relevant prior art on small level sets. |
| Imkeller–Menoukeu Pamen–Proske, arXiv:2107.07185v4 | Theorems 4.18/4.23 and their setup | The a.e.-parameter result concerns a particular drift-corrected curve. No uniform L² estimate across every zoom is stated. The new heatmap uses common height coordinates and physical density units, not per-row rescaling. |
| Yu–Selmi–Liu–Liang, arXiv:2610.37477v1 | Main statements and Questions 6.1–6.3 | Partial bounds, not a complete evaluation of the rough-graph dimension. Local formulas retain their separate unrefereed/formal scopes. |
| Kittle–Kogler 2610.10511; Wu 2503.21923v2; Selmi 2610.23295; Falconer–Fraser–Käenmäki 2606.28830 | Relevant theorem statements and scope | Retain preprint status; distinguish line/general rotations, countable/zero-dimensional exceptions, and bounded/unbounded projection counterexamples. |
| Bárány–Käenmäki–Kolossváry 2607.14740; Li–Pan–Zhang 2610.15485; Käenmäki–Prokaj–Simon–Troscheit 2611.09066 | Hypotheses, main statements and open questions | Explicitly state upper box dimension ≤ 1 and matrix hypotheses for the existence result. Separate separation-free projection theorem from SOSC dimension equalities. Markov extension remains open in the checked paper. |
| Banaji et al. 2401.07168, published 2026; Jordan et al. 2609.35092 | Main statements and further questions | “Number of corners” corrected to number of non-analytic points; higher-order transitions count. Assouad spectrum of sets and multifractal spectra of measures are distinct. |
| Marshall 2509.02882v2; Chang–Shmerkin–Suomala 2512.17753, published GAFA 2026 | Relevant statements; publication page | Deterministic bound is n^(−1/5+ε), ε > 0. Sharp almost-sure random-set results do not give the deterministic rate. |
| CoolRmal/FavardLength | README, Challenge, Solution and comparator configuration | Reports exponent 0.2500912, with standard-axiom checks. Statement inspected, no local rebuild/dependency audit; explicitly a reported formal improvement. |
| Hansen–Manolescu 2611.00425; Zhou 2409.03235v7 | Main statements and scope; claim/version page | q=4 full-plane CLE4 is identified; ordinary q=1 bond percolation identification remains conjectural in Hansen–Manolescu. Zhou’s separate SLE6 claim stays labelled as a claim. |
| Arikök et al. 2610.40520; Krachun–Panagiotis 2310.17299 | Main statements and publication metadata | Quantitative sub-ballisticity added, with lattice-specific n/exp(c log* n) and n/log n bounds; neither proves SLE8/3. |
| Dembo–Junge 2610.37625 | Abstract and main results | Replace stale “only rigorous result” wording. Shape exclusion and boundary-edge growth do not determine DLA’s exponent; finite lattice-cluster Hausdorff dimension is not a mass–radius exponent. |
| OpenAI math families 073/079/098/148/153 | Current catalogue, history and available formalization scope documents | Claims and listed formal scope confirmed; proofs not rebuilt. Replace universal assertions about absence of external review with the limits of this targeted search. |

### Explicit counterexample to Shah–Jha Theorem 4.2

In equation (2.4), take nodes (0, 1/2, 1), interpolation values (0, 0, 0),
N = 2 and constant scaling α = 2^(−1/2). Then h = b = 0 and the unique
interpolation function is f = 0. Its graph is a horizontal segment with lower box
dimension D_* = 1 and Assouad θ-spectrum 1. The theorem's stated inequality
N^(−1) < ‖α‖∞ < N^(1−D_*) holds. With γ = 1/2 and θ = 1/4 it predicts
dimension at least 1 + θ(1−γ)/(1−θ) = 7/6, a contradiction.

This is an audit finding from this session, not an external erratum. It invalidates
the general theorem as written; it does not independently disprove each specialized
Weierstrass/Takagi assertion. At a = .6 the specialized lower bound also conflicts
with local floating-point estimates. At a = .7 it conflicts with the fine-grid
estimate 1.503 but **not** the documented Lean certificate 1.58. Example 5.1 also
mixes λ=.6,N=3 with values appropriate to λ=.5; that example error alone would
not invalidate a theorem.

### Verification of the project additions

The new numerical engine checks probability conservation, reflection symmetry,
monotonicity of L²/peak estimates under nested bin refinement, and the separation
between an exact algebraic parameter and its rounded neighbors. Browser checks
exercise controls, filters, offline PDFs and chapter anchors, no-JavaScript reading,
print filtering, and desktop/mobile overflow. The catalogue and prose remain
readable without JavaScript. No theorem is certified by these UI/numerical tests.

## Zooming in (`/zoom/`)

| Source | What the page or code takes from it | Where in the code | How far read | Result |
|---|---|---|---|---|
| Fraser and Yu, *New dimension spectra*, Adv. Math. 329 (2018), arXiv:1610.02334 | Definition of the Assouad spectrum; the bounds box ≤ spectrum ≤ min{box/(1−θ), Assouad}; the spectrum of the sequence 1/nᵖ (Corollary 6.4) | `zoom/engine.mjs`: `sequenceSpectrum`, `sequenceTransition`, `measuredSequenceSpectrum`; `tests/zoom.test.mjs` compares the formula with a covering count on the set | Full text (Sections 3 and 6) | Agrees |
| Fraser and Yu, *Assouad type spectra for some fractal families*, Indiana Univ. Math. J. 67 (2018), arXiv:1611.08857 | The four dimensions of a Bedford–McMullen carpet (Theorem 3.1) and its spectrum (Theorem 3.3), for m columns and n rows with m < n | `carpetDimensions`, `carpetSpectrum`; the tests count approximate squares one by one (`countApproximateSquares`) and recover the spectrum from the count | Full text (Section 3) | Agrees. The summary that the user pasted had rows and columns mixed up; the code follows the paper |
| Mackay, Conform. Geom. Dyn. 15 (2011); Fraser, Trans. AMS 366 (2014); Bedford 1984; McMullen 1984 | Assouad, lower, box and Hausdorff dimension of carpets | `carpetDimensions` | Secondary (as collected in Fraser and Yu, Theorem 3.1) | Agrees |
| Fraser, *Assouad type dimensions and homogeneity of fractals*, Trans. AMS 366 (2014), arXiv:1301.2934 | The example x ↦ αx, βx, γx + 1 − γ with Assouad dimension 1 (Section 3.1); equal dimensions under the open set condition | `rasterOverlap`, `overlapShare`, `nearCoincidences`, `similarityDimension` | Parts (Section 3.1, Section 2) | Agrees |
| Fraser, Henderson, Olson and Robinson, Adv. Math. 273 (2015), arXiv:1404.1016 | The rule with two cases on the line (Theorem 1.3); the definition of weak separation; failure of the rule in the plane | Text only; the figure of chapter 6 shows the mechanism | Full text (Sections 1 and 4) | Agrees |
| Käenmäki, Ojala and Rossi, IMRN 2018, arXiv:1607.02244; Furstenberg 2008; Fraser, arXiv:1703.06900 (Theorem 1.3) | The Assouad dimension is the largest Hausdorff dimension of a weak tangent, for closed sets | Text; `rasterCarpet` and `rasterProduct` draw the tangents of a carpet | Parts (the statement and its attribution) | Agrees |
| Banaji, Fraser, Kolossváry and Rutar, Adv. Math. 484 (2026), arXiv:2401.07168 | Spectra of Gatzouras–Lalley carpets can be smooth, strictly concave, or have many non-analytic phase transitions | Text only | Parts (definitions, main theorem, corollaries) | Corrected: the page now describes these carpets correctly (columns and cells of unequal size) |
| Fraser and Stuart, Math. Z. 312 (2026), arXiv:2203.04943 | Parabolic Julia sets: Assouad dimension max{1, h}, lower dimension min{1, h}; Cremer points | Text; one test pins that their sequence formula is `sequenceSpectrum` with p = 1/q | Parts (definition, Theorem 3.2) | Corrected: the page now gives the definition of a parabolic rational map and the lower dimension |
| Anttila and Fraser, arXiv:2610.26119 (October 2026) | Assouad dimension 1 for sums of self-similar sets; shadows of carpets | Text only | Full text (Section 2) | Corrected. The page said the carpet result covers the carpets of chapter 4. It needs three conditions, and the 2 × 4 grid fails one of them. The page now states the conditions |
| Falconer, Fraser and Käenmäki, arXiv:2606.28830 (June 2026) | No Marstrand theorem for the Assouad spectrum; almost sure bounds | Text only | Parts (Section 2) | Corrected. The counterexamples are unbounded sets, and the bounded case is open. The page now says so and gives the upper bound |
| Feng and Fraser, arXiv:2601.05439 (January 2026) | Typical graphs: spectrum min{2, 2 − (α−θ)/(1−θ)}; a space where the spectrum is 1 and the Assouad dimension is 2 | Text only | Full text (statements) | Agrees |
| Yu, Selmi, Liu and Liang, arXiv:2610.37477 (October 2026) | Lower bound for graphs through level sets | Text only | Parts (first 100,000 characters) | Softened: the bounds for Weierstrass and Takagi functions depend on level sets that the paper does not compute |
| Anttila, Bárány and Käenmäki, Ergodic Theory Dynam. Systems 44 (2024), arXiv:2305.08181 | The classical Takagi function has Assouad dimension below 2 | Text only | Parts (statements) | Was missing. The page quoted a conjecture of Han Yu that this result disproves for base 2 |
| Han Yu, Monatsh. Math. 192 (2020), arXiv:1611.04172 | Takagi functions with base above 2 whose Assouad dimension exceeds the box dimension; Conjecture 2.2 | Text only | Parts (Theorem 1.1, Conjecture 2.2) | Agrees |
| Selmi, arXiv:2610.23295 (October 2026) | A square in space has a one-parameter family of exceptional planes | Text only | Full text (statements) | Agrees |
| Wu, arXiv:2503.21923 (2025); Orponen, Proc. London Math. Soc. (2021), arXiv:1902.04993 | Lower bound for shadows, with countably many or a dimension-zero set of exceptions | Text only | Abstract | Agrees |
| Assouad, Bull. Soc. Math. France 111 (1983); Naor and Neiman, Rev. Mat. Iberoam. 28 (2012), arXiv:1012.2307; Pansu 1989; Semmes 1996; Lang and Plaut 2001 | The embedding theorem; the Heisenberg group does not embed; the open question | `kochPoint`, `snowflakeRatio` (the snowflake), `heisenbergProduct`, `lift`, `verticalDistance`, `heisenbergBalls`; the tests check the bounds 0.48 and 1.02, and the fourth-power growth of balls | Secondary (the introduction of Naor and Neiman) | Agrees |
| García, Hare and Mendivil (as Theorem 6.1 in Fraser and Yu) | A decreasing sequence with decreasing gaps has Assouad dimension 0 or 1 | Text only | Secondary | Was missing; added |
| Gupta, Krauthgamer and Lee 2003; Krauthgamer and Lee 2004 | The doubling dimension in computer science | Text only | Secondary | Agrees |
| Fraser, *Assouad Dimension and Fractal Geometry*, Cambridge University Press (2020) | Background; Questions 17.8.1 and 17.11.1 | — | Chapter 17 checked from the author’s January 2025 update; full book not read | Question statements compared with the November 2026 papers; see the new research guide |

## Projections (`/projections/`)

| Source | What the page or code takes from it | Where in the code | How far read | Result |
|---|---|---|---|---|
| Marstrand 1954 | Projection theorem; slices on almost every line | `projections/engine.mjs`: `shadowCounts`; test "Marstrand" | Secondary (Mattila's survey, Shmerkin's introduction) | Agrees |
| Besicovitch (projections of sets of finite length) | Zero length in two directions gives zero length in almost every direction | Text only | Secondary (Nazarov, Peres and Volberg) | Agrees |
| Nazarov, Peres and Volberg, arXiv:0801.2942 | Favard length of stage n is at most C·n^(δ−1/6); the Buffon needle reading; the rate is an open problem | `favardLengths`, `randomLine`, `lineHits`; guide slope −1/6 in `app.mjs` | Full text | Agrees |
| Bateman and Volberg, arXiv:0807.2953 | Lower bound c·log n / n | Guide slope −1 | Abstract | Agrees |
| Peres and Solomyak 2002 | Earlier upper bound; the expected Favard length of the random version has order 1/n | Text only | Secondary | Agrees |
| Marshall, arXiv:2509.02882 (2025, second version August 2026) | Upper bound n^(−1/5+ε), ε > 0, for the four-corner set | Text and results list | Abstract and first part | Was missing; added as Preprint |
| Kenyon; Lagarias and Wang | An irrational slope gives a shadow of length zero | New test on the slopes 1/8, 2/3 and 1 | Secondary | Was missing; added |
| Peres and Shmerkin, Ergodic Theory Dynam. Systems 29 (2009), arXiv:0705.2628 | Dimension of sums of self-similar sets | `shadowCounts`; test "sums" | Full text | Corrected. The page gave a condition that the paper does not state |
| Hochman and Shmerkin, Ann. of Math. 175 (2012), arXiv:0910.1956 | Sums of sets invariant under multiplication by m and by n | Theorem box; test "sums" | First 100,000 characters | Agrees |
| Shmerkin, Ann. of Math. (2019), arXiv:1609.07802; Wu, Ann. of Math. (2019), arXiv:1609.08053 | The slice bound for every line | `sliceCounts`, `crowdedLine`; test "slices" | Parts; abstract | Agrees |
| Anttila and Fraser, arXiv:2610.26119 | Assouad dimension of sums and of shadows of carpets | Text only | Full text | Agrees; sharpened |
| Falconer, Fraser and Käenmäki, arXiv:2606.28830 | No almost sure value for the Assouad spectrum | Results list | First 100,000 characters | Softened: the examples are unbounded sets |
| Keich 1999 | Area of thickened Kakeya sets of order 1/log(1/δ) | Text only | Abstract | Agrees |
| Wang and Zahl, arXiv:2502.17655; Guth, Wang and Zahl, arXiv:2601.14411 | The Kakeya conjecture in three dimensions | Text only | Abstract pages | Agrees. The first is still a preprint; the second is to appear in Mathematika |
| Manuscripts released by OpenAI in the autumn of 2026 | Claims for four dimensions and for local smoothing | Text and results list | News reports and the front page of the repository | Corrected: the page gave a wrong date and one article for two separate announcements |
| Ren and Wang, arXiv:2308.08819 | Furstenberg sets and exceptional directions in the plane | `furstenbergBound`, `elementaryFurstenbergBound`, `exceptionalBounds`; test "bounds" | First 100,000 characters | Agrees; still a preprint |
| Orponen and Shmerkin (two papers) | Earlier bounds | Text only | Abstract pages | Agrees |
| Kaufman 1968, Falconer 1982, Peres and Schlag 2000, Bourgain 2010 | Earlier bounds for exceptional directions | `exceptionalBounds` | Secondary (Ren and Wang, Mattila's survey) | Agrees |
| Davies 1971, Wolff 1995, Katz, Łaba and Tao 2000, Katz and Zahl 2019, Fefferman 1971, Dvir | History of the Kakeya problem | Text only | Secondary | Agrees; one sentence reworded |
| The bound α^(2k) + 2(1 − α) for the Perron tree | Area bound | `treeBound`; test "Perron tree" | No source opened | Could not check against a source; the test confirms it on a grid of values |

One more correction came from the code, not from a source. The page said that four directions keep the full shadow of the four-corner set. The count was wrong: other rational slopes keep part of the shadow. A new test pins the values for the slopes 1/8, 2/3 and 1.

## By chance (`/chance/`)

| Source | What the page or code takes from it | Where in the code | How far read | Result |
|---|---|---|---|---|
| Taylor 1953 and 1955 | Path dimension 2, graph 3/2, zero set 1/2 | `chance/engine.mjs`: `graphBoxCounts`, `levelBoxCounts`; tests | Secondary | Agrees |
| Lawler, Schramm and Werner, Math. Res. Lett. 8 (2001) | Frontier 4/3, cut points 3/4, pioneer points 7/4 | `frontierOf`; frontier test | Full text | Agrees |
| Wilson 1996 | The algorithm for uniform spanning trees | `wilson`; tests on small grids against the exact number of trees | Not opened | The algorithm is tested, the source was not read |
| Kenyon, Acta Math. (2000) | The exponent 5/4 | `meanBranchLength`; test | Parts (Theorem 3) | Corrected: the page now says what the theorem measures |
| Lawler, Schramm and Werner, Ann. Probab. 32 (2004) | Limits for loop-erased walks and spanning trees | `slePhase`; text | Abstract | Agrees |
| Lawler and Viklund, Duke Math. J. 170 (2021) | The number of steps of the loop-erased walk converges as well | Text only | Abstract | Was missing; added |
| Kager, Nienhuis and Kadanoff, arXiv:math-ph/0309006 | The Loewner equation with the factor 2, the slit map, exact slit solutions | `loewnerTraceAt`; three tests against exact solutions | Parts | Agrees |
| Rohde and Schramm, Ann. of Math. 161 (2005); Beffara, Ann. Probab. 36 (2008) | Phases of the curve; dimension min(2, 1 + κ/8) | `slePhase`, `sleDimension`; tests | Abstracts | Agrees |
| The law of the time at which a boundary point is cut off | Used as an exact value in a test | `swallowTime`; test | Derived by us; no source opened | Agrees with simulation; not checked against a text |
| Chelkak and co-authors (arXiv:1312.0533); Schramm and Sheffield; Lawler, Schramm and Werner (restriction) | Rows of the table of lattice models | Table in the text | Abstracts | Agrees |
| Smirnov 2001; Camia and Newman | Conformal invariance of percolation on the triangular lattice | `explorationPath`; tests | Abstract; Smirnov's paper not opened | Agrees |
| Smirnov and Werner, Math. Res. Lett. 8 (2001); Lawler, Schramm and Werner (one arm) | Exponents 1/4 and 5/48 | Text only | Full text; parts | Agrees |
| Chayes, Chayes and Durrett, Probab. Theory Related Fields 77 (1988) | Mandelbrot percolation: extinction, dimension, threshold | `extinctionProbability`, `percolationDimension`, `leftCluster`; tests | Full text of Section 1 | Corrected twice: the credit for the dimension, and a sharper proved bound for the threshold |
| Don, Random Structures Algorithms 47 (2015) | Bounds for the critical value | Text; `leftCluster` | Parts | Agrees |
| Rams and Simon, Ergodic Theory Dynam. Systems 35 (2015) | Every shadow holds an interval | Text only | Abstract | Year and wording corrected |
| Nolin, Qian, Sun and Zhuang, arXiv:2309.05050 | The backbone exponent 0.35666683671288… and its equation | New: `backboneEquation`, `backboneExponent`; new test | Parts (Theorems 1.1 and 1.2) | Agrees; the engine now solves the equation and a test pins the digits |
| Wang Zhou, arXiv:2409.03235 | A claimed limit for bond percolation on the square lattice | Text only | Abstract and version history | Context added: an earlier manuscript with the same claim was marked preliminary, and a paper of October 2026 still calls the limit conjectural |
| Duminil-Copin and co-authors, arXiv:2012.11672; Hansen and Manolescu, arXiv:2611.00425 | Steps toward the same limit on other lattices | Text only | Abstracts | Was missing; added as Preprint |
| Kozma; Wilson, Phys. Rev. E 82 (2010); Shiraishi | The loop-erased walk in three dimensions | Text only | Abstract; parts | Corrected. The page said that no exact value has been conjectured. The value 13/8 was conjectured in 2001; it does not fit the estimate 1.62400 ± 0.00005 |
| Duplantier and Sheffield; Gwynne and Miller; Ding and Gwynne; Kesten 1987; Duminil-Copin and Smirnov | Items of the results list | Text only | Abstracts or secondary | Agrees |

## Overlaps (`/overlaps/`)

| Source | What the page or code takes from it | Where in the code | How far read | Result |
|---|---|---|---|---|
| Kittle and Kogler, arXiv:2610.10511 (October 2026) | The theorem on the line, the sketch of its proof, how the proof was found, the Lean formalization, the independent proof | Text only | First 100,000 characters and the bibliography | Corrected twice. The preprint says only that an independent proof was announced in the repository `openai/math` as paper 148; the page had attributed it to "a model of OpenAI". The condition for higher dimensions is now the preprint's own |
| Varjú, survey arXiv:1608.04210 | Jessen–Wintner, Wintner, Erdős, Garsia, Solomyak, Shmerkin, Hochman's formula for algebraic λ | `overlaps/engine.mjs`: `bernoulliHistogram`, `overlapTable`, `minGapsExact`; tests "Wintner" and "Garsia" | Full text | Agrees |
| Varjú, survey arXiv:2509.22042 | Statement of the conjecture; Rapaport's hypothesis | Text only | Full text | Corrected: Rapaport's theorem assumes that there are no exact overlaps, and the page now says so |
| Hochman, Ann. of Math. 180 (2014), arXiv:1212.1873 | The smallest distance Δₙ; the theorem; the algebraic case; shadows of the gasket | `minGaps`, `minGapsRational`, `minGapsExact`; gap tests | First 100,000 of 161,000 characters | Agrees |
| Hochman, arXiv:1503.09043 | The fat gasket has dimension min{2, log 3 / log(1/λ)} outside a set of λ of dimension 0 | Text only | First 100,000 characters | Was missing; added |
| Shmerkin, survey arXiv:1501.00875; Kenyon 1997 | The test for rational directions of the gasket | `kenyonSeparated`, `shadowLevels`; test "Kenyon" | Section 5.2 of the survey; Kenyon's paper could not be opened | Agrees with the survey |
| Głąb and Kula, arXiv:2508.19454 | A shadow that passes the test has length 1/q | New: `shadowCover`; new test | Abstract and main statements | Was missing; added as Preprint |
| Broomhead, Montaldi and Sidorov, Nonlinearity 17 (2004), arXiv:math/0309304 | Thresholds and golden gaskets of the fat gasket | `ZERO_AREA_BELOW`, `INTERIOR_FROM`, `goldenGasketDimension`, `gasketPieceCounts`; test "fat gasket" | Full text | Agrees; their conjecture added to the open items |
| Jordan 2005; Jordan and Pollicott 2006 | Results for almost every λ | Text only | Full text; theorems | Agrees; one rounded number corrected |
| Rapaport and Varjú, Duke Math. J. 173 (2024); Shmerkin 2014; Varjú 2019 (two papers); Breuillard and Varjú 2019; Baker 2021; Bárány and Käenmäki 2021; Rapaport 2022 | Items of the results list | Text only | Introduction or abstracts | Agree |
| Bárány, Hochman and Rapaport 2019; Hochman and Rapaport 2022; Käenmäki, Prokaj, Simon and Troscheit, arXiv:2611.09066 | Self-affine sets in the plane | Text only | Abstracts | Agree |
| Alexander and Zagier 1991 | Dimension 0.9957 at the golden ratio | `overlapTable`; test "0.9957" | Secondary only | Agrees. One secondary source prints 0.995570; the exact arithmetic of the engine converges to 0.995713 |
| Kleptsyn, Pollicott and Vytnova, Adv. Math. 395 (2022) | The dimension of every Bernoulli convolution is at least 0.96399 | New test assertion | Abstract | Was missing; added |
| Feng and Feng, J. London Math. Soc. 112 (2025); Wu, arXiv:2503.21923 | Further cases of the conjecture | Text only | Abstracts | Were missing; added |

## Open problems (`/open/`)

Written on 12 November 2026. For this topic the papers were read from their arXiv source
files, so "Full text" and "Parts" refer to the TeX source and not to a shortened web
page.

| Source | What the page or code takes from it | Where in the code | How far read | Result |
|---|---|---|---|---|
| Fraser, *Assouad dimension and fractal geometry: updates on open problems*, version of 8 January 2025, on the author's home page | Which questions of Chapter 17 of his book are solved, partly solved or open; the wording of Questions 17.2.1, 17.5.2, 17.5.3, 17.8.1, 17.8.2, 17.9.1 to 17.9.4 and 17.11.1, and of the two bonus questions | Text only | Full text | Agrees. This is the first time the book's questions were read in Fraser's own words. The book itself is still not read |
| Chrontsios Garitsis, arXiv:2608.11145 (August 2026) | The Assouad dimension of the Weierstrass and Takagi graphs is below 2 for every whole number b; the level sets have Assouad dimension below 1; the final remarks with their questions; the explicit bounds for the cosine when ab ≥ π + 1 and for the Takagi function when ab ≥ 3 | Text only. The value 1.9990 for b = 5, a = 0.9 on the page was computed from the formula of the theorem on the cosine | Parts (introduction, final remarks, the two theorems with explicit bounds) | Was missing from the book. `/zoom/` listed the question as open without this result; it is added there too. A draft of chapter 5 said that the preprint gives no number. That was wrong: it gives explicit bounds, but only for ab ≥ π + 1, which excludes b = 2. The page now says this |
| Yu, Selmi, Liu and Liang, arXiv:2610.37477 (October 2026) | Theorems 1.5 and 1.7, the proof of Theorem 1.5 (2), the three open questions | Text only | Parts (Section 1, the proof of Theorem 1.5 (2), the last section) | Agrees. The proof was read because a first count of ours did not reproduce the bound. The paper is right: it uses the fact that the Assouad spectrum of a set is at least its upper box dimension |
| Anttila, Bárány and Käenmäki, Ergodic Theory Dynam. Systems 44 (2024), arXiv:2305.08181 | The formula for the Takagi function with b = 2 and the explicit bound | `scripts/takagi_bound.mjs` prints their explicit bound beside ours | Parts (introduction, statements) | Agrees. The page says only that their explicit bound is above 1.99 for the listed values, because the formula for the level n can be read in two ways that differ by one |
| Han Yu, Monatsh. Math. 192 (2020), arXiv:1611.04172 | Theorem 1.1 with the example a = (√5 + 1)/16, b = 8; the conjecture; how the proof finds the large level sets | `tests/open.test.mjs` ("Yu's example"), the preset of the first figure | Parts (statements, the section on large level sets) | Agrees. The explanation by tilts on the page matches the proof: the partial sum is flat on some columns |
| Barański, Bárány and Romanowska, Adv. Math. 265 (2014), arXiv:1309.3759 | A function of this type is piecewise smooth or its graph has box dimension D (Hu and Lau; Kaplan, Mallet-Paret and Yorke) | Text only | Introduction | Agrees |
| Fraser and Orponen, Proc. Lond. Math. Soc. 114 (2017), arXiv:1509.01128 | The lower bound for almost every direction; the self-similar set whose shadows take two values; the result and the question for dense rotations | Text only | Parts (Section 2) | Agrees |
| Fraser and Käenmäki, Proc. Amer. Math. Soc. 148 (2020), arXiv:1811.00951 | Every upper semicontinuous function of the direction occurs | Text only | Abstract | Agrees |
| García, Adv. Math. 370 (2020), arXiv:1909.03148 | The formula for self-similar sets with overlaps in higher dimensions, and the question on the shadow | Text only | Parts (introduction, statements) | Agrees |
| Selmi, arXiv:2610.23295 (October 2026) | The cube of dimension k has exceptional planes of dimension k(d − k) − 1; the case of lines is left open | The figure of chapter 3 (`#fig-square` in `open/app.mjs`) | Full text | Agrees |
| Wu, arXiv:2503.21923; Orponen (2021) | At most countably many exceptional directions in the plane | Text only | Abstract; Orponen as quoted by Selmi | Agrees. Wu's paper had no journal reference on arXiv on 12 November 2026 |
| Falconer, Fraser and Käenmäki, arXiv:2606.28830; Fraser, arXiv:2502.03926 | The question on bounded sets; the remark that Question 17.5.3 is open and known for algebraic parameters | Text only | Parts | Agrees |
| Kittle and Kogler, arXiv:2610.10511 | What the authors say about higher dimensions; the statement on the contribution of a model; the Lean formalisation | Text only | Introduction, in full | Agrees |
| Käenmäki, Prokaj, Simon and Troscheit, arXiv:2611.09066 | The abstract, the open questions, the statement on formalisation | Text only | Parts | Corrects an earlier note of ours: the paper does state that its results are formalised in Lean. The statement stands at the end of the introduction and not in the abstract |
| Li, Pan and Zhang, arXiv:2610.15485 | The dimension of self-affine measures with Zariski dense linear parts, without a separation condition | Text only | Abstract and introduction | New. A draft of our table called self-affine sets with overlaps in dimension 3 and higher open. This paper gives a formula there, so the row was removed |
| Bárány, Käenmäki and Kolossváry, arXiv:2607.14740; Banaji, Fraser, Kolossváry and Rutar, Adv. Math. 484 (2026); Varjú, arXiv:2509.22042; Fukano, arXiv:2610.40601 | One open question or one result each | Text only | Abstract; the section of questions; the questions; abstract and introduction | Agree |
| The repository `openai/math` | The number of manuscripts and the words "raw research data"; the entries 073, 074, 079, 098, 148 and 153 of the list of contents; the history of changes; the notes on the formal proofs 079 and 098; the formal statements `LocalSmoothing.lean` and `DoublingHilbert.lean`; the first pages of manuscripts 098 and 153 | The quoted Lean lines in chapter 5 | As listed, on 12 November 2026 | The statements were read. No proof was read, and no formal proof was built |
| Chrontsios Garitsis and Tyson, Math. Proc. Cambridge Philos. Soc. 180 (2026), arXiv:2309.07783 | The bound (2 − α − θ)/(1 − θ) for the spectrum of every α-Hölder graph, its sharpness, and their question whether a Weierstrass or Takagi graph reaches it; the lower bound on the oscillation of the Takagi function, which they take from Barański's survey | `open/engine.mjs`: `holderSpectrumBound`; the test of the spectrum checks that our formula with A = 2 is this bound | Parts (Section 1, the statements, the remarks after Theorem 1.2) | Agrees |
| Imkeller, Menoukeu Pamen and Proske, arXiv:2107.07185 (fourth version, September 2026) | Square-integrable local times for the Takagi function with a = 2^(−1/m), m ≥ 7, and for drifted curves for almost every a; Buczolich's result for a = 1/2; the remark on the first and second Rademacher chaos | Text only | Abstract, introduction, the two theorems | Agrees. Their curve H is a sum over all whole numbers n; the page says only that it is built like our zoomed columns, because the two definitions were not compared term by term |
| Imkeller, Menoukeu Pamen, dos Reis and Réveillac, arXiv:2009.03628 | The conjecture that their method reaches local times of the Weierstrass function | Text only | Abstract and the sentence that states the conjecture | Agrees |
| Feng and Fraser, arXiv:2601.05439 | The spectrum 2 − (α − θ)/(1 − θ) of a typical Hölder graph | The same test: our formula with A = 2 gives this value | Statements, read earlier | Agrees |
| The theorems of chapters 3 and 4 | The spectrum with one corner, the equality of the quasi-Assouad and the Assouad dimension, and the form 2 − αδ: statements and proofs of our own | `open/engine.mjs`: `graphSpectrum`, `heightDensity`, `largestShare`; tests "step 3 of the proof", "the spectrum", "the two counts agree" | No source | Not refereed. Step 3 was checked on 59 pairs of window and mesh; the two counts of chapter 4 agree within a factor 1.5 over seven levels |
| The densities of chapter 4 | Measurements of our own | `scripts/height_density.mjs` | No source | Samples at a finite depth. The finest bins hold 256 points each, which biases the largest density upward by a few per cent |
| The formula of chapter 2 | A statement and a proof of our own | `open/engine.mjs`: `fattestWindow`, `squaresInWindow`, `allTaller`; test "step 2 of the proof" | No source | Not refereed. The test checks the two-sided count of step 2 on every pair of window and mesh with tall columns, for four functions |
| The upper bounds for the Takagi function | A computation of our own | `scripts/takagi_bound.mjs` | No source | Floating-point arithmetic with stated margins; not checked by a second party |
| The theorem on tables of chapter 5, and the bound 1.58 for a = 7/10 | A statement and a proof of our own, written in Lean 4 with Mathlib | `lean/Fractals/` (six files); `compute/lean_cert.mjs` makes the table | No source | Lean 4.35.0 accepted all files on 12 November 2026. The general statement depends on the three standard axioms only. The bound 1.58 depends in addition on one run of the checker as compiled code (`native_decide`). No person has refereed the files |
| The bounds from fine grids (Takagi and Weierstrass) | Computations of our own | `compute/slicecert.c`; `open/engine.mjs`: `sliceGrid` is a second program for the same step | No source | Floating-point arithmetic. Every image of a cell is made larger by a margin far above the rounding error, and every stored number is rounded up. Checks: the script and the C program give the same numbers; the counts of single levels lie above the counts found by a direct search (tests "a count on a grid"); in Yu's example the bound stays above 2, the rate that his lower bound 4/3 for the dimension demands. Not checked by a second party. The bounds for the Weierstrass function also need the formula of chapter 2, which is not refereed |
| The bound for every a from 0.52 to 0.98 | A computation of our own: 1,840 runs, one for each interval of width 0.00025 | `compute/sweep.sh`, `compute/sweep_json.mjs`, `memory-lab/open/takagi-sweep.json` | No source | As the row above. Each run takes every image of a cell over its whole interval of a. What had to be repeated: the first runs stopped when the largest ratio had not changed for 25 steps. For a above 0.91 and for a below 0.545 the ratio rests on a plateau for longer than that, and those runs gave valid but weaker bounds. The stopping rule was changed (it now also waits until the largest entry grows at the same rate), and the pieces from 0.914 to 0.98 and from 0.52 to 0.545 were run again, the low ones with at least 1,500 steps. Below 0.545 many runs still end at the limit of 3,000 steps before the ratio has settled; a longer run would lower those bounds a little. Result: on every piece the bound is at least 0.0101 below 2 − α/2 |

The summary that the user pasted on 12 November was compared with these sources. Seven
of its statements needed a correction, and the page follows the sources.

- It lists as an open conjecture that the Assouad dimension of the shadow of a
  self-similar set is the same for almost every direction. Fraser and Orponen disproved
  this in 2017, with a self-similar set.
- It calls the Assouad dimension of overlapping self-similar sets in higher dimensions
  unclassified. García gave a formula in 2020. A finer question of his is open.
- It does not mention the preprint of August 2026 on Weierstrass graphs.
- It says that the October preprint on graphs answers Fraser's question and has one
  author. The paper has four authors and calls its answer partial.
- It gives arXiv:2505.10525 for the paper on Gatzouras–Lalley carpets. That number is
  another paper. The right number is arXiv:2401.07168.
- It calls the Kakeya conjecture in dimension 4 and higher open, and the embedding
  question open. For both there are manuscripts by AI models that claim an answer and
  have not been reviewed.
- Its dates for the formal verification of one paper are not in that paper.

Two of its statements were checked and stand: the Fields Medal of 2026 for Hong Wang
(awarded on 23 July 2026 in Philadelphia), and the statements of the three October
papers on sums, on the exact overlaps conjecture and on projections of a square.

## IFS (`/ifs/`)

| Source | What the page or code takes from it | Where in the code | How far read | Result |
|---|---|---|---|---|
| Hutchinson, Indiana Univ. Math. J. 30 (1981), 713–747 | The attractor theorem, the Hausdorff metric, the open set condition, the invariant measure | `ifs/engine.mjs`: `frame`, `fixedPoint`, `similarityDimension`; `tests/ifs.test.mjs` | Full text | Agrees. Two facts added: the theorem holds in every complete metric space, and the attractor is the closure of the fixed points of all composite maps (now also a test) |
| Moran 1946; Banach 1922 | The open set condition; the fixed-point theorem | `fixedPoint`, the orbit bound | Secondary; bibliographic record | Agrees |
| Barnsley, Ervin, Hardin and Lancaster, PNAS 83 (1986) | The collage theorem with the bound ε / (1 − r) | `perturbationBound` | Record only; the paper could not be opened | Not checked in the original. The page proves the bound in one line |
| Barnsley, *Fractals Everywhere* | The coefficients of the fern | `ifs/presets.mjs`: `fern` | Secondary (two write-ups that quote the table) | Agrees; the coefficients are now pinned by a test |
| Barnsley and Vince, Ergodic Theory Dynam. Systems 31 (2011), arXiv:1005.0322 | The chaos game works without contraction | Reading list | Full text | Agrees |
| Elton 1987; Barnsley and Demko 1985 | The orbit follows the invariant measure; the name "iterated function system" | Text only | Abstract; secondary | Agrees; the second was not checked again |

## IFS with memory (`/memory/`)

| Source | What the page or code takes from it | Where in the code | How far read | Result |
|---|---|---|---|---|
| Mauldin and Williams, Trans. AMS 309 (1988) | Dimension from the spectral radius; the largest strongly connected part decides | `memory-lab/engine.mjs`: `spectralRadius` | Full text | Agrees with Theorems 3 and 4, including the rule that a single node counts only if it has a loop |
| Bedient, Frame, Gross, Lanski and Sullivan, Fractals 18 (2010) | The Rome construction, the reduction of longer memory, the numbering of the maps | `compileRome`, `automaton`, `chronologicalMatrix` | Full text | Agrees: the paper uses the same four maps and the same order of addresses. Its worked example (dimension 1.6566) is now a test, and the engine reproduces it |
| Frame and Lanski, Fractals 7 (1999) | When a list of maps without memory exists | `compileRome` | Secondary (restated in the 2010 paper) | Agrees; the page now says "exactly when" |
| Barnsley, Elton and Hardin 1989; Lind and Marcus 1995 | Maps driven by a Markov chain; shifts of finite type | `chaosPoints`, `createWalk` | Record; secondary | Not checked again |
| Barnsley and Vince 2011 | Reading list | — | Full text | Corrected: its theorem does not cover forbidden steps, and the reading list now says so |

## Julia & Mandelbrot (`/julia/`)

| Source | What the page or code takes from it | Where in the code | How far read | Result |
|---|---|---|---|---|
| Tan Lei, Comm. Math. Phys. 134 (1990) | The two sets look alike at Misiurewicz points; the case c = i | `tests/julia.test.mjs` | Full text | Agrees. Added: the ratio at c = i is 4 + 4i, and these points are dense in the boundary. A test pins the ratio |
| Shishikura, Ann. of Math. 147 (1998), arXiv:math/9201282 | The boundary of the Mandelbrot set has dimension 2 | Table in the text | Full text | Agrees; one row added |
| McMullen 2000 | Small copies are dense in the boundary | Text only | Full text | Agrees |
| Klebanoff 2001; Brockmoeller, Scherz and Srkalovic, arXiv:2505.07138 | The number π in the escape counts near the cusp and near −3/4 | `escapeStep`; tests, with a new one at c = −5/4 | Full text | Agrees |
| Hubbard 1993 (Yoccoz); Dudko's 2025 survey; Dudko and Lyubich 2023; Kahn, Kapiamba and Lyubich 2026 | What is known about local connectivity | Text only | Parts; abstracts | Agrees: local connectivity is still a conjecture |
| Graczyk and Świątek 2000; Buff and Chéritat 2012; Avila and Lyubich 2022 | Rows of the dimension table | Table in the text | Abstract or record | Agree |
| Ruelle 1982 | Dimension 1 + \|c\|² / (4 log 2) for small c | `julia/engine.mjs`: `ruelle` | Secondary | Agrees |
| Libchaber, Laroche and Fauve 1982 | The measured ratio in a convection experiment | Text only | Secondary (two papers) | Sharpened to 4.4 ± 0.1 |
| Brolin 1965; Kœnigs 1884; Fatou; Julia; Douady and Hubbard; Lanford; Coullet and Tresser | As cited on the page | — | Secondary only; the publishers refused the request | Not checked again |

## In space (`/space/`)

| Source | What the page or code takes from it | Where in the code | How far read | Result |
|---|---|---|---|---|
| Menger 1926 | Counts, volume, area, dimension and the hexagonal section of the sponge | `space/engine.mjs`: `mengerVolume`, `mengerArea`, `inMenger`; tests on the stages and on the section | Secondary only | Agrees |
| Marstrand 1954; Mattila 1975 | The projection theorem and the rule for slices | Text only | Mattila's survey arXiv:1712.09199, relevant parts | Agrees |
| Besicovitch and Federer; Mattila 1982 | Shadows of area zero in almost every direction for the tetrahedron | Text only | Secondary; Mattila 1982 in full text | Agrees |
| Bandt 1991 | Shadows of the tetrahedron with positive area | `tetraShadow`, `planeAcross`; tests that count the shadows | Abstract only | Not checked against the paper; the tests check the shadows by counting |
| Hart, The Visual Computer 12 (1996) | Sphere tracing: the distance bound, the marching rule, intersection by maximum | `space/shaders.mjs`: the march and `scene` | Full text | Agrees |
| Hart, Sandin and Kauffman 1989 | First use of a distance estimate for fractals | Text only | Abstract | Agrees |
| Knighty 2010 (forum thread) | Folding estimates for the sponge and the tetrahedron | `mengerDE`, `tetraDE`; the shader | Secondary only; the thread could not be opened | Not checked against the thread; the tests show numerically that the estimates are lower bounds |
| White 2007; Nylander 2009 | The Mandelbulb rule and the power 8 | `bulbPower`, `bulbDE`; the shader | Secondary only | The formula agrees; the history is softened |
| Frobenius | Only the real numbers, the complex numbers and the quaternions | Text only | Secondary only | Corrected: the paper was printed in 1878 |

## At work (`/work/`)

| Source | What the page or code takes from it | Where in the code | How far read | Result |
|---|---|---|---|---|
| Richardson 1961; Mandelbrot 1967 | Length grows like ε^(1−D); 1.25 for the west coast of Britain | `work/engine.mjs`: `boxCounts`, `boxDimension`, `coastline` | Secondary only | Agrees |
| Witten and Sander 1981; Meakin, Ball, Ramanlal and Sander 1987 | The growth rule; D ≈ 1.71 without a grid; the change of outline on a grid | `createDLA` | Secondary; abstract | 1.71 agrees. The launch and kill radii of the code could not be checked against the paper |
| Newman and Ziff 2000 | Site threshold 0.59274621(13) | `SITE_THRESHOLD` | Abstract | Agrees to six digits |
| Smirnov 2001; Lawler, Schramm and Werner 2002 | The exponent 5/48, hence 91/48 | Test "the critical cluster" | Abstract | Agrees |
| Lorenz, J. Atmos. Sci. 20 (1963) | The parameters 10, 28 and 8/3; the critical value 470/19; the steady states; the time step 0.01 | `lorenz`, `lorenzStep`; new test on the steady states | Section 7 of the paper | Agrees. Our integrator is of fourth order; Lorenz used a two-stage scheme with the same step |
| Sprott (table of exponents); Grassberger and Procaccia 1983; Tucker 2002; Immler 2018 | Exponents 0.906, 0, −14.57; dimensions 2.06 and 2.05 ± 0.01; existence of the attractor | Test "the Lorenz flow" | Table; secondary; abstracts | Agree |
| Jacquin 1990 and 1992; Fisher 1995; Wohlberg and de Jager 1999 | Fractal image coding | `prepareDomains`, `encodeRange`, `decodeStep`; the constants `S_LEVELS`, `O_LEVELS`, `S_MAX` | The 1999 review in parts; the first two not opened | Corrected: the page now says how the figure differs from Jacquin's scheme (one block size, a full search on a coarse grid) |
| Niedermeier, Reinhardt and Sanders 2002; Gotsman and Lindenbaum 1996; Bauman 2006 | The locality of the Hilbert curve | `hilbertPoint`; tests on the constant 6 and, new, on the exact bound for the Manhattan distance | Full text of the first | Corrected. The exact constant 6 is Bauman's. Niedermeier, Reinhardt and Sanders proved 6.01. The page had credited them with 6 |
| Moon, Jagadish, Faloutsos and Saltz 2001 | Runs along the Hilbert curve tend to a quarter of the perimeter; the count for Z-order | `runs`, `averageOver`; new test | Full text | Agrees; the Z-order result was missing and is added |
| Fournier, Fussell and Carpenter 1982; the law of fractional Brownian motion | Midpoint displacement with the factor 2^(−H) for each level | `diamondSquare`; new tests | The paper could not be opened | Code corrected. Inside one level the offsets at edge midpoints used the factor 1/√2 for every H. The law of the model asks for 2^(−H/2) |
| Lüroth and Netto 1878–79; Miller 1986; Mandelbrot and Van Ness 1968; Puente 1998; West, Brown and Enquist 1997 | As cited on the page | Text only | Secondary or abstract | Agree |
| The 23 generations of airways; Google S2; Geohash | Remarks in the text | — | Not checked against a source | Could not check |

## With data (`/data/`)

Written on 2 December 2026. The list "Further reading" on the page has one entry for each
source and says there how far it was read. This table gives the main sources of each
exhibit and the limits that matter.

| Exhibit | Main sources | How far read | Limits |
|---|---|---|---|
| Finding the nearest point (`engine-search.mjs`) | Krauthgamer and Lee 2004 (Theorems 2.1, 2.4, Lemma 3.1); Gupta, Krauthgamer and Lee 2003; Clarkson 2006; Beygelzimer, Kakade and Langford 2006; Karger and Ruhl 2002; Elkin and Kurlin 2022 and 2023; manuals of mlpack, FNN and Faiss | Full text of the theorems; Clarkson in the manuscript of 2005; cover trees in the longer version | Assouad 1983 and Curtin's thesis were not read. The proof of Theorem 2.4 rests on a theorem that the extended abstract only sketches; the page says so. No source read says whether the bound O(c¹² log n) is true. |
| The dimension of an attractor (`engine-attractor.mjs`) | Barański, Gutman and Śpiewak 2020 for the embedding theorem of Sauer, Yorke and Casdagli; Eckmann and Ruelle 1992; Sprott and Rowlands 2001; Theiler 1986 and 1991; Scholarpedia (Grassberger) | Full text of the first three; abstracts of the others | The two papers of Grassberger and Procaccia (1983) were not read; their values are quoted from later sources, which disagree for the Hénon map, and the page gives both. Osborne and Provenzale 1989 is known through Theiler 1991. The theorem box is a special case and says so. |
| The roughness of a record (`engine-roughness.mjs`) | Dieker's thesis 2004; Hu and co-authors 2001; Kantelhardt and co-authors 2001; Graves and co-authors 2017; Leland and co-authors 1993; Schied and Zhang 2026 for Adler's theorem | Full text of these; abstracts for Peng 1992, 1994, 1995, Karlin and Brendel 1993, Lo 1991, Bardet and Kammoun 2008 | Hurst 1951, Adler 1977, Anis and Lloyd 1976, Davies and Harte 1987 are known through second sources. The engine uses a ring of even length for the circulant embedding; the tests compute every eigenvalue for both record lengths and find none negative. |
| Many dimensions in one measure (`engine-spectrum.mjs`) | Mijović and Olsen 2017 for the multifractal formalism (Cawley and Mauldin; Arbeiter and Patzschke); Besicovitch 1934 (first two pages of the scan); Airey and Mance; Bacry and co-authors for Ossiander and Waymire 2000; Meneveau and Sreenivasan 1987; Jensen and co-authors 2002 | Statements read in the papers named first; abstracts for several others | Eggleston 1949, Cawley and Mauldin 1992, Hentschel and Procaccia 1983 are known through second sources. The bound 2^(n f(α)) and the cascade with one shared draw are our own; a test checks the bound. |
| A curve through the data (`engine-interpolate.mjs`) | Hardin and Massopust 1986; Jiang and Ruan 2023 for Barnsley, Elton, Hardin and Massopust 1989; Bárány, Rams and Simon 2021; Małysz, arXiv:2611.33516 (Preprint); Manousopoulos, Drakopoulos and Theoharis 2008 | Full text or the relevant statements; Barnsley 1986 in its abstract and first two pages | The paper of Mazel and Hayes 1992 could not be obtained. The fitting rule of the figure is our own least-squares rule on the collage and may differ from theirs; the page says "a rule of this kind". |
| Smooth curves from the same maps (`engine-subdivide.mjs`) | Hechler, Mößner and Reif 2009; de Rham 1947; Schaefer, Levin and Goldman 2005; Sweldens and Schröder 1996; DeRose, Kass and Truong 1998; Apple's TrueType Reference Manual | Full text of the statements used | Chaikin 1974, Riesenfeld 1975, Dubuc 1986, Dyn, Levin and Gregory 1987, Catmull and Clark 1978 were not read. No theorem was found on the length or the dimension of the four-point curve for a large tension parameter; the page gives a measurement and says so. |

## Added on request after the audit

| Source | What the page or code takes from it | Where in the code | How far read | Result |
|---|---|---|---|---|
| Baker, Proc. Amer. Math. Soc. 150 (2022), arXiv:2007.11291 | Systems with pieces that are super-exponentially close exist in many parametrised families | Text of `/overlaps/` | Abstract | Added |
| Streck, PhD thesis, University of Cambridge (2024) | The case of maximal entropy: full dimension, a density, fast Fourier decay | Reading list of `/overlaps/` | Abstract (repository record) | Added. A result on a four-map family that a set of slides attributes to Streck is not on the page, because the record does not state it |
| Kittle and Kogler, arXiv:2610.10511 | The model had been asked for simpler proofs of results of Hochman and Varjú, and found the proof after about two and a half hours | Text of `/overlaps/` | The statement on the use of the model | Added |
| Ruelle, Ergodic Theory Dynam. Systems 2 (1982) | Dimension 1 + \|c\|² / (4 log d) of the Julia set of z^d + c for small c | `julia/engine.mjs`: `ruelle(c, d)`; the note under the parameter; a test | The statement after Corollary 6, a footnote and Appendix 2 | Agrees; now used for every exponent |
| Tan Lei 1990 | At c = i the two sets repeat under the ratio 4 + 4i | `julia/engine.mjs`: `landing`; `julia/app.mjs`: `magnifyByRatio`; tests | As in the audit | The button of chapter 7 now takes the true step: it magnifies by 4√2 and turns by an eighth of a turn |
| Klebanoff, Fractals 9 (2001); Brockmoeller, Scherz and Srkalovic, arXiv:2505.07138 | History of the count near the cusp; a sharper proof in a thesis of 2023 | Text of `/julia/` | Page 1; abstract and introduction | Added. The thesis itself was not read |
| Mauldin and Williams 1988 | The measure in the critical dimension is always positive; it is finite exactly when no path joins two strongly connected parts of largest growth | `memory-lab/engine.mjs`: `measureClass`; a readout beside the dimension; an example in chapter 4 of `/memory/`; tests of both cases | Theorems 3 to 5 and the example | Added |
| Bates, Whitworth and Lomax, MNRAS (2020), arXiv:2002.05506; Peitgen and Saupe (eds.), *The Science of Fractal Images* (1988) | A fractional Brownian surface has a power spectrum with exponent 2H + 2; spectral synthesis; the field is periodic | `work/engine.mjs`: `fft`, `spectralField`, `spectralSurface`, `measuredHurst`; a second method in the terrain exhibit; tests | Section 2 of the first; the book was not opened | Added. Measured over eight landscapes: spectral synthesis is closer to the chosen H at 0.6 and 0.9, midpoint displacement is closer at 0.3. The page says so |
| Wohlberg and de Jager, IEEE Trans. Image Processing 8 (1999); Fisher 1995 | Quadtree partition: a block is cut in four when no match is good enough | `quadtreeStart`, `quadtreeAdvance`, `encodeQuadtree`, `decodeQuadtreeStep`, `quadtreeBits`; a third choice in the compression exhibit; tests | Sections of the review; Fisher's book was not opened | Added. On the test picture: 690 bytes at 28.9 dB, against 736 bytes at 28.2 dB for fixed 8 × 8 blocks |
| Bedford, Dekking and Keane 1992 | The review names this paper for an error in an early criterion of Jacquin | One sentence on the page | Not opened | The page says only that the review notes the error |
| Loh, arXiv:1407.2586; Klimenkova, Menshutin and Shchur, Comput. Phys. Commun. (2019), arXiv:1811.03788 | Standard rules for growing clusters; the exact law for the return of a far walker | `createDLA`, `returnAngle`; tests | The algorithm sections | Corrected. The code removed a far walker and started a new one, which is known to bias the cluster. A far walker now returns to the launch circle by the exact law |
| Brouillette, Parisé and Rochon, arXiv:1811.09697 (2019), Theorems 6, 8 and 10; Hart, Sandin and Kauffman, Computer Graphics 23(3) (1989) 289–296, eq. (7); Dang, Kauffman and Sandin 2002 and Martineau 2004 (credited by the preprint) | Two-sided bound (1 − e^(−2G))/(4\|∇G\|) ≤ dist ≤ 2 sinh G/\|∇G\| for connected filled Julia sets of z^p + c and for M; the distance formula for product sets | `julia/engine.mjs`: `koebeBoundsFromPotential`, `exactChebyshevMetrics`, `sphereTrace2D`; `/julia/#distance`; `/experiments/distance/`; `/notes/distance-bounds/`; `tests/distance.test.mjs` | Preprint: full text of the statements and the summarised proof. Hart et al.: section 3.1. Dang–Kauffman–Sandin, Martineau and Milnor 1989 not opened | Added, marked Proved. The proof on the note is checked by hand. The example c = −2 (½ G/\|∇G\| too large by (G/2)/tanh(G/2)) is our own computation, checked by unit tests. An earlier draft credited Milnor 2006; we could not confirm that, so the credit was removed |
| Bogush, Gazizov, Kurochkin and Stosui, arXiv:nlin/0105060 (2001); Rochon, Fractals 8 (2000) 355–368; Segre, Math. Ann. 40 (1892) 413–467; Dang, Kauffman and Sandin, World Scientific (2002) | Rotation symmetry of quaternion Julia sets; bicomplex filled Julia set as a product of two complex ones; bicomplex numbers; quaternion distance estimation | `space/engine.mjs`: `quatJacobian4x4`, `quatJacobianSingularValues`, `quatRotateAut`, `quatJuliaSDF`, `bicomplexJuliaSDF`; `space/shaders.mjs`; `/space/#quaternions`; `/experiments/quaternion/`; `/notes/distance-bounds/` | Bogush et al.: abstract and section on symmetry. Rochon 2000: only as cited by Matteau and Rochon (arXiv:1311.6462). Segre: bibliographic data only | Added. The singular values {2\|q\|, 2\|q\|, 2\|Re q\|, 2\|Re q\|} are our own short proof, marked Ours. The quaternion estimate is marked as a rule of thumb. The bicomplex lower bound is marked Preprint, and the page says it holds only when both complex parts of c lie in M; the demo tests this numerically |
| Muller, Ann. Math. Stat. 27(3) (1956) 569–589; Sawhney and Crane, ACM TOG 39(4) (2020); Hart, The Visual Computer 12(10) (1996) 527–545; Quilez, iquilezles.org/articles/rmshadows; Federer, Trans. AMS 93 (1959) 418–491; Luukkainen, J. Korean Math. Soc. 35 (1998) 23–76 | Walk on spheres; sphere tracing; soft shadows; reach; porous ⇔ Assouad dimension < n | `work/engine.mjs`: `fieldDomains`, `sphereTraceField`, `softShadowField`, `porosityAOField`, `walkOnSpheres`, `wosEstimate`; `/work/#fields`; `tests/distance.test.mjs` | Bibliographic records (Crossref); Muller's method as described by secondary sources (Project Euclid did not load); Federer §4; Luukkainen p. 25 | Added. Walk on spheres is checked against the exact solution (x + 1)/2 on three shapes |
| Epic Games, Lumen technical details and mesh distance fields; Museth, ACM TOG 32(3) (2013) and the NanoVDB FAQ; msdfgen README and Chlumský's thesis (2015); nTop blog pages on implicit modelling; Millane et al., arXiv:2311.00626 (nvblox); Sundaralingam et al., arXiv:2310.17274 (cuRobo); Gropp et al., arXiv:2002.10099 (IGR); Sitzmann et al., arXiv:2006.09661 (SIREN); Park et al., arXiv:1901.05103 (DeepSDF) | The table "Where distance fields are used" on `/work/` | Text only | The pages and papers named | Corrected before publication. Removed: "sky occlusion" for Lumen, "Rvachev R-functions" and "1-Lipschitz" for nTop (no source), "~3 ns" and "kHz arm trajectories" for nvblox and cuRobo (3 ns is an average per point over a large batch; kHz was for a flying robot; cuRobo reports about 50 ms per motion), and DeepSDF as a user of the Eikonal loss (it uses a clamped L1 loss). The nTop beam count is marked as the maker's claim |
