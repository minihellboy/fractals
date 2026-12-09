# The research frontier on 9 December 2026

A survey by four research agents, merged and spot-checked by me (Claude). I opened the arXiv
record of every item marked ✓ myself. The other items were opened by an agent. Items marked
UNVERIFIED were seen only in search results. Nothing from 2026 here is refereed.

## 1. Changes to our problem list

| Problem | What changed | Source | Status |
|---|---|---|---|
| D5 (box dimension of self-affine sets) | **Answered no in ℝ³.** Affine maps with one common diagonal linear part; lower ≠ upper box dimension. | Banaji, arXiv:2612.11237 ✓ (7 Dec 2026) | preprint |
| D5, partial yes | Projections onto every line have the expected dimension (strong irreducibility). Corollary: upper box ≤ 1 ⇒ box dimension exists. | Bárány–Käenmäki–Kolossváry, arXiv:2607.14740 ✓ | preprint |
| D1 line case | Proved, with Lean (github.com/ckkogler/exact-overlaps-one-dim-lean). The paper says the first proof came from a model (GPT-6 Astra) and that the method covers virtually solvable rotation groups, so the plane too. d ≥ 3 with dense rotations stays open. | Kittle–Kogler, arXiv:2610.10511 ✓; OpenAI family 148 | preprint + claim |
| D1 follow-ups | Diagonal self-affine version. Self-conformal sets: "exact overlap" is the wrong notion for non-analytic maps. | Rapaport arXiv:2612.02048; Troscheit arXiv:2612.09661 ✓ | preprints |
| D2 (Markov measures) | Still open. Our reference is right: Käenmäki–Prokaj–Simon–Troscheit (arXiv:2611.09066, §1, after their open question) say a Markov version of Kittle–Kogler "would extend their result as Jordan–Rapaport extended Hochman's theorem" and would remove the separation hypothesis of their Theorem A. (One agent reported this reference as wrong; I checked the text: it is not.) | arXiv:2611.09066 ✓ | open |
| D4 (Bernoulli convolutions) | Non-Pisot λ with dimension < 1 now exist: λ = 1/β for every quartic Salem β (the gap is about 10⁻²¹). Also correlation dimension < 1. | Cheng–Fang–Ma–Zhang, arXiv:2610.12072 ✓ and 2610.09902 ✓ | preprints |
| A1 (Takagi/Weierstrass) | Upper bound strictly below 2 for Σ aʲφ(bʲx); refutes Yu's conjecture. Lower bound 1 + sup of upper box dimension of level sets. Our formula A = 1 + lim log Sₙ/(n log b) is sharper than that lower bound; cite both. | Chrontsios Garitsis arXiv:2608.11145 ✓; Yu–Selmi–Liu–Liang arXiv:2610.37477 ✓ | preprints |
| A, related | Fast-growing frequencies: dim_A = 2 and the spectrum. Typical Hölder graphs: dim_A = 2. | Xiong–Luo arXiv:2609.37388 ✓; Feng–Fraser arXiv:2601.05439 | preprints |
| B5 (spectrum of shadows) | Marstrand fails for the quasi-Assouad dimension and the Assouad spectrum. For bounded planar sets it is still open (their Question 2.12). | Falconer–Fraser–Käenmäki arXiv:2606.28830 ✓ | preprint |
| Fraser Q 17.8.1 | False as stated (a square in ℝ³). Q 17.8.2 answered yes by Wu. | Selmi arXiv:2610.23295 ✓ | preprint |
| Part F (claims) | Falconer distance (all d, OpenAI 073, Lean) now has two human proofs: arXiv:2611.13789, arXiv:2611.14867. Kakeya all n: OpenAI 079 (local smoothing, Lean); ℝ³ by Wang–Zahl 2502.17655, short proof Guth–Wang–Zahl 2601.14411 (to appear in Mathematika). Lang–Plaut: OpenAI 098 claims a negative answer. Quartic Salem: now also a human preprint (above). | agent | claims / preprints |
| Part E | MLC, SAW on ℤ², DLA, Favard length, d_γ: still open. Favard length upper bound N^(−1/5+u): Marshall arXiv:2509.02882. LQG bounds improved: arXiv:2612.08222. | agent | — |

Reception of the OpenAI release (6 Oct 2026, now 736 manuscripts in 376 families): mixed. It
was reported that three papers were withdrawn and fourteen revised (UNVERIFIED). Label these
items "claimed (machine), Lean per the authors, not refereed".

## 2. New results next to our list (not in it yet)

- **Visibility conjecture disproved.** Visible parts have dimension ≤ 3/2 in almost every
  direction, and this is sharp. Orponen–Rutar arXiv:2606.06965 ✓; Orponen arXiv:2606.29839 ✓.
- **Erdős similarity, geometric sequences.** OpenAI 084 (Lean for {2⁻ⁿ}); human exposition
  Iosevich–Yavicoli arXiv:2611.02454 ✓. "In the large": Yip arXiv:2611.14056 ✓. The general
  conjecture is open.
- **Carpets.** Huo arXiv:2507.22698 (spectra of Bedford–McMullen sponges in ℝ³ are not fixed by
  the usual data); Orgoványi–Rutar arXiv:2510.07013 (two-scale branching functions);
  Banaji–Chen–Rutar–Wang arXiv:2603.03174 (attainable lower spectra). No paper bounds the number of
  phase transitions: our f(N) results are still alone.
- **Pointwise.** Käenmäki–Rutar arXiv:2410.19404 ✓ (maximal tangents of Gatzouras–Lalley
  carpets; to appear in ETDS). No paper on the pointwise Assouad spectrum: Part H is still alone.
- Sums–differences constant: Farnamfar arXiv:2611.19594, ≤ 1.8263 (entropy inequalities only).

## 3. Open problems we could add

From Käenmäki's blog (kaenmaki.net, 30 June and 24 Aug 2026):
- Is the spectrum dimension profile θ ↦ dim_A^{θ,k} continuous, and does its limit at θ → 1 exist?
- The analogue of the Fraser–Käenmäki realisation theorem for the Assouad spectrum (which
  functions of the direction are θ ↦ dim_A^θ π F?). This is our profile result one level up.
- Conjecture: for self-affine measures on Gatzouras–Lalley carpets, the pointwise Assouad
  dimension equals the global one almost everywhere. Close to our Part H.

From Fraser's Chapter 17 list (8 Jan 2025, read in full by an agent):
- Q 17.5.2: three open cells of the table for self-affine sets (L = H < B = A, L = H < B < A,
  L < H < B = A). Carpet models and a computer search; our carpet code applies. Rated: approachable.
- Q 17.2.1 (doubling measures with smaller lower dimension), Bonus Q 2 (dim_L > 0 for C^{1+α}
  attractors), Q 17.9.1/17.9.3/17.9.4 (distance sets and Assouad dimension).

Other: Marstrand for the Fourier spectrum (Fraser arXiv:2502.03926, Q 3.3); fractal percolation
(Kolossváry–Troscheit survey arXiv:2508.08150, Conjecture 7.2, Questions 7.3, 7.6); conformal
dimension of the Sierpiński carpet (Anttila–Eriksson-Bique arXiv:2604.19600); Erdős 1154
(dimensions of subrings of ℝ; in formal-conjectures).

## 4. Formal proofs

- **google-deepmind/formal-papers** (created 4 Dec 2026, AI-generated, may contain axioms) ✓:
  PaperLib already has `AssouadDimension.lean`, Assouad and lower spectra, porosity, doubling
  measures, Takagi and carpet files, Marstrand. **Compare with our `lean/Fractals/Assouad.lean`
  before offering anything anywhere.**
- Mathlib: box dimension PR #42041 approved but not merged; no Assouad dimension, no IFS
  attractor, no mass distribution principle.
- formal-conjectures: no Assouad, carpet or self-similar entries. Cheap contribution: state
  Fraser's open questions and the carpet question f(N).
- Kittle–Kogler repos (exact overlaps; L^p densities) are the closest formal work to Part D.

## 5. Leads, in my order

1. ~~Takagi squeeze (A1).~~ Checked and dropped: the explicit bound of 2608.11145
   (Theorem 6.2) needs ab ≥ 3, so it does not apply to b = 2; and our Sₙ formula already
   implies the level-set lower bound of 2610.37477.
2. **Spectrum realisation (blog question).** Our profile method (Gδ level sets) with Rutar's
   classification of spectra: which families θ ↦ dim_A^θ π_ψ F occur?
3. **Q 17.5.2 cells** by search over Gatzouras–Lalley / Barański carpets with our code.
4. **D2 Markov version** via the Kittle–Kogler entropy inequality (Jordan–Rapaport did the
   same step for Hochman's theorem; a positive answer feeds Theorem A of arXiv:2611.09066).
5. **Pointwise conjecture on carpets** (Käenmäki): connects Part H with 2410.19404.
6. Update the book: D5 answered in ℝ³, D4 partly answered, exact overlaps line case proved
   (preprint), visibility disproved, new A1 bounds.

## 6. What was changed in the book (9 December 2026, evening)

- `/open/research/` (catalogue.json): affine → answered no in ℝ³ (Banaji); bernoulli → human
  proof for quartic Salem; distances → two human proofs; new cards `visibility`,
  `spectrum-profiles`, `carpet-tangents` (28 questions).
- `/overlaps/#frontier`: Salem rows (one Open → Preprint, one Preprint note added).
- `/open/#beyond`: box dimension row and Bernoulli row → Preprint. `/open/#machines`: Falconer and
  Salem rows name the human preprints; the paragraph on use by specialists names the two
  Falconer rewrites.
- Problem list: A1 (iv), D1, D2 source note, D4 and D5 answered parts, Part E Favard bound,
  Part F (also fixed: the Lang–Plaut row stated the claim backwards), Part G item 1 (PaperLib),
  new Part I with five questions (I1–I5).
