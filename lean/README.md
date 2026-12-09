# A bound for the Assouad dimension of the Takagi graph, checked by Lean

These files support *Open problems* (`/open/`) and its research notes. They are
written for Lean 4.35.0 with Mathlib. Nobody has refereed them. To compile them, see
[How to check](#how-to-check): `lake exe cache get`, then `lake build`.

On 15 November 2026 all 15 modules were rebuilt from the current sources in a fresh
directory on `ubuntu@linuxbox`. See
[`../research/2026-11-15-contributions/lean-replay.log`](../research/2026-11-15-contributions/lean-replay.log)
for source hashes and printed axiom dependencies. The November source archive includes
the audit and replay script used with the remote Mathlib installation at the time.

Added on 15 November 2026 (note `/open/research/deeper/`), then independently replayed
with fresh project dependencies; log in `../research/2026-11-15-deeper/lean-build.log`.
The later `Fractals/Profile/Positive.lean` was compiled against those fresh dependencies.
The packager verifies all 13 source hashes against this combined log:

```lean
/-- Every function on the directions whose upper level sets are G_δ is the projection profile
of a compact countable set of Assouad dimension 0. -/
theorem exists_compact_countable_profile (φ : ℝ → ℝ) (h01 : ∀ θ, 0 ≤ φ θ ∧ φ θ ≤ 1)
    (hper : ∀ θ, φ (θ + Real.pi) = φ θ) (hG : ∀ s : ℝ, IsGδ {θ : ℝ | s ≤ φ θ}) :
    ∃ F : Set (ℝ × ℝ), IsCompact F ∧ F.Countable ∧ (∀ ε > 0, AssouadDimLE F ε) ∧
      ∀ θ : ℝ, (∀ t, φ θ < t → AssouadDimLE (shadow θ '' F) t) ∧
               (∀ t, t < φ θ → ¬ AssouadDimLE (shadow θ '' F) t)

/-- Two different pressures of two-map columns agree at no more than two points t > 0. -/
theorem twoMap_crossings_le_two ...

/-- Descartes' rule of signs for sums of exponentials. -/
theorem expSum_zeros_ncard_le (L : List (ℝ × ℝ)) (hne : L ≠ [])
    (hr : L.Pairwise fun p q => p.1 < q.1) (hc : ∀ p ∈ L, p.2 ≠ 0) :
    {t | expSum L t = 0}.ncard ≤ signChanges (L.map Prod.snd)

/-- The two column pressures of the six-map carpet are equal at exactly four points t > 0. -/
theorem psiTwo_psiThree_crossings_pos : {t : ℝ | 0 < t ∧ psiTwo t = psiThree t}.ncard = 4
```

Together with `isGδ_setOf_shadow_assouadDim_ge` this is a complete formal classification of
the projection profiles; `Fractals/Profile/Classification.lean` states it as one equivalence:

```lean
theorem isProfile_iff_isGδ (φ : ℝ → ℝ) (h01 : ∀ θ, 0 ≤ φ θ ∧ φ θ ≤ 1)
    (hper : ∀ θ, φ (θ + Real.pi) = φ θ) :
    (∃ F : Set (ℝ × ℝ), IsProfile F φ) ↔ ∀ s : ℝ, IsGδ {θ : ℝ | s ≤ φ θ}
```

Run `lake build Fractals Audit` in this directory to compile the modules and print
the axiom dependencies.

`Fractals/Shadows.lean` now contains a complete proof with no placeholders: for every
planar set F and threshold s, the directions with no Assouad covering estimate at an
exponent below s form a Gδ set. The proof includes openness of finite strict witnesses,
both packing/covering implications and rational reduction. It depends only on the three
standard axioms. The older Gδ argument in Fraser–Miao–Troscheit §6.4 is credited; this
is not a claim that the method is new. The category counterexample and the carpet
transition bounds in the new research note are written proofs, not formalized here.

The strongest certified bound at a = 0.7 is
`1 + Real.logb 2 (14882 / 10000)`, approximately 1.573568424. The 1.58 theorem
below is its rounded consequence.

## What is proved

`takagi a x` is the sum of `a ^ j * tent (2 ^ j * x)` over `j = 0, 1, 2, …`, where `tent x`
is the distance from `x` to the nearest whole number. `graphOn f` is the graph of `f` over
`[0, 1]`, a set in the plane with the maximum metric. `AssouadDimLE E s` says that the set
`E` has Assouad dimension at most `s`: there is a constant `C` such that the part of `E` in
any ball of radius `R` about a point of `E` is covered by at most `C * (R / r) ^ s` balls of
radius `r`, for all `0 < r ≤ R`.

```lean
theorem assouadDimLE_takagi_seven_tenths :
    AssouadDimLE (graphOn (takagi (7 / 10))) (158 / 100)
```

The general statement behind it holds for every ratio `a = p / q` between 1/2 and 1:

```lean
theorem assouadDimLE_of_cert (c : Cert) (h : c.check = true) :
    AssouadDimLE (graphOn (takagi (c.a : ℝ))) (1 + Real.logb 2 (c.rho : ℝ))
```

A `Cert` is a table of whole numbers on a grid, with a ratio and a rate `rho`. `Cert.check`
is a program that tests the table with whole-number arithmetic.

Two more statements concern the rate of growth of the fattest slice, the number that
chapter 2 of the topic calls the limit of log S_n / n:

```lean
theorem exists_rate_fattestSlice (a : ℝ) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => Real.log (fattestSlice a n) / n) atTop (𝓝 L) ∧
      ∀ n : ℕ, 0 < n → L ≤ Real.log (fattestSlice a n) / n

theorem rate_le_of_cert (c : Cert) (h : c.check = true) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => Real.log (fattestSlice (c.a : ℝ) n) / n) atTop (𝓝 L)) :
    L ≤ Real.log (c.rho : ℝ)
```

## The files

| File | Lines | What it holds |
|---|---|---|
| `Fractals/Shadows.lean` | — | Strict finite projection witnesses, both packing/covering implications, and the Gδ necessary condition for directional profiles. No placeholders. |
| `Fractals/Profile/Gauge.lean` | 522 | Covering bounds with a logarithmic factor ("gauges"): subsets, unions, bi-Lipschitz images, and the gluing lemma for sets in rings about one point. |
| `Fractals/Profile/Cantor.lean` | 334 | Finite Cantor sets of a given dimension: separation and the covering bound. |
| `Fractals/Profile/Blocks.lean` | 575 | The blocks: the shadow of a block has the right covering bound in every direction, is a full Cantor set in aligned directions, and is lacunary far from them. |
| `Fractals/Profile/OpenSys.lean` | 260 | The system of open sets of directions that is monotone in the level and in the value, and the countable choice of blocks. |
| `Fractals/Profile/Main.lean` | 433 | The set, its compactness and dimension 0, the upper and lower bound, and `exists_compact_countable_profile`. |
| `Fractals/Profile/Classification.lean` | 64 | `IsProfile`, and the classification as one equivalence, `isProfile_iff_isGδ`. |
| `Fractals/Profile/Positive.lean` | — | Product covering bound for coordinate images; two zero-dimensional orthogonal shadows exclude positive ambient dimension. The general-direction change of coordinates and the new realization constructions remain written proofs. |
| `Fractals/TenTransitions.lean` | 119 | The column pressure; the difference of the two pressures has alternating signs at five sample points (`exists_four_changes`), hence at least four crossings. |
| `Fractals/ExpSums.lean` | 577 | Descartes' rule of signs for sums of exponentials, a Rolle counting lemma, and: the two pressures are equal at exactly four points t > 0. |
| `Fractals/TwoMap.lean` | 358 | The entropy ratio lemma and `twoMap_crossings_le_two`. |
| `Fractals/Takagi.lean` | 494 | The function, its two halves, the columns, the count of columns on a slice and the rule that takes the count from one level to the next. |
| `Fractals/Slices.lean` | 195 | The fattest slice. It is submultiplicative, so `log (fattestSlice a n) / n` has a limit, which is also its infimum. A bound `C * ρ ^ n` on every slice bounds the limit by `log ρ`. |
| `Fractals/Certificate.lean` | 818 | The checker for a table, and the proof that a table which passes bounds the count at every level. |
| `Fractals/Assouad.lean` | 494 | From a bound on the count to a bound on the Assouad dimension. |
| `Fractals/Main.lean` | 121 | The parts joined, and the result for `a = 7/10`. |
| `Fractals/CertData.lean` | — | The table: 800 cells of tilt, 1,600 cells of height, rate 14882/10000. Made by `node compute/lean_cert.mjs 7 10 800 1600 0.002`. |
| `Fractals/Copies.lean` | 134 | Chapter 6. The symmetry `takagi a (1 - x) = takagi a x`, exact copies of the whole graph in a column, and the copy in column 120 of level 7 when 2a is a root of x⁶ + x⁵ + x⁴ − x³ − x² − x − 1. Such a root exists between 1.08 and 1.09. |
| `Fractals/LevelSet.lean` | 200 | Chapter 6. A copy and its mirror image put 2^j columns of level jk on one line, so the rate of the fattest slice is at least log 2 / k. |
| `Fractals/AssouadLower.lean` | 622 | Chapter 6. No number below 1 + 1/k bounds the Assouad dimension when such a copy exists, and the upper box dimension is at most 2 + log₂ a. |
| `Fractals/Gap.lean` | 44 | Chapter 6. The parts joined: a ratio between 0.54 and 0.545 with upper box dimension below 8/7 and Assouad dimension at least 8/7. |
| `Fractals/LevelDim.lean` | 341 | Chapter 6. The copies form a Cantor set on one level line. Reading its addresses as binary numbers is Hölder with exponent 1/k and fills [0, 1], so the level set has Hausdorff dimension at least 1/k (Mathlib's `HolderOnWith.dimH_image_le`). For the ratio of `Gap.lean` this is more than the box dimension of the graph minus 1. |
| `Fractals/FormulaCover.lean` | 269 | Chapter 2. A tall column that meets a line crosses the ball up or down, so a slice that meets N columns gives N · 2^n points far apart in one ball. |
| `Fractals/Formula.lean` | 233 | Chapter 2. The formula: the Assouad dimension of the Takagi graph (b = 2) is 1 + L / log 2, where L is the limit of log (fattestSlice a n) / n. |
| `Fractals/Porous.lean` | 371 | Chapter 2, Question 6.2 of arXiv:2610.37477. A function on [0, 1] that is Hölder and count-Hölder of one order α has porous level sets, so all of them have Assouad dimension at most one number s < 1 (`assouadDimLE_levelSet_of_holder_countHolder`). |

## What the proof rests on

Lean prints the axioms that a theorem depends on (`#print axioms`).

- `assouadDimLE_of_cert`, `exists_rate_fattestSlice` and `rate_le_of_cert` depend on
  `propext`, `Classical.choice` and `Quot.sound`. These
  are the three standard axioms of Lean with Mathlib. The kernel checked every step.
- `assouadDimLE_takagi_seven_tenths` depends on one more entry: the run of the checker on
  the table (`native_decide`). Lean compiles the checker and runs it. So this one step
  rests on the Lean compiler, and not on the kernel alone.

What a reader should still do: read the definitions (`tent`, `takagi`, `column`, `graphOn`,
`AssouadDimLE`) and decide that they say what they should. They are a few lines each.

The result of chapter 6 reads:

```lean
theorem exists_takagi_assouad_gt_box :
    ∃ a : ℝ, 27 / 50 < a ∧ a < 109 / 200 ∧
      (∃ d : ℝ, d < 8 / 7 ∧ BoxDimLE (graphOn (takagi a)) d) ∧
      ∀ s : ℝ, s < 8 / 7 → ¬ AssouadDimLE (graphOn (takagi a)) s
```

The formula of chapter 2 for b = 2 reads:

```lean
theorem assouadDim_takagi_eq_rate {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => Real.log (fattestSlice a n) / n) atTop (𝓝 L) ∧
      (∀ s : ℝ, 1 + L / Real.log 2 < s → AssouadDimLE (graphOn (takagi a)) s) ∧
      (∀ s : ℝ, s < 1 + L / Real.log 2 → ¬ AssouadDimLE (graphOn (takagi a)) s)
```

These theorems, `exists_takagi_fat_levelSet` (`LevelDim.lean`), `exists_takagi_assouad_gt_box` and
`assouadDimLE_levelSet_of_holder_countHolder` (`Porous.lean`)
rest on `propext`, `Classical.choice` and `Quot.sound` only. The construction of chapter 6 is Han Yu's
(arXiv:1611.04172, proof of Theorem 1.3); the files prove the case b = 2 directly, without his
paper or the paper of Anttila, Bárány and Käenmäki.

What is not in these files: the bounds on finer grids (computed by `compute/slicecert.c` in
floating-point arithmetic), the Weierstrass function, and
the other theorems of the topic (the formula for other bases b and for the cosine, the
quasi-Assouad dimension, the spectrum, the density form).

## The pointwise Assouad spectrum

Added on 9 December 2026. The folder `Fractals/Pointwise/` holds formal proofs about the
pointwise Assouad spectrum. Käenmäki and Rutar define this spectrum in a remark of *Tangents of
invariant sets* (arXiv:2309.11971, Section 1.3) and prove nothing about it there. The statements
come from a working note in `theory/`, which was written with an AI system; these Lean files are
the check of that note. Nobody has refereed the statements. A search of the literature on
9 December 2026 found no paper with results on this spectrum, but a specialist may regard some
of them as exercises.

`covNum E r` is the least number of closed balls of radius `r` that cover `E`. For a set `K`,
a point `x` and `0 < θ < 1` (`Basic.lean`):

```lean
scaleExponent K x θ u =
  Real.logb 2 (covNum (K ∩ closedBall x (2 ^ (-(θ * u)))) (2 ^ (-u))) / (u * (1 - θ))
assouadSpectrumAt K x θ = limsup (scaleExponent K x θ) atTop   -- pointwise Assouad spectrum
lowerSpectrumAt K x θ = liminf (scaleExponent K x θ) atTop     -- pointwise lower spectrum
```

With `R = 2 ^ (-(θ * u))` the quotient is log N(B(x, R) ∩ K, R^(1/θ)) / ((1/θ − 1) log (1/R)),
as in the paper. The sets are subsets of `Fin d → ℝ` with the maximum metric. `Euclid.lean`
proves that both spectra are the same for the Euclidean metric, and `Classification.lean`
repeats the three equivalences below for `EuclideanSpace ℝ (Fin d)`.

The classification. `Admissible d φ` says: `0 ≤ φ θ ≤ d` on `(0, 1)`, and the two functions
`θ ↦ (1 - θ) * φ θ` and `θ ↦ (d - (1 - θ) * φ θ) / θ` do not increase on `(0, 1)`.

```lean
theorem exists_assouadSpectrumAt_eq_iff (d : ℕ) [NeZero d] (φ : ℝ → ℝ) :
    (∃ K : Set (Fin d → ℝ), ∃ x ∈ K, ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrumAt K x θ = φ θ) ↔
      Admissible d φ

theorem exists_lowerSpectrumAt_eq_iff (d : ℕ) [NeZero d] (φ : ℝ → ℝ) :
    (∃ K : Set (Fin d → ℝ), ∃ x ∈ K, ∀ θ ∈ Ioo (0 : ℝ) 1, lowerSpectrumAt K x θ = φ θ) ↔
      Admissible d φ

theorem exists_spectra_eq_iff (d : ℕ) [NeZero d] (ψ φ : ℝ → ℝ) :
    (∃ K : Set (Fin d → ℝ), ∃ x ∈ K, ∀ θ ∈ Ioo (0 : ℝ) 1,
        lowerSpectrumAt K x θ = ψ θ ∧ assouadSpectrumAt K x θ = φ θ) ↔
      Admissible d ψ ∧ Admissible d φ ∧ ∀ θ ∈ Ioo (0 : ℝ) 1, ψ θ ≤ φ θ
```

The sets of the "if" parts are compact and countable, and for one function the exponent has a
limit:

```lean
theorem exists_compact_countable_exact_spectrum (d : ℕ) [NeZero d] (φ : ℝ → ℝ)
    (hφ : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ φ θ ∧ φ θ ≤ d)
    (h1 : AntitoneOn (fun θ : ℝ => (1 - θ) * φ θ) (Ioo 0 1))
    (h2 : AntitoneOn (fun θ : ℝ => ((d : ℝ) - (1 - θ) * φ θ) / θ) (Ioo 0 1)) :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K.Countable ∧ (0 : Fin d → ℝ) ∈ K ∧
      K ⊆ closedBall 0 1 ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, Tendsto (scaleExponent K 0 θ) atTop (𝓝 (φ θ))
```

More statements:

```lean
/-- The limit of the pointwise Assouad spectrum as θ → 1 does not always exist. -/
theorem exists_assouadSpectrumAt_not_tendsto (d : ℕ) [NeZero d] :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K.Countable ∧ (0 : Fin d → ℝ) ∈ K ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, lowerSpectrumAt K 0 θ = assouadSpectrumAt K 0 θ) ∧
      ¬ ∃ L : ℝ, Tendsto (assouadSpectrumAt K 0) (𝓝[<] 1) (𝓝 L)

/-- If `K` has at most `C * r ^ (-s₀)` balls of radius `r` in its best cover, the points with
pointwise Assouad spectrum at least `γ` form a set of Hausdorff dimension at most
`(s₀ - (1 - θ) γ) / θ`. -/
theorem dimH_setOf_le_assouadSpectrumAt {d : ℕ} (K : Set (Fin d → ℝ))
    (hK : Bornology.IsBounded K) {s₀ C : ℝ}
    (hbox : ∀ r : ℝ, 0 < r → r ≤ 1 → (covNum K r : ℝ) ≤ C * r ^ (-s₀))
    {θ γ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    dimH {x | x ∈ K ∧ γ ≤ assouadSpectrumAt K x θ} ≤ ENNReal.ofReal ((s₀ - (1 - θ) * γ) / θ)

/-- For a uniformly self-embeddable set the box-counting exponent is a lower bound for the
pointwise Assouad spectrum at every point. -/
theorem le_assouadSpectrumAt_of_uniformlySelfEmbeddable {d : ℕ} {K : Set (Fin d → ℝ)} {a : ℝ}
    (hK : UniformlySelfEmbeddable K a) (hdiam : 0 < Metric.diam K)
    {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : ∃ᶠ δ in 𝓝[>] (0 : ℝ), δ ^ (-s) ≤ (covNum K δ : ℝ)) :
    s ≤ assouadSpectrumAt K x θ

/-- For a compact self-embeddable set the pointwise spectrum is the Assouad spectrum of the
set, for all θ, at each point of a dense Gδ subset. -/
theorem exists_dense_Gδ_assouadSpectrumAt_eq {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hse : SelfEmbeddable K) :
    ∃ G : Set (Fin d → ℝ), IsGδ G ∧ K ⊆ closure (G ∩ K) ∧
      ∀ x ∈ G ∩ K, ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrumAt K x θ = assouadSpectrum K θ

/-- Without uniformity the lower bound fails: a carpet with two columns and three rows. -/
theorem exists_selfEmbeddable_spectrum_lt_box :
    ∃ K : Set (Fin 2 → ℝ), IsCompact K ∧ SelfEmbeddable K ∧ ∃ x ∈ K, ∃ s : ℝ, 1 < s ∧
      (∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → c * r ^ (-s) ≤ (covNum K r : ℝ)) ∧
      ∀ θ ∈ Ico (Real.logb 3 2) 1, assouadSpectrumAt K x θ = 1

/-- The four local numbers of Käenmäki and Rutar are in this order. -/
theorem lowerDimAt_le_assouadDimAt_chain (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    0 ≤ lowerDimAt K x ∧ lowerDimAt K x ≤ lowerSpectrumAt K x θ ∧
      lowerSpectrumAt K x θ ≤ assouadSpectrumAt K x θ ∧
      assouadSpectrumAt K x θ ≤ assouadDimAt K x ∧ assouadDimAt K x ≤ d
```

`assouadSpectrum K θ` is the upper limit of the supremum over `x ∈ K` of `scaleExponent K x θ u`.
`SelfEmbeddable` and `UniformlySelfEmbeddable` are Definition 1.1 of Käenmäki and Rutar.
`covNum_eq_toNat_externalCoveringNumber` (`Necessity.lean`) says that `covNum` is Mathlib's
`Metric.externalCoveringNumber`.

| File | Lines | What it holds |
|---|---|---|
| `Fractals/Pointwise/Basic.lean` | 208 | `covNum`, `scaleExponent`, the two spectra, covers by balls, and the cover of a cube by smaller cubes. |
| `Fractals/Pointwise/Necessity.lean` | 483 | The two necessary conditions for both spectra, the bounds `0 ≤ spectrum ≤ d`, and the link to Mathlib's covering number. |
| `Fractals/Pointwise/Dimensions.lean` | 223 | The pointwise Assouad dimension and the pointwise lower dimension; the spectra lie between them. |
| `Fractals/Pointwise/Floor.lean` | 152 | Uniformly self-embeddable sets: the box-counting exponent is a lower bound at every point. |
| `Fractals/Pointwise/LevelSets.lean` | 594 | The bound for the Hausdorff dimension of the points with a large pointwise spectrum. |
| `Fractals/Pointwise/Generic.lean` | 565 | The Assouad spectrum of a set; for compact self-embeddable sets it is attained at the points of a dense Gδ subset (Baire category). |
| `Fractals/Pointwise/Euclid.lean` | 410 | The spectra do not change under maps that change distances by a bounded factor; Euclidean metric against maximum metric. |
| `Fractals/Pointwise/Grid.lean` | 175 | Finite cubic grids: covers and the lower bound for every cover. |
| `Fractals/Pointwise/Exact.lean` | 1051 | The construction: grids in dyadic shells about `0`; the lower and upper bound for the counts; the limit. |
| `Fractals/Pointwise/Joint.lean` | 454 | One set with a given lower spectrum and a given Assouad spectrum: a second family of grids in very few shells. |
| `Fractals/Pointwise/Oscillation.lean` | 147 | The function `d (1/2 + sin (log (1/(1-θ))) / 4)` satisfies the conditions and has no limit as `θ → 1`. |
| `Fractals/Pointwise/Classification.lean` | 210 | `Admissible`, the three equivalences, their Euclidean forms, and the set with no limit as `θ → 1`. |
| `Fractals/Pointwise/Carpet.lean` | 1019 | The carpet with the maps `(x/2, y/3)`, `(x/2, y/3 + 2/3)`, `(x/2 + 1/2, y/3)`: compact, self-embeddable, not uniformly self-embeddable, covering numbers at least `c r^(-s)` with `s = 1 + log₃ (3/2)`, and exponent `1` at the corner `(1, 0)` for `θ ≥ log₃ 2`. |

All theorems of this section rest on `propext`, `Classical.choice` and `Quot.sound` only.
On 9 December 2026 `lake build` and `lake build Audit` passed for the 38 modules of that time;
the record, with the SHA-256 hash of each new source file, is
`../research/2026-12-09-pointwise/lake-build.log`.

What is not in these files (written proofs in the note, checked by hand only): the set with the
same Assouad spectrum as a given compact set and pointwise spectrum `0` at every point (the case
of the Assouad spectrum `d` is now in `Invisible.lean`, see the second part below); the "if"
part for all four local numbers together (the chain above is the "only if" part); the formula
for the pointwise spectrum at every point of a Bedford–McMullen carpet; the value at the corner
of the carpet for `θ < log₃ 2`; the statements about packing dimension. One claim of the note is
false: for the carpets the spectrum at typical points for the McMullen measure need not increase
on `(0, log m / log n]` (example: 3 columns, 10 rows, column counts 1 and 2).

### Second part: the shape of the spectra, three scales, examples

Added on 9 December 2026, after the first part. These files answer the next questions about
the pointwise Assouad spectrum. As before: nobody has refereed the statements, and a specialist
may regard some of them as exercises. The inequality `assouadSpectrum_chain` for the Assouad
spectrum of a set is known (Rutar, *Attainable forms of Assouad spectra*, arXiv:2206.06921,
Theorem A; the paper calls this direction well known); it is formalized here because the
comparison needs it.

**How regular is a pointwise spectrum as a function of θ?** (`Shape.lean`) It is Lipschitz on
each interval `[a, b]` with `0 < a`, `b < 1`, so it is continuous. It has a limit at `θ → 0`.
The values `0` and `d` persist to the right. It can fall from `d` to `0` before any given
parameter.

```lean
theorem Admissible.abs_sub_le_of_mem_Icc (h : Admissible d φ) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |φ t - φ s| ≤ d / (a * (1 - b)) * |t - s|

theorem Admissible.exists_tendsto_zero (h : Admissible d φ) :
    ∃ L : ℝ, Tendsto φ (𝓝[>] 0) (𝓝 L)

theorem Admissible.eq_dim_of_eq_dim (h : Admissible d φ) {θ₁ θ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (hd : φ θ₁ = d) (hθ : θ ∈ Ico θ₁ 1) : φ θ = d

theorem admissible_drop (d : ℕ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) :
    Admissible d (fun θ => (d : ℝ) * max 0 (1 - θ / θ₀) / (1 - θ))
```

**Which values at several parameters are possible?** (`Shape.lean`) Exactly those that satisfy
the two inequalities at each pair of parameters. The class of the functions is closed under
maximum, minimum, convex combinations and suprema (`Admissible.sup`, `.inf`, `.convex`,
`admissible_sSup`).

```lean
theorem exists_assouadSpectrumAt_pair_iff (d : ℕ) [NeZero d] {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (h₂ : θ₂ ∈ Ioo (0 : ℝ) 1) (h12 : θ₁ < θ₂) (v₁ v₂ : ℝ) :
    (∃ K : Set (Fin d → ℝ), ∃ x ∈ K,
        assouadSpectrumAt K x θ₁ = v₁ ∧ assouadSpectrumAt K x θ₂ = v₂) ↔
      (0 ≤ v₁ ∧ v₁ ≤ d) ∧ (0 ≤ v₂ ∧ v₂ ≤ d) ∧ (1 - θ₂) * v₂ ≤ (1 - θ₁) * v₁ ∧
        θ₂ * ((1 - θ₁) * v₁) ≤ θ₁ * ((1 - θ₂) * v₂) + d * (θ₂ - θ₁)

theorem exists_admissible_interpolation (d : ℕ) {S : Set ℝ} {f : ℝ → ℝ}
    (hS : S ⊆ Ioo (0 : ℝ) 1) (hf0 : ∀ s ∈ S, 0 ≤ f s ∧ f s ≤ d)
    (hf1 : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → (1 - t) * f t ≤ (1 - s) * f s)
    (hf2 : ∀ s ∈ S, ∀ t ∈ S, s ≤ t →
      t * ((1 - s) * f s) ≤ s * ((1 - t) * f t) + d * (t - s)) :
    ∃ φ : ℝ → ℝ, Admissible d φ ∧ ∀ s ∈ S, φ s = f s
```

**How does the pointwise class compare with the Assouad spectra of sets?** (`Chain.lean`) For
three scales `2^(-η u) > 2^(-θ u) > 2^(-u)` a cover in two steps gives an inequality. At a
point, the first step uses the point and the second step uses the whole set:

```lean
theorem assouadSpectrumAt_chain {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ : θ < 1) :
    (1 - η) * assouadSpectrumAt K x η ≤
      (θ - η) * assouadSpectrumAt K x (η / θ) + (1 - θ) * assouadSpectrum K θ

theorem assouadSpectrum_chain {K : Set (Fin d → ℝ)} (hK : K.Nonempty)
    {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ : θ < 1) :
    (1 - η) * assouadSpectrum K η ≤
      (θ - η) * assouadSpectrum K (η / θ) + (1 - θ) * assouadSpectrum K θ

/-- Each Assouad spectrum of a set is the pointwise Assouad spectrum of a compact countable
set at one point. -/
theorem exists_pointwise_of_global (d : ℕ) [NeZero d] {K : Set (Fin d → ℝ)} (hK : K.Nonempty) :
    ∃ K' : Set (Fin d → ℝ), IsCompact K' ∧ K'.Countable ∧ (0 : Fin d → ℝ) ∈ K' ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, Tendsto (scaleExponent K' 0 θ) atTop (𝓝 (assouadSpectrum K θ))

/-- The converse is false: `θ ↦ d (1 - θ)` is a pointwise spectrum (`admissible_linear`), but
not the Assouad spectrum of a set. -/
theorem not_exists_assouadSpectrum_eq_linear (d : ℕ) [NeZero d] :
    ¬ ∃ K : Set (Fin d → ℝ), K.Nonempty ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrum K θ = (d : ℝ) * (1 - θ)

/-- If the pointwise spectrum reaches a bound `a` of the Assouad spectrum of the set, it stays
at `a`. -/
theorem assouadSpectrumAt_eq_of_eq_bound {K : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hx : x ∈ K) {a : ℝ} (ha : ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrum K θ ≤ a)
    {θ₁ θ : ℝ} (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (h : assouadSpectrumAt K x θ₁ = a)
    (hθ : θ ∈ Ico θ₁ 1) : assouadSpectrumAt K x θ = a
```

`antitoneOn_assouadSpectrumAt_second_of_le` is the second condition of the classification with
a bound `a` of the Assouad spectrum of the set in the place of `d`.

**Do the pointwise spectra of a set give its Assouad spectrum?** No (`Invisible.lean`):

```lean
theorem exists_compact_countable_invisible (d : ℕ) [NeZero d] :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K.Countable ∧
      (∀ x ∈ K, ∀ θ ∈ Ioo (0 : ℝ) 1, Tendsto (scaleExponent K x θ) atTop (𝓝 0)) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrum K θ = d)
```

But for a closed set they bound the Assouad spectrum of some part of the set, and a spectrum
that is the same at every point satisfies the inequality of Rutar (`Constant.lean`, Baire
category):

```lean
theorem exists_ball_assouadSpectrum_le {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    (hne : K.Nonempty) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {A : ℝ}
    (hA : ∀ x ∈ K, assouadSpectrumAt K x θ ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ ∈ K, ∃ ρ₀ > 0, assouadSpectrum (K ∩ closedBall x₀ ρ₀) θ ≤ A + ε

theorem rutar_of_forall_assouadSpectrumAt_eq {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    (hne : K.Nonempty) {φ : ℝ → ℝ}
    (h : ∀ x ∈ K, ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrumAt K x θ = φ θ)
    {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ : θ < 1) :
    0 ≤ (1 - η) * φ η - (1 - θ) * φ θ ∧
      (1 - η) * φ η - (1 - θ) * φ θ ≤ (θ - η) * φ (η / θ)
```

**Is the Hausdorff bound for the level sets attained?** Yes, in this example (`Comb.lean`).
`comb` is the product of `[0, 1]` and `{0} ∪ {1/n}` in the plane. It has at most `8 r^(-3/2)`
balls. At each point `(c, 0)` and for `θ < 1/2` the exponent has the limit `1 + 1/(2(1-θ))`,
which is greater than `3/2`. The bound of `dimH_setOf_le_assouadSpectrumAt` is then `1`, and:

```lean
theorem comb_dimH_levelSet {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    dimH {x | x ∈ comb ∧ 1 + 1 / (2 * (1 - θ)) ≤ assouadSpectrumAt comb x θ} = 1
```

**What is the spectrum at almost every point?** (`Typical.lean`)

```lean
theorem hausdorffMeasure_setOf_box_lt_assouadSpectrumAt (K : Set (Fin d → ℝ))
    (hK : Bornology.IsBounded K) {s₀ C : ℝ} (hs₀ : 0 < s₀)
    (hbox : ∀ r : ℝ, 0 < r → r ≤ 1 → (covNum K r : ℝ) ≤ C * r ^ (-s₀)) :
    μH[s₀] {x | x ∈ K ∧ ∃ θ ∈ Ioo (0 : ℝ) 1, s₀ < assouadSpectrumAt K x θ} = 0
```

`hausdorffMeasure_setOf_assouadSpectrumAt_ne` adds: for a uniformly self-embeddable set with
exponent exactly `s₀` the spectrum is the constant `s₀` at almost every point for this measure.
`le_box_of_tendsto_zero`: the limit of the spectrum at `θ → 0` is at most `s₀`.

**Which numbers are limit values of the exponent at a fixed θ?** (`Cluster.lean`) All numbers
between the two spectra, and no others:

```lean
theorem mapClusterPt_scaleExponent_iff {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {c : ℝ} :
    MapClusterPt c atTop (scaleExponent K x θ) ↔
      c ∈ Icc (lowerSpectrumAt K x θ) (assouadSpectrumAt K x θ)
```

**What changes for a measure at a point?** (`MeasureSpectrum.lean`) The exponent
`log₂ (μ(B(x, 2^(-θ u))) / μ(B(x, 2^(-u)))) / (u (1 - θ))` depends on one function of the
radius, and the three scales give an exact identity (`windowExponent_chain`). So the spectrum
of a measure at a point satisfies the inequality that fails for sets at a point:

```lean
theorem measureSpectrumAt_chain (h : DoublingAt μ x D) {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ)
    (hθ : θ < 1) :
    (1 - η) * measureSpectrumAt μ x η ≤
      (1 - θ) * measureSpectrumAt μ x θ + (θ - η) * measureSpectrumAt μ x (η / θ)
```

| File | Lines | What it holds |
|---|---|---|
| `Fractals/Pointwise/Shape.lean` | 576 | The two conditions at two parameters; the Lipschitz bound, continuity, the limit at `0`; the values `0` and `d` persist; maximum, minimum, convex combinations, suprema; the least function through a point; interpolation; the pairs of values at two parameters. |
| `Fractals/Pointwise/Chain.lean` | 516 | The cover in two steps; the three-scale inequalities at a point and for the set; the Assouad spectrum of a set satisfies the pointwise conditions; `d (1 - θ)` is not an Assouad spectrum of a set; the second condition with a bound of the Assouad spectrum. |
| `Fractals/Pointwise/Constant.lean` | 218 | Baire category in a closed set: a ball with uniform exponents; a part of the set with small Assouad spectrum; a spectrum that is the same at every point satisfies the inequality of Rutar. |
| `Fractals/Pointwise/Invisible.lean` | 616 | A compact countable set (very small, very fine grids in dyadic shells) with pointwise spectrum `0` at every point and Assouad spectrum `d`. |
| `Fractals/Pointwise/Comb.lean` | 515 | The set `[0, 1] × ({0} ∪ {1/n})`: covers, the limit of the exponent at the points `(c, 0)`, and the level set of Hausdorff dimension exactly `1`. |
| `Fractals/Pointwise/Typical.lean` | 90 | The spectrum is at most the box-counting exponent at almost every point for the Hausdorff measure of this exponent. |
| `Fractals/Pointwise/Cluster.lean` | 154 | The limit values of the exponent at a fixed parameter are the interval between the two spectra. |
| `Fractals/Pointwise/MeasureSpectrum.lean` | 308 | The exponent of one function on a window; the identity of the three scales; the pointwise Assouad spectrum of a measure and its two inequalities. |

All theorems of this second part rest on `propext`, `Classical.choice` and `Quot.sound` only.
`lake build` and `lake build Audit` passed for all 46 modules; the record is
`../research/2026-12-09-pointwise/lake-build-2.log`.

Two statements that complete the picture are not in these files. They follow from the proof of
Proposition 3.4 in Rutar's paper and were checked by hand only. In the sets of that proof
(homogeneous Moran sets) the count for the scales `δ` and `δ^(1/θ)` has the same lower and
upper bound at every point of the set. So (1) the pointwise Assouad spectrum of such a set is
the Assouad spectrum of the set at every point; with `rutar_of_forall_assouadSpectrumAt_eq`
this gives: a function with values in `[0, d]` is the pointwise Assouad spectrum of some
nonempty compact set at each of its points if and only if it satisfies the two inequalities of
Rutar. And (2) the natural measure on such a set has the same spectrum at every point, so each
function of Rutar's class is the pointwise Assouad spectrum of a measure at a point.

### Third part: the best error at a point, slopes, a chosen dimension at every point

Added on 9 December 2026, after the second part. Three subjects: the best learning rate at a
point, the slopes of the counts, and sets with a prescribed pointwise Assouad dimension. The
note with the mathematics, the proofs by hand and the experiments is
`../research/2026-12-09-pointwise/five-directions.md`. Nobody has refereed these statements.

**How fast can a value at one point be learned?** (`Learning.lean`) Data points are spread
evenly over `K` with the spacing `2^(-u)`. For a function with Hölder exponent `α` at `x`, the
mean over the window of radius `2^(-θu)` has a squared error of about
`max (window^(2α)) (1 / count)`. The best window gives the error `2^(-u e)` with

```lean
crossing α G = sSup ((fun θ => min (2 * α * θ) (G θ)) '' Ioo 0 1)
countRate K x θ u = (1 - θ) * scaleExponent K x θ u
learnExponent K x α u = crossing α (fun θ => countRate K x θ u)

/-- The best rate along a sequence of scales is given by the pointwise Assouad spectrum. -/
theorem limsup_learnExponent (hx : x ∈ K) (hα : 0 < α) :
    limsup (learnExponent K x α) atTop =
      crossing α (fun θ => (1 - θ) * assouadSpectrumAt K x θ)

/-- The rate at all scales is given by the pointwise lower spectrum. -/
theorem liminf_learnExponent (hx : x ∈ K) (hα : 0 < α) :
    liminf (learnExponent K x α) atTop =
      crossing α (fun θ => (1 - θ) * lowerSpectrumAt K x θ)

/-- The rate curve determines the spectrum. -/
theorem le_profile_iff (h : Admissible d φ) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) :
    c ≤ (1 - θ) * φ θ ↔ c ≤ crossing (c / (2 * θ)) (fun η => (1 - η) * φ η)

/-- Which rate curves occur. -/
theorem exists_learnExponent_eq_iff (d : ℕ) [NeZero d] (Λ : ℝ → ℝ) :
    (∃ K : Set (Fin d → ℝ), ∃ x ∈ K, ∀ α : ℝ, 0 < α →
        limsup (learnExponent K x α) atTop = Λ α) ↔
      ∃ φ : ℝ → ℝ, Admissible d φ ∧
        ∀ α : ℝ, 0 < α → Λ α = crossing α (fun θ => (1 - θ) * φ θ)
```

Also: a constant spectrum `s` gives the classical exponent `2αs/(2α+s)` (`crossing_const`), the
exponent is at most `2αd/(2α+d)` (`crossing_le_classical`), it does not decrease in `α`, and
`crossing α G / α` does not increase. `LocalMean.lean` has the error of a mean of noisy values:
at most `B² + σ²/|S|` (`mse_localMean_le`). The lower bound for all estimators (two functions
that the data cannot tell apart) is proved by hand in the note, not in Lean.

**What do the two conditions say about slopes?** (`Slopes.lean`) `winSlope` is the slope of the
count in the window size, `resSlope` the slope in the cell size, both between two parameters.

```lean
theorem admissible_iff_slopes :
    Admissible d φ ↔ (∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ φ θ ∧ φ θ ≤ d) ∧
      ∀ η ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioo (0 : ℝ) 1, η < θ →
        0 ≤ winSlope φ η θ ∧ resSlope φ η θ ≤ d
```

The estimate from two window sizes at one cell size converges to the window slope
(`tendsto_twoRadius`), and it can be larger than any given number in every dimension
(`exists_twoRadius_gt`).

**Which functions are the pointwise Assouad dimension of a set?** (`PrescribedTools.lean`,
`PrescribedSet.lean`, `Prescribed.lean`) Käenmäki and Rutar prove that the points where the
pointwise Assouad dimension is at least `s` form a Gδ set (Proposition 2.4 in version 2 of their
paper; here
`isGδ_setOf_le_assouadDimAt`). The new result is the converse for a compact set `X` in a
coordinate plane:

```lean
theorem exists_compact_assouadDimAt_eq_iff (D : ℕ) [NeZero D] {X : Set (Fin D → ℝ)}
    (hX : IsCompact X) (hflat : ∀ p ∈ X, p 0 = 0) (ψ : (Fin D → ℝ) → ℝ) :
    (∃ K : Set (Fin D → ℝ), IsCompact K ∧ X ⊆ K ∧ ∀ x ∈ X, assouadDimAt K x = ψ x) ↔
      (∀ x ∈ X, assouadDimAt X x ≤ ψ x) ∧ (∀ x ∈ X, ψ x ≤ D) ∧
        ∀ s : ℝ, ∃ G : Set (Fin D → ℝ), IsGδ G ∧ G ∩ X = {x | x ∈ X ∧ s ≤ ψ x}

/-- A compact set in the plane with dimension 2 at the irrational points of a segment and
dimension 1 at its rational points. -/
theorem exists_compact_irrational_two :
    ∃ K : Set (Fin 2 → ℝ), IsCompact K ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ![0, a] ∈ K) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, Irrational a → assouadDimAt K ![0, a] = 2) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ¬ Irrational a → assouadDimAt K ![0, a] = 1)
```

In `exists_compact_assouadDimAt_eq` the set `K` has only countably many points outside `X`.

| File | Lines | What it holds |
|---|---|---|
| `Fractals/Pointwise/Learning.lean` | 492 | The crossing value, the learning exponent, its upper and lower limit, the classical cases, the inverse map, the rate curves that occur. |
| `Fractals/Pointwise/Slopes.lean` | 180 | The two slopes, the two conditions as bounds for them, the estimate from two window sizes and its limit, an example with a large limit. |
| `Fractals/Pointwise/LocalMean.lean` | 83 | The mean squared error of a mean of values with bounded errors and independent noise. |
| `Fractals/Pointwise/PrescribedTools.lean` | 494 | Facts about the pointwise Assouad dimension, the Gδ property, open sets for a function with Gδ upper level sets, separated nets, counts for grids, a geometric sum. |
| `Fractals/Pointwise/PrescribedSet.lean` | 504 | The levels, the blocks, the nets, the set; it is compact; the lower bound for its dimension at each point of `X`. |
| `Fractals/Pointwise/Prescribed.lean` | 640 | The upper bound, the theorem, the necessary conditions, the equivalence, the example. |

All theorems of this third part rest on `propext`, `Classical.choice` and `Quot.sound` only.
`lake build` and `lake build Audit` passed for all 52 modules; the record is
`../research/2026-12-09-pointwise/lake-build-3.log`.

## How to check

The folder is a Lake project. It names its Lean version in `lean-toolchain` (4.35.0) and its
Mathlib revision in `lake-manifest.json` (the tag `v4.35.0`). With
[elan](https://leanprover-community.github.io/install/) installed:

```sh
cd lean
lake exe cache get     # download the compiled Mathlib; a few minutes
lake build             # compile all 52 modules of Fractals/
lake build Audit       # print the axioms that each main theorem depends on
```

`Fractals.lean` lists the modules in the order in which they depend on each other. `Audit.lean`
holds one `#print axioms` line for each main theorem. The expected answer is `propext`,
`Classical.choice` and `Quot.sound`; the two theorems on a = 7/10 show one more entry, the run of
the checker as compiled code.

On 2 December 2026 both commands passed on a machine with 32 threads. The record, with the
SHA-256 hash of every source file, is `../research/2026-12-02-lake/lake-build.log`. The workflow
`.github/workflows/lean.yml` runs the same two builds on GitHub when files in `lean/` change;
it has not yet run there.

The older scripts `check.sh`, `remote-build.sh` and `replay.sh` compiled the files one by one
against a Mathlib build on another machine. That build no longer exists, so these scripts are
kept only as a record of how the logs of November 2026 were made.
