# A bound for the Assouad dimension of the Takagi graph, checked by Lean

These files support *Open problems* (`/open/`) and its research notes. They are
written for Lean 4.35.0 with Mathlib. Nobody has refereed them. To compile them, see
[How to check](#how-to-check): `lake exe cache get`, then `lake build`.

On 15 November 2026 all 15 modules were rebuilt from the current sources in a fresh
directory on `ubuntu@linuxbox`. See
[`../research/2026-11-15-contributions/lean-replay.log`](../research/2026-11-15-contributions/lean-replay.log)
for source hashes and printed axiom dependencies. Run `bash lean/replay.sh` from the
repository root to reproduce the isolated replay (or set `LEAN_HOST`). This uses the
remote Mathlib environment in `~/fractals-work/lean/env.sh`, but reuses no project oleans.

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

Compile with

```
./check.sh <tag> Fractals/Takagi.lean Fractals/Assouad.lean Fractals/Shadows.lean \
  Fractals/Profile/Gauge.lean Fractals/Profile/Cantor.lean Fractals/Profile/Blocks.lean \
  Fractals/Profile/OpenSys.lean Fractals/Profile/Main.lean Fractals/Profile/Classification.lean \
  Fractals/Profile/Positive.lean \
  Fractals/TenTransitions.lean Fractals/ExpSums.lean Fractals/TwoMap.lean
```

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

## How to check

The folder is a Lake project. It names its Lean version in `lean-toolchain` (4.35.0) and its
Mathlib revision in `lake-manifest.json` (the tag `v4.35.0`). With
[elan](https://leanprover-community.github.io/install/) installed:

```sh
cd lean
lake exe cache get     # download the compiled Mathlib; a few minutes
lake build             # compile all 25 modules of Fractals/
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
