# A bound for the Assouad dimension of the Takagi graph, checked by Lean

These files belong to chapters 5 and 6 of the topic *Open problems* (`/open/`). They are
written for Lean 4.35.0 with Mathlib. Nobody has refereed them.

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

Lean and Mathlib must be available. `check.sh` copies this folder to a machine that has
them and compiles the files there in the order given:

```sh
./check.sh main Fractals/Takagi.lean Fractals/Slices.lean Fractals/Assouad.lean \
  Fractals/Certificate.lean Fractals/CertData.lean Fractals/Main.lean \
  Fractals/Copies.lean Fractals/LevelSet.lean Fractals/AssouadLower.lean Fractals/Gap.lean \
  Fractals/LevelDim.lean Fractals/FormulaCover.lean Fractals/Formula.lean Fractals/Porous.lean
```

The script expects, on that machine, a folder `~/fractals-work/lean` with `build.sh` (a
copy of `remote-build.sh`) and `env.sh` (which sets `LEAN_PATH` to a built Mathlib). Set
`LEAN_HOST` to choose the machine. With a local Lean project that depends on Mathlib, the
six files can be compiled in the same order with `lake env lean`.
