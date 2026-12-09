# Five directions from the pointwise Assouad spectrum

Date: 2026-12-09. This note continues the work on the pointwise Assouad spectrum
(`lean/Fractals/Pointwise/`, book page `/open/research/pointwise-spectrum/`).

Status marks used here:

- **Lean**: the statement is checked in Lean 4 with Mathlib (file and name are given).
- **Hand**: a full proof is in this note, not checked by a machine.
- **Sketch**: the main steps are given, details are missing.
- **Numeric**: checked by a computation only.
- **Open**: a question or a conjecture.

Checks. A second, independent read of all parts marked Hand or Sketch was made on 2026-12-09
by a helper that did not see the author's reasoning. It found one false statement (the first
form of Proposition 2.3), one sentence that said too much (on the window slope), a wrong
remark in Section 4.4 and gaps in Sections 1.3 and 5.4. All are corrected in this text. No
human specialist has read this note.

Notation. `K` is a subset of `R^d` with the max metric and `x` is a point of `K`.
`N_r(E)` is the least number of closed balls of radius `r` that cover `E`. For `0 < θ < 1`
and `u > 0` the window is `R = 2^(-θu)` and the cell size is `r = 2^(-u)`. The count rate is

    g_u(θ) = log2 N_r(K ∩ B(x, R)) / u,        scaleExponent = g_u(θ) / (1 - θ).

The pointwise Assouad spectrum `φ̄_x(θ)` is the upper limit of `g_u(θ)/(1-θ)` for `u → ∞`, and
the lower spectrum `φ̲_x(θ)` is the lower limit. The profile is `G(θ) = (1-θ) φ(θ)`.
The two rules for a function `φ` on `(0,1)` with values in `[0,d]` are:
Rule 1, `G` does not increase; Rule 2, `(d - G(θ))/θ` does not increase.
A function with both rules is called admissible (`Admissible d φ` in Lean).

---

## 1. The learning rate at one point

### 1.1 The question

Data points lie on a set `K`. Each data point `z` has a value `Y_z = f(z) + noise`. We want the
value `f(x)` at one point `x` of `K`. How fast does the best error go to zero when the data
become dense? The classical answer for a set of dimension `s` and a function with smoothness
`α` is the exponent `2α/(2α + s)` (per data point). This answer uses one number `s`. A set
that looks different at different pairs of scales has no single number `s`.

### 1.2 The model

- The design at the cell size `r` is a set `Z_r ⊂ K` whose points have mutual distances at
  least `r` and that comes within `r` of each point of `K` (a largest `r`-separated subset).
  We call this an evenly spread design.
- `Y_z = f(z) + ξ_z` for `z ∈ Z_r`, with independent noise `ξ_z` of law `N(0, σ²)`.
- The class `C(α, L)` is the set of all `f : K → R` with `|f(y) - f(x)| ≤ L |y - x|^α` for all
  `y ∈ K` (Hölder condition at the point `x`, any `α > 0`).
- The minimax risk is `ℛ(r) = inf over estimators T of sup over f in C(α, L) of E (T - f(x))²`.

Let `N(h)` be the number of design points in `B(x, h)`, and let

    h* = sup { h > 0 : L² h^(2α) N(h) ≤ σ² }.

**Proposition 1.1 (Hand).** `L² h*^(2α) / 8 ≤ ℛ(r) ≤ 2 L² h*^(2α)`.

*Proof.* Upper bound. Let `T_h` be the mean of the values `Y_z` over the design points in
`B(x, h)`. Its bias is at most `L h^α`, because each `f(z)` in the mean differs from `f(x)` by at
most `L h^α`. Its variance is `σ²/N(h)`. So the risk is at most `L² h^(2α) + σ²/N(h)`
(Lean: `mse_localMean_le` in `LocalMean.lean`, for independent noise with mean `0` and variance at
most `σ²`). For `h > h*` we have `σ²/N(h) < L² h^(2α)`, so the risk is less than `2 L² h^(2α)`.
Let `h` go down to `h*`.

Lower bound. Let `h < h*`, `f₀ = 0` and `f₁(y) = L (h^α - |y - x|^α)₊`. Both are in `C(α, L)`:
`|f₁(y) - f₁(x)| = L min(|y-x|^α, h^α)`. They differ at `x` by `L h^α`. The data laws are two
Gaussian vectors with the same covariance. Their Kullback–Leibler divergence is
`Σ_z f₁(z)² / (2σ²) ≤ N(h) L² h^(2α) / (2σ²) ≤ 1/2`. By Pinsker's inequality the total variation
distance `TV` is at most `1/2`. The two-point bound in its averaged form is: for two laws `P₀`,
`P₁` and two values at distance `δ`, each estimator `T` has
`max_i E_i (T - θ_i)² ≥ (δ²/4)(1 - TV)`. (For each number `a`,
`(a - θ₀)² + (a - θ₁)² ≥ δ²/2`; integrate this against the smaller of the two densities, whose
total mass is `1 - TV`, and take half.) With `δ = L h^α` this gives
`ℛ ≥ (L² h^(2α)/4)(1 - 1/2) = L² h^(2α) / 8`. Let `h` go up to `h*`. ∎

So the best error is fixed by the place where the bias `h^(2α)` and the inverse count `1/N(h)`
cross. In the tied scales `h = 2^(-θu)`, `r = 2^(-u)` this is the crossing of the line
`θ ↦ 2αθ` and the count rate `θ ↦ g_u(θ)`.

### 1.3 The theorem

Define the crossing value of a profile `G` and the learning exponent at the scale `u`:

    crossing α G = sup over θ in (0,1) of min(2αθ, G(θ)),
    e_u(α) = crossing α g_u.

**Theorem 1.2 (Lean, `Learning.lean`).** Let `x ∈ K ⊂ R^d` and `α > 0`. Then

    limsup_{u→∞} e_u(α) = sup_θ min(2αθ, (1-θ) φ̄_x(θ))      (limsup_learnExponent)
    liminf_{u→∞} e_u(α) = sup_θ min(2αθ, (1-θ) φ̲_x(θ))      (liminf_learnExponent)

The step that makes both lines true is this: for a fixed `u` the count rate `g_u(θ)` does not
increase in `θ` (`countRate_antitoneOn`). So `c < e_u(α)` gives `c < g_u(c/(2α))`
(`lt_of_lt_crossing`): the crossing is tested at the one parameter `θ = c/(2α)`, the same for
all `u`. This is why the lower limit of the best exponent is given by the lower spectrum. For
general families of functions the lower limit of a supremum is not the supremum of the lower
limits.

**Theorem 1.3 (Hand; uses 1.1 and 1.2).** In the model of 1.2, with `r = 2^(-u)`:

    limsup_{u→∞} -log2 ℛ(2^(-u)) / u = Λ̄_x(α) := sup_θ min(2αθ, (1-θ) φ̄_x(θ)),
    liminf_{u→∞} -log2 ℛ(2^(-u)) / u = Λ̲_x(α) := sup_θ min(2αθ, (1-θ) φ̲_x(θ)).

*Proof.* A separated net is compared with covering numbers by
`N_r(K ∩ B(x, h - r)) ≤ N(h) ≤ N_{r/3}(K ∩ B(x, h))`. The first inequality holds because the
balls of radius `r` about the design points within `r` of `K ∩ B(x, h-r)` cover that set. The
second holds because a ball of radius `r/3` has at most one design point
(`card_le_of_separated` in `Basic.lean`).

Here `u` is a real number, as in `Learning.lean`, and `0 ≤ e_u(α) ≤ 2α`. We use the finite
bound `g_u(θ) ≤ d(1-θ) + d/u` (`scaleExponent_le`); it gives
`e_u(α) ≤ 2αd/(2α+d) + O(1/u)`, so the crossing parameter stays away from `1`. By the proof of
`lt_of_lt_crossing`, `e_u(α) = 2αθ_c` with `θ_c = sup {θ : 2αθ ≤ g_u(θ)}`.

Risk from above. If `h ≥ 2r` and `N_r(K ∩ B(x, h/2)) L² h^(2α) ≥ σ²`, then
`ℛ ≤ 2 L² h^(2α)`. With `h = 2^(-θu)` the condition is `g_u(θ + 1/u) u ≥ 2αθu + c₁`. The
largest such `θ` is, up to `O(1/u)`, the crossing of `2αθ` and `g_u`, because `g_u` does not
increase and the shift by `1/u` in the argument changes the crossing value by at most `2α/u`:
take `θ = θ₁ - c₂/u` for a `θ₁ ≤ θ_c` with `2αθ₁` near `e_u(α)`. So
`-log2 ℛ / u ≥ e_u(α) - O(1/u)`. (If `e_u(α)` is itself `O(1/u)` this `θ` can be negative; then
use the trivial bound `ℛ ≤ L² + σ²` from the window `h = 1`.)

Risk from below. If `N_{r/3}(K ∩ B(x, h)) L² h^(2α) ≤ σ²` then `ℛ ≥ L² h^(2α)/8`. The cell size
`r/3` is `2^(-u')` with `u' = u + log2 3`. The same argument gives
`-log2 ℛ / u ≤ e_{u'}(α) u'/u + O(1/u)`. The upper and lower limits of `e_{u'}(α) u'/u` are those
of `e_u(α)`. Now use Theorem 1.2. ∎

### 1.4 What this says (the new reading)

**(a) Smoothness chooses the pair of scales.** A profile `G = (1-θ)φ` of an admissible `φ` is
continuous, so the crossing is attained at a parameter `θ*` with `2αθ* = (1-θ*) φ(θ*) = Λ`.
Then `θ* = Λ/(2α)` and `1 - θ* = Λ/φ(θ*)`, so

    1/Λ(α) = 1/(2α) + 1/φ(θ*),          θ* = φ(θ*) / (2α + φ(θ*)).

(This needs that `G` is not `0` everywhere.) This is the classical formula `Λ = 2αs/(2α+s)`
with `s = φ_x(θ*)`. So the dimension that matters for learning with smoothness `α` is the
spectrum at the parameter `θ*`. A rough function (small `α`) uses a small window compared with
the cell size: `θ*` goes up to the largest parameter where `G` is positive (to `1` if the
spectrum is positive near `1`), and the rate feels the Assouad end of the spectrum. A smooth
function (large `α`) uses a large window, `θ*` near `0`: it feels the box-dimension end. (Lean for the constant case: `crossing_const`,
`limsup_learnExponent_of_const`.)

**(b) The rate curve and the spectrum hold the same information.**
Lean: for an admissible `φ`, `0 < θ < 1` and `c > 0`,

    c ≤ (1-θ) φ(θ)   ⟺   c ≤ crossing (c/(2θ)) G                (le_profile_iff)

and two admissible functions with the same crossing values for all `α > 0` are equal
(`eq_of_crossing_eq`). So the function `α ↦ Λ̄_x(α)` determines `φ̄_x`, and the reverse. The
pointwise Assouad spectrum at `x` is exactly the dependence of the best learning rate at `x` on
the smoothness.

**(c) Which rate curves occur.** Lean (`exists_learnExponent_eq_iff`,
`exists_learnExponents_eq_iff`): a function `Λ` on `(0, ∞)` is the upper rate curve of some
point of some set in `R^d` if and only if `Λ(α) = crossing α G` for the profile `G` of an
admissible function. The pair (lower curve, upper curve) is characterized in the same way by
two admissible functions `ψ ≤ φ`. Consequences in Lean: `Λ` does not decrease
(`crossing_mono`), `Λ(α)/α` does not increase (`crossing_div_antitone`), and
`Λ(α) ≤ 2αd/(2α+d)` (`crossing_le_classical`). Here `Λ` is the exponent in the cell size: the
error is `r^Λ`. At a given cell size the full space `R^d` has the most data near `x`, so it has
the largest exponent. (In the number of data points the comparison goes the other way.)

Remark (Hand). The two facts "`Λ` does not decrease" and "`Λ(α)/α` does not increase" hold for
every profile `G ≥ 0`. They say that the crossing parameter `θ* = Λ(α)/(2α)` goes down and the
crossing value goes up when `α` grows; so the profile that is read from `Λ` does not increase,
which is Rule 1. Rule 2 becomes: `α (d/Λ(α) - 1)` does not decrease. (At the crossing,
`(d - G(θ*))/θ* = 2α (d/Λ(α) - 1)`, and `θ*` does not increase in `α`.)

**(d) The rate can change its form at a critical smoothness.** Let `K_p` be the segment
`[0,1] × {0}` and the segments `[0,1] × {n^(-p)}`, `n ≥ 1`, and `x = (1/2, 0)`. At the cell size
`r` the segments below the height `r^(p/(p+1))` are closer than `r` and the design fills that
strip. A count gives `G(θ) = min(2 - 2θ, 1 - θ + 1/(p+1))`, with a corner at `θ = p/(p+1)`. So

    Λ(α) = 2α/(1 + α)                        for α ≤ 1/p   (the rate of the plane),
    Λ(α) = 2α (p+2) / ((p+1)(2α+1))          for α ≥ 1/p.

For rough functions the point behaves like a point of the plane. For smooth functions the
exponent is smaller than that of the plane: it is the exponent `2α/(2α+1)` of one segment times
`(p+2)/(p+1)`. The change is at `α = 1/p`. (Hand for the count; Numeric below.)

### 1.5 Numeric check

`scripts/research/pointwise/learning_rate.py` builds the design on the grid, uses the worst
function `f(y) = |y-x|^α`, takes the least mean squared error of the local mean over all
windows, and reports the slope of `-log2(error)` between the sizes `u = 12, 14, …, 22`.

| set, point | α | slope at u = 20…22 | predicted Λ |
|---|---|---|---|
| p = 1, bottom | 0.25 | 0.398 | 0.400 |
| p = 1, bottom | 0.5 | 0.666 | 0.667 |
| p = 1, bottom | 1 | 1.000 | 1.000 |
| p = 1, bottom | 2 | 1.208 (falls slowly) | 1.200 |
| p = 2, bottom | 0.25 | 0.398 | 0.400 |
| p = 2, bottom | 0.5 | 0.666 | 0.667 |
| p = 2, bottom | 1 | 0.902 (falls slowly) | 0.889 |
| p = 2, bottom | 2 | 1.072 (falls slowly) | 1.067 |
| one segment | 0.25, 0.5, 1, 2 | 0.333, 0.500, 0.667, 0.800 | 0.333, 0.500, 0.667, 0.800 |

A Monte Carlo run with real noise (`u = 10`, 4000 runs) gave `1.074e-2` against the formula
`1.069e-2` (`α = 0.5`) and `9.44e-4` against `9.10e-4` (`α = 1`).

### 1.6 Limits of the result

- The design is evenly spread. For a random sample from a measure the count in a window is
  about (sample size) × (mass of the window). Then one function of one scale, the mass of the
  ball, fixes the rate; this is the known theory (Kpotufe, arXiv:1110.4300). The two-scale
  object for random samples is the spectrum of the measure (Section 3).
- For `α > 1` the class `C(α, L)` asks that `f` is flat at `x`. For the usual Hölder classes with
  `α > 1` one needs local polynomials and a condition on the design; this is not done here.
- The noise is Gaussian in the lower bound.

---

## 2. Three slopes, and what dimension estimates of data measure

### 2.1 The statement

For a count `N(R, r)` at a point there are three natural exponents.

- The **window slope**: how the count grows with the window at a fixed cell size.
- The **cell slope**: how the count grows when the cell size goes down at a fixed window.
- The **tied exponent** `G(θ) = log N / log(1/r)` with `R = r^θ`.

In the tied scales `R = 2^(-θu)`, `r = 2^(-u)`, with `log2 N = u G(θ)`:

    window slope  = d log N / d log R         = -G'(θ),
    cell slope    = d log N / d log(1/r)      = G(θ) - θ G'(θ).

**Proposition 2.1 (Lean, `Slopes.lean`).** For `η < θ` in `(0,1)` let

    winSlope φ η θ = ((1-η)φ(η) - (1-θ)φ(θ)) / (θ - η),
    resSlope φ η θ = (θ (1-η)φ(η) - η (1-θ)φ(θ)) / (θ - η).

Then `resSlope = (1-η)φ(η) + η winSlope = (1-θ)φ(θ) + θ winSlope`
(`resSlope_eq_left`, `resSlope_eq_right`), and

    φ is admissible   ⟺   0 ≤ φ ≤ d,  winSlope ≥ 0  and  resSlope ≤ d  for all η < θ
                                                              (admissible_iff_slopes).

So the two rules are one-sided bounds for two different slopes: Rule 1 says that the window
slope is at least `0`; Rule 2 says that the cell slope is at most the dimension `d` of the
space. For the window slope the two identities above give only
`winSlope ≤ (d - (1-θ)φ(θ))/θ`. This bound is larger than `d` and grows without limit when
`θ → 0`. So the window slope can be larger than the dimension of the space, and there is no
bound that holds for all `θ`:

**Proposition 2.2 (Lean).** If the limits `a = lim scaleExponent(η)`, `b = lim scaleExponent(θ)`
exist, then the estimate from two window sizes at one cell size,

    twoRadius(η, θ, u) = (log2 N(2^(-ηu), 2^(-u)) - log2 N(2^(-θu), 2^(-u))) / ((θ-η) u),

converges to `((1-η)a - (1-θ)b)/(θ-η)` (`tendsto_twoRadius`). For each `d ≥ 1` and each number
`M` there is a compact countable set in `R^d` and parameters `η < θ` for which this limit is
larger than `M` (`exists_twoRadius_gt`).

The spectrum is the mean of the window slope: `G` is locally Lipschitz (by the two rules) and
`G(1-) = 0`, so `φ(θ) = (1/(1-θ)) ∫_θ^1 (-G'(η)) dη` (Hand).

### 2.2 What neighbour-distance estimates measure

The maximum likelihood estimate of Levina and Bickel from the `k` nearest neighbours of `x`
with distances `T_1 ≤ … ≤ T_k` is `m = (k-1) / Σ_{i<k} log(T_k/T_i)`. With the counting function
`N(ρ)` (number of data points within `ρ` of `x`, the point `x` itself not counted), summation by
parts gives the exact identity

    Σ_{i<k} log(T_k / T_i) = ∫_{T_1}^{T_k} N(ρ) dρ/ρ.

(If the integral goes up to a radius `R ≥ T_k`, the term `N(R) log(R/T_k)` is added.)

**Proposition 2.3 (Hand; Numeric for two sets).** Take an evenly spread design at the cell size
`2^(-u)` and all neighbours within `R = 2^(-θu)`. Assume that the count is regular in the
window: `N(ρ)/N(R) → (ρ/R)^s` for each fixed ratio `ρ/R` in `(0, 1]`, with a bound
`N(ρ)/N(R) ≤ C (ρ/R)^c` for some `c > 0`. Then the estimate `m` tends to `s`, and `s` is the window
slope `-G'(θ)`. (By the identity, `1/m` is `∫ (N(ρ)/N(R)) dρ/ρ`, which tends to
`∫_0^1 t^(s-1) dt = 1/s`.)

Without the regularity the estimate is not the window slope. Example (found by the referee
read): `K` is the origin and the segments `{2^(-i)} × [0, 2^(-i)]`, `x` is the origin. All design
points of the segment `i` have the distance `2^(-i)` from `x` in the max metric. Here
`G(θ) = 1 - θ`, so the window slope is `1`, but the estimate tends to `1/ln 2 ≈ 1.44`.

So, for regular counts, the estimate is the window slope. It is not the spectrum, not the box
dimension and not the Assouad dimension. One set gives different numbers for the three
exponents:

| set, point | window slope | cell slope | tied exponent `G(θ)` |
|---|---|---|---|
| comb (segments at heights `1/n`), bottom point, `θ < 1/2` | 1 | 3/2 | `3/2 - θ` |
| the same, `θ > 1/2` | 2 | 2 | `2 - 2θ` |
| cusp `0 ≤ y ≤ t^a` in the plane, tip, `θ < 1/a` | `1 + a` | 2 | `2 - (1+a)θ` |

At the tip of a cusp with `a = 2` the window slope is `3`, in the plane. A neighbour-distance
estimate there is larger than the dimension of the space. This is correct behaviour of the
estimate, and Rule 2 explains it: the cell slope is at most the dimension, and the window
slope is at most `(d - G(θ))/θ`. The cusp attains this bound: `(2 - G(θ))/θ = 1 + a`.

### 2.3 Numeric check

`scripts/research/pointwise/three_slopes.py` (exact counts on a grid):

- Comb, cell size `2^-20`. Window slope: `1.935, 1.983, 1.996` at `θ = 0.8, 0.7, 0.6` and
  `1.099, 1.023, 1.006` at `θ = 0.4, 0.3, 0.2`. Prediction: `2` and `1`.
- Comb, cell slope: `1.987` at `θ = 0.67`; `1.523, 1.503, 1.501` at `θ = 0.33, 0.20, 0.15`.
  Prediction: `2` and `1.5`.
- Comb, neighbour estimate at the cell size `2^-16`: `2.21, 2.04` at `θ = 0.81, 0.69`;
  `1.37, 1.21, 1.12` at `θ = 0.38, 0.31, 0.25` (goes to `1` slowly: the window still holds the
  part of the design with slope `2`).
- Cusp `y ≤ t²`: window slope `3.000, 2.998, 2.973`; cell slope `2.000, 1.999, 1.987`;
  neighbour estimate `2.84, 2.96, 2.99` for `k = 22 417, 175 945, 1 400 709`.

### 2.4 Real embeddings

`scripts/research/pointwise/embedding_scales.py` reads token embedding tables of two language
models from a local cache (no download): MiniLM-L6 (30 522 tokens, dimension 384) and
Qwen3-0.6B (151 936 tokens, dimension 1024). For 400 random base tokens it sorts the distances
to all tokens. Medians:

| table | octaves from nearest to farthest token | neighbour estimate at k = 10 / 100 / 1000 / 10000 |
|---|---|---|
| MiniLM, raw | 1.04 | 60 / 145 / 127 / 11 |
| MiniLM, rows of length 1 | 0.77 | 23 / 36 / 45 / 38 |
| Qwen3, raw | 1.02 | 65 / 337 / 2285 / 8 |
| Qwen3, rows of length 1 | 0.83 | 18 / 47 / 371 / 29 |
| Gaussian cloud, 30 522 × 384 | 0.37 | 117 / 97 / 77 / 48 |
| cube of dimension 10, 30 522 points | 2.56 | 9.3 / 8.5 / 7.8 / 6.4 |

What this shows.

1. All distances from a token lie within about one octave. A limit with two tied scales
   `R = r^θ`, `r → 0`, cannot be measured on such data. What can be measured is the finite count
   table and its slopes.
2. The estimate depends strongly on the number of neighbours, and not in one direction. The
   single number "the local dimension of the token" does not exist for these tables.
3. For Qwen3 the median estimate at `k = 1000` is `2285`, more than the dimension `1024` of the
   space. Between the ranks 300 and 1000 the distance grows by a factor of about `1.00001`:
   many tokens sit at almost the same distance from a typical token (probably a cluster of
   rarely used tokens with almost equal rows). This is the finite form of Proposition 2.2: a
   small growth of the window shows a dense far cluster, so the window slope is very large.
4. The honest use of the theory on such data is the vocabulary of 2.1 (say which slope you
   estimate, and between which two scales), not a measured spectrum.

---
## 3. Level sets of the pointwise spectrum of a measure

### 3.1 Setting

`Σ` is the space of all sequences `x = (x_1, x_2, …)` with digits in `{0, …, m-1}`. The
distance of `x ≠ y` is `m^(-n)`, where `n` is the length of the common start of `x` and `y`. A
closed ball of radius `m^(-n)` is a cylinder of length `n`. The Hausdorff dimension of `Σ` is `1`.
`ν` is the Bernoulli measure with weights `p_i > 0`. Let `g(i) = -log_m p_i` and
`S_n(x) = g(x_1) + … + g(x_n) = -log_m ν(cylinder of length n at x)`.

The pointwise Assouad spectrum of a measure at `x` compares the mass of two balls with tied
radii: it is the least `s` with `ν(B(x,R)) / ν(B(x,R^(1/θ))) ≤ C (R / R^(1/θ))^s` for all small `R`.
For `R = m^(-K)` the ratio of the masses is `m^(S_K' - S_K)` with `K' = ⌈K/θ⌉`. So

    dim_A^θ(ν, x) = D_θ(x) := limsup_{K→∞} A_K(x),
    A_K(x) = (g(x_{K+1}) + … + g(x_{K'})) / (K' - K),     K' = ⌈K/θ⌉.

`D_θ(x)` is the upper limit of the mean of `g` over the windows of digits from `K` to `K/θ`.
The length of the window is a fixed multiple of its start. (Radii that are not powers of `m`
change the window by at most `1/θ + 2` digits.)

The classical spectrum is `f(α) = dim_H { x : S_n(x)/n → α }`. By the theorem of Besicovitch
and Eggleston, `f(α)` is the largest value of `h(q)/log m` over the probability vectors `q` with
`Σ q_i g(i) = α`, where `h` is the entropy. `f` is concave and continuous on `[g_min, g_max]`,
and `f(α₀) = 1` at `α₀ = (1/m) Σ g(i)`.

### 3.2 The theorem

**Theorem 3.1 (Hand).** Let `0 < θ < 1`.

1. For `g_min ≤ α ≤ α₀`:  `dim_H { D_θ = α } = dim_H { D_θ ≤ α } = f(α)`.
2. For `α₀ ≤ α ≤ g_max`:  `dim_H { D_θ = α } = dim_H { D_θ ≥ α } = θ + (1-θ) f(α)`.

In one formula, for `g_min ≤ α ≤ g_max`: let `F_0 = f` (the classical spectrum) and `F_1(α) = max_{β ≤ α} f(β)` (the
spectrum of the pointwise Assouad dimension of the measure, Anttila and Suomala,
arXiv:2401.03953). Then

    dim_H { x : dim_A^θ(ν, x) = α } = θ F_1(α) + (1-θ) F_0(α).

The level sets of the spectrum at the parameter `θ` have the dimension of the straight line
between the two known cases.

*Proof of 1.* First, `limsup S_n/n ≤ D_θ(x)`. Let `c > D_θ(x)` and `K₀` with `A_K ≤ c` for
`K ≥ K₀`. For a large `n` let `n_0 = n` and let `n_{j+1}` be the largest `K` with `⌈K/θ⌉ ≤ n_j`.
The windows `(n_{j+1}, ⌈n_{j+1}/θ⌉]` cover `(K₀/θ, n]` except at most `1/θ + 1` digits per step,
and there are at most `C log n` steps. So `S_n ≤ c n + O(log n)`.
Hence `{D_θ ≤ α} ⊂ {liminf S_n/n ≤ α}`. This set has dimension at most `f(α)` for `α ≤ α₀`: for
`ε > 0` it is covered, for each `n₀`, by the cylinders of length `n ≥ n₀` with `S_n ≤ (α+ε) n`,
and there are at most `(n+1)^m m^(n F_1(α+ε))` of them (count by types), where
`F_1(α+ε) = f(α+ε)` when `α + ε ≤ α₀`. (For `α = α₀` the bound `1` is trivial.)
In the other direction, if `S_n/n → α` then `A_K → α`, because
`A_K = (S_K' - S_K)/(K' - K)` and `K'/(K' - K)` is bounded. So
`{S_n/n → α} ⊂ {D_θ = α}`, and the first set has dimension `f(α)`.

*Proof of 2, upper bound.* Let `α ≥ α₀` and `ε > 0`. A point of `{D_θ ≥ α}` has
`A_K(x) ≥ α - ε` for infinitely many `K`. For one `K`, the set `{A_K ≥ α - ε}` is a union of
cylinders of length `K'`: the first `K` digits are free (`m^K` choices), and the `n = K' - K`
digits of the window have a mean of `g` at least `α - ε` (at most `(n+1)^m m^(n f*(α-ε))`
choices, where `f*(c) = max_{β ≥ c} f(β)`). For `t > θ + (1-θ) f*(α - ε)` the sum over `K` of
`m^K (n+1)^m m^(n f*(α-ε)) m^(-t K')` is finite, because `K ≈ θK'` and `n ≈ (1-θ)K'`. So the
dimension is at most `θ + (1-θ) f*(α-ε)`. Let `ε → 0`; `f* = f` on `[α₀, g_max]`.

*Proof of 2, lower bound.* Take `q` with `Σ q_i g(i) = α` and `h(q)/log m = f(α)`. Take numbers
`K_1 < K_2 < …` with `K_j'/K_{j+1} → 0`, and the windows `W_j = (K_j, K_j']`. Let `μ` be the
product measure on `Σ` whose digit at the place `l` has the law `q` if `l` is in a window, and
the uniform law if not.

(a) `μ`-almost every `x` has `D_θ(x) = α`. By Hoeffding's inequality, for each `K` the mean
`A_K` differs from its expectation by more than `ε` with probability at most
`2 exp(-c ε² (K' - K))`. The sum over `K` is finite, so almost surely `A_K - E A_K → 0`. The
expectation is `λ α + (1-λ) α₀`, where `λ` is the part of the window `(K, K']` that lies in the
windows `W_j`. It is at most `α` (because `α₀ ≤ α`), and it is `α` for `K = K_j`.

(b) `μ`-almost every `x` has
`liminf -log_m μ(cylinder of length n at x)/n = θ + (1-θ) f(α)`. The sum
`-log_m μ(…) = Σ_{l ≤ n} Y_l` has independent bounded terms with `E Y_l = 1` outside the windows
and `E Y_l = f(α)` inside. By the strong law, the sum is `n - (1 - f(α)) I(n) + o(n)`, where
`I(n)` is the number of places `l ≤ n` in the windows. The largest values of `I(n)/n` are at
`n = K_j'`, and `I(K_j')/K_j' → 1 - θ`.

By the mass distribution principle, `dim_H {D_θ = α} ≥ θ + (1-θ) f(α)`. ∎

Remarks.

- Let a self-similar set have `m` maps of the same ratio `ρ` and the strong separation
  condition (in the line this needs `ρ < 1/m`). Its coding map is bi-Lipschitz for the metric
  `ρ^n` on `Σ`. So the one-formula form of Theorem 3.1 holds for the self-similar measures on
  such sets, with `f` and `F_1` taken in that metric (all values are multiplied by
  `log m / log(1/ρ)`).
- The limit `θ → 1` gives the formula of Anttila and Suomala for the pointwise Assouad
  dimension, and `θ → 0` gives the classical spectrum.
- The top level. If one digit has the least weight, `f(g_max) = 0` and
  `dim_H {D_θ = g_max} = θ`. The points of this set have windows `(K, K/θ]` that are almost full
  of that digit. This is the known size of the set of numbers that are within `m^(-K/θ)` of a
  rational `a/m^K` for infinitely many `K` (a Jarník–Besicovitch set for one base).

### 3.3 All parameters at once

**Proposition 3.2 (Hand).** For each function `ψ`,
`dim_H { x : D_θ(x) = ψ(θ) for all θ } ≤ inf_θ [θ F_1(ψ(θ)) + (1-θ) F_0(ψ(θ))]`.
For the measure `μ` of the proof (windows of the ratio `θ₀`, law `q`, `α ≥ α₀`) almost every
point has

    D_θ(x) = α                                   for θ ≥ θ₀,
    D_θ(x) = α₀ + (α - α₀)(1-θ₀)/(1-θ)           for θ ≤ θ₀,

and for this function `ψ` the bound is an equality, with the value `θ₀ + (1-θ₀) f(α)`.

*Proof.* The bound is Theorem 3.1 at each `θ`. For `μ`: Hoeffding's inequality and the
Borel–Cantelli lemma for all windows `(K, K'']` with `K'' ≥ (1+c)K` show that almost surely
each long window has a mean within `ε` of its expectation. The expectation is
`α₀ + (α - α₀) λ`. For `θ ≥ θ₀` the window `(K_j, K_j/θ]` lies in `W_j`, so `λ = 1` occurs. For
`θ < θ₀` the largest `λ` is for the window that ends at the end of `W_j`, and it is
`(1-θ₀)/(1-θ)`. For the equality: at `θ = θ₀` the bound is `θ₀ + (1-θ₀) f(α)`, which is the
dimension of `μ`. For `θ > θ₀` the value `θ + (1-θ) f(α)` is larger. For `θ < θ₀`, concavity of
`f` gives `f(ψ(θ)) ≥ λ f(α) + (1 - λ)`, and then `θ + (1-θ) f(ψ(θ)) ≥ θ₀ + (1-θ₀) f(α)`. ∎

**Question 3.3 (Open).** (a) Which functions `θ ↦ D_θ(x)` occur at points of `Σ`? Necessary
conditions come from cutting a window in two: for `θ < η`,
`(1/θ - 1) A_K^θ = (1/η - 1) A_K^η + (1/θ - 1/η) A_{K/η}^{θ/η}`. (b) Is the bound of
Proposition 3.2 an equality for every function that occurs? (c) The same for unequal ratios,
where the windows are in the scale and not in the number of digits.

---

## 4. Prescribing the pointwise Assouad dimension at every point

### 4.1 The question

Käenmäki and Rutar (arXiv:2309.11971, Proposition 2.4 in version 2 of the PDF) show that for each set `K` and each `s`
the set `{x : dim_A(K, x) ≥ s}` is a Gδ set, so `x ↦ dim_A(K, x)` is a function of Baire class 2.
Is this the only restriction? The pointwise Assouad dimension is
`dim_A(K, x) = inf { s : N_r(K ∩ B(x, R)) ≤ C (R/r)^s for all 0 < r ≤ R < ρ }`.

### 4.2 The theorem

A set `X ⊂ R^D` is called flat here if `p_0 = 0` for each point `p` of `X` (it lies in a
coordinate plane). Each compact set of `R^d` is flat in `R^(d+1)`, with the same pointwise
Assouad dimensions.

**Theorem 4.1 (Lean, `Prescribed.lean`: `exists_compact_assouadDimAt_eq`).** Let `D ≥ 1`, let
`X ⊂ R^D` be compact and flat, and let `ψ : X → R` satisfy

1. `dim_A(X, x) ≤ ψ(x) ≤ D` for each `x ∈ X`,
2. for each real `s`, the set `{x ∈ X : ψ(x) ≥ s}` is a Gδ set in `X`.

Then there is a compact set `K ⊇ X` in `R^D` such that `K \ X` is countable and

    dim_A(K, x) = ψ(x)    for every x ∈ X.

**Theorem 4.2 (Lean, `exists_compact_assouadDimAt_eq_iff`).** For a flat compact `X` the two
conditions are also necessary. So they describe exactly the functions on `X` that are the
pointwise Assouad dimension of a compact set that contains `X`. (Necessity is the Gδ property
of Käenmäki and Rutar, checked in Lean as `isGδ_setOf_le_assouadDimAt`, and the fact that the
dimension does not decrease when the set grows.)

### 4.3 The construction

The extra coordinate gives room above `X`. Each **level** `m` has three numbers: a denominator
`n ≥ 1`, a numerator `k ≤ nD` and a distance index `j ≥ 1`. Each triple is a level. The level
has a scale `ρ_m`, a power of `1/2` that goes to `0` very fast.

- From condition 2 we get open sets `U(k, n)` such that a point with `ψ(x) ≥ k/n` is in
  `U(k, n)`, and a point with `ψ(x) < t` is outside `U(k, n)` for all large `n` and all
  `k/n ≥ t` (`exists_open_system_of_isGδ`).
- `V_m` is the set of the points of `X` at distance at least `1/j` from `X \ U(k, n)`.
- `Y_m` is a finite subset of `V_m` whose points have mutual distances at least `ρ_m` and that
  comes within `ρ_m` of each point of `V_m`.
- Above each `y ∈ Y_m`, at the height `ρ_m`, we put a **block**: a grid with the spacing
  `ρ_m / 2^n` and `2^⌈k/D⌉` points on each axis. It has about `2^k` points and side at most `ρ_m`.
  Between the scales `ρ_m / 2^n` and `ρ_m` it looks like a set of dimension `k/n`.
- `K` is `X` and all blocks.

**Lower bound** (`NetSystem.le_assouadDimAt_carrier`). Let `s < ψ(x)`. For each `n` take
`k = ⌊ψ(x) n⌋`. Then `x ∈ U(k, n)`, so `x ∈ V_m` for a level `m` with these `n`, `k` and a large
`j`. There is a block within `3ρ_m` of `x`. At the radius of its spacing it needs at least
`2^k / 3^D` balls, and the ratio of the two radii is `3 · 2^n`. Since `k ≥ ψ(x) n - 1` and
`s < ψ(x)`, no constant `C` gives `2^k/3^D ≤ C (3 · 2^n)^s` for all `n`.

**Upper bound** (`NetSystem.assouadDimAtLE_carrier`). Let `t > ψ(x)`, `τ = (ψ(x) + t)/2` and
`ε = t - τ`. For `0 < r ≤ R` small, the part of `K` in `B(x, R)` is in three parts.

1. `X` and the blocks of the levels with `ρ_m ≤ r/4`. Each point of these blocks is within `r/2`
   of `X`. A cover of `X ∩ B(x, 2R)` at the radius `r/2` covers them at the radius `r`. Its
   count is at most `C (R/r)^τ`, because `dim_A(X, x) ≤ ψ(x) < τ`.
2. The levels with `r/4 < ρ_m ≤ R` and value `k/n < τ`, or with `n` below a bound `n₀`. The
   base points of the blocks that meet `B(x, R)` are in `B(x, 3R)` and have mutual distances at
   least `ρ_m`, so there are at most `C (R/ρ_m)^τ` of them. Each block needs at most
   `C' max(1, (ρ_m/r)^τ)` balls. The product is at most `C'' (R/r)^t (ρ_m/R)^ε`. The scales
   `ρ_m` are different powers of `1/2`, so the sum over these levels is a geometric series.
3. The levels with `k/n ≥ τ` and `n ≥ n₀`. Here `x` is outside `U(k, n)` (this is the choice of
   `n₀`), so each base point of the level is at distance at least `1/j` from `x`. If a block of
   the level meets `B(x, R)` then `R ≥ 1/(3j)`. But `ρ_m` is smaller than `2^(-j)` times a very
   small factor that is fixed in the definition of the scales. This makes the count of the
   level at most `C (R/r)^t 2^(-m)`.

A level cannot be closer to `x` than its scale (the height of a block is its scale). This is
the reason for the extra coordinate: without it, points of coarse levels could lie very
near `x`.

### 4.4 Consequences

**Corollary 4.3 (Lean, `exists_compact_irrational_two`; the Baire remark is Hand).** There is a compact set `K` in the
plane that contains a segment, with `dim_A(K, x) = 2` at the points of the segment with an
irrational coordinate and `dim_A(K, x) = 1` at the points with a rational coordinate. The
restriction of `x ↦ dim_A(K, x)` to the segment is discontinuous at every point. A function of
Baire class 1 on a segment has points of continuity. So "Baire class 2" in the result of
Käenmäki and Rutar cannot be made better.

**Corollary 4.4 (Hand, from 4.1 and 4.2).** Let `X` be flat and compact with
`dim_A(X, x) ≤ s < D` for all `x`. A subset `A` of `X` is a level set
`{x ∈ X : dim_A(K, x) = s}` for some compact `K ⊇ X` if and only if `A` is an Fσδ set in `X`.

*Proof.* A level set is `{ψ ≥ s}` minus the union of the sets `{ψ ≥ s + 1/n}`: a Gδ set minus a
Gδσ set, which is an Fσδ set. Conversely, let `A` be Fσδ. Then `X \ A` is a union of Gδ sets
`G_1, G_2, …`. Let `ψ = s` on `A` and `ψ(x) = s + (D - s)/n(x)` on `X \ A`, where `n(x)` is the
least `n` with `x ∈ G_n`. Then `{ψ ≥ t}` is `X`, or a finite union `G_1 ∪ … ∪ G_n`, or empty. These
are Gδ sets. Theorem 4.1 gives `K`. ∎

So the level sets of the pointwise Assouad dimension can be as complicated as the Gδ property
allows, and not more.

Remark (Open). The theorem uses the extra coordinate. A version inside the same space `R^d`,
for values up to `d`, is not proved. A first idea (put the block next to its base point and
drop the points of the block that are very near `X`) does not work as it stands: a point of
`X` that is much nearer to a block than the side of the block sees a full grid of the
dimension of the space, so its dimension can become larger than `ψ(x)`. One needs blocks
whose own dimension is `k/n` at each of their points, or room at distance `ρ_m` from `X`.

### 4.5 The spectrum version

**Proposition 4.5 (Sketch).** For each set `K`, each `θ` and each `s`, the set
`{x : φ̄_x(θ) ≥ s}` is a Gδ set. (A point is in this set if and only if, for each `ε > 0` and
each `u₀`, there are `u ≥ u₀` and `θ'` in `(θ - ε, θ)` with exponent larger than `s - ε` at
`(θ', u)`. For fixed `ε` and `u₀` these points form an open set: a ball about a near point with
a slightly larger radius contains the first ball, and a slightly larger radius is a slightly
smaller parameter. For the other direction one compares the parameters `θ' < θ` at two cell
sizes: with `u' = θ'u/θ` the windows are the same, and a cover at the coarser cell size gives
`g_u(θ') ≤ (θ'/θ) g_{u'}(θ) + d (1 - θ'/θ) + d/u`. So exponents larger than `s - ε` at `(θ', u)`
with `θ' → θ` give `φ̄_x(θ) ≥ s`.)

**Question 4.6 (Open).** Let `X` be flat and compact, and let `(φ_x)` be a family of admissible
functions, one for each point of `X`, such that `φ_x` is at least the spectrum of `X` at `x`
and each set `{x : φ_x(θ) ≥ s}` is a Gδ set. Is there a compact `K ⊇ X` with `φ̄_x = φ_x` on
`X`? A block that serves the pair `(θ, s)` must be the least set with the value `s` at `θ` (the
lower envelope in `Shape.lean`), not a full grid: a full grid of dimension `s` gives the value
`s` at all larger parameters too. The order between pairs, "`(θ, s)` is below the least
function through `(θ', s')`", takes the place of the order of the numbers `k/n`.

---

## 5. Carpets

### 5.1 Setting

A Bedford–McMullen carpet `K` has `m` columns and `n` rows with `m < n`, and a set of `N` chosen
cells. `M` is the number of columns with a chosen cell, `C_i` is the number of chosen cells in
the column `i`, `c(i) = log_n C_i`, and `γ = log m / log n < 1`. A point `x` of `K` has digits
`(i_p, j_p)` (column, row). The piece of level `l` at `x` is fixed by the first `l` digits and
the column digits up to `L(l) = ⌈l/γ⌉`; its size is about `n^(-l)` in both directions.

### 5.2 Counts and the spectrum

**Lemma 5.1 (Hand, exact).** The number of pieces of level `l' > l` in the piece of level `l`
at `x` is

    ∏_{l < p ≤ L(l)} C_{i_p} · N^(l' - L(l)) · M^(L(l') - l')        if l' ≥ L(l),
    ∏_{l < p ≤ l'}  C_{i_p} · M^(L(l') - L(l))                       if l' < L(l).

(In the first case the places `l < p ≤ L(l)` have a fixed column and a free row, the places up
to `l'` are free, and the places up to `L(l')` have a free column. In the second case the
column digits between `l'` and `L(l)` are already fixed.)

We say that `x` has **no long runs** if for each `ε > 0` and all large `L` the column digits
`i_p`, `(1-ε)L ≤ p ≤ L`, are not all `0` and not all `m - 1`.

**Theorem 5.2 (Hand).** Let `x` have no long runs. For `0 < θ < 1` let
`Ā_θ(x) = limsup_k (mean of c(i_p) over k < p ≤ k/θ)`. Then

    φ̄_x(θ) = log_m M + Ā_θ(x)                                               for θ ≥ γ,
    φ̄_x(θ) = [θ(1/γ - 1) Ā_γ(x) + (1 - θ/γ) log_n N + (1/γ - 1) log_n M] / (1 - θ)   for θ ≤ γ.

The same holds for the lower spectrum with lower limits.

*Proof.* The ball `B(x, n^(-l))` contains the piece of level `l` at `x`, so the count of
Lemma 5.1 is a lower bound. The ball meets at most three column strips of level `L(l) - 1` and
at most three row strips of level `l`. So its count is at most a constant times the largest
count of Lemma 5.1 over the column strings that are equal or next to the string of `x`. A next
string differs from the string of `x` only in the last run of digits `0` or `m - 1` and one
more digit. With no long runs this is at most `εL` digits, which changes the exponent by at
most a constant times `ε`. Now put `l = θu`, `l' = u`, take logarithms to the base `n` and
divide by `u(1-θ)`. ∎

For `θ ≤ γ` the spectrum at `x` uses only one number of the point, `Ā_γ(x)`: the mean of `c`
over the windows `(k, k/γ]`. These are the windows between the two sides of a piece. With
`Ā_γ = log_n C_max` the formula is the Assouad spectrum of the carpet of Fraser and Yu.

**Corollary 5.3 (Hand).** Let `μ` be a Bernoulli measure on the digits with positive weights
and let `c̄ = Σ_i μ(column i) c(i)`. For `μ`-almost every `x`:

    φ̄_x(θ) = φ̲_x(θ) = log_m M + c̄                                          for θ ≥ γ,
    φ̄_x(θ) = [θ(1/γ - 1) c̄ + (1 - θ/γ) log_n N + (1/γ - 1) log_n M] / (1 - θ)   for θ ≤ γ,

and `dim_A(K, x) = log_m M + log_n C_max = dim_A K` (this last fact is known for the Hausdorff
measure: Käenmäki and Rutar, arXiv:2410.19404, Theorem 3.14).

So if the used columns do not all have the same number of cells, then at almost every point the
spectrum is constant on `[γ, 1)` with a value below the pointwise Assouad dimension:

    lim_{θ→1} φ̄_x(θ) = log_m M + c̄  <  dim_A(K, x).

*Proof.* The ergodic theorem gives that the means over the windows `(k, k/θ]` tend to `c̄`, and
almost every point has no long runs. For the last claim: almost every digit sequence has,
for each `w`, infinitely many places `l` such that the `w` column digits after `l` are a column
with `C_max` cells. With `R = n^(-l)` and `r = n^(-l-w)`, Lemma 5.1 (second case) gives the count
`C_max^w M^(L(l+w) - L(l)) ≈ (R/r)^(log_n C_max + log_m M)`, for all `w`. ∎

The pointwise Assouad dimension looks at windows of digits of any fixed length. The spectrum
looks at windows whose length is a fixed part of their position. A typical point has good
windows of the first kind and none of the second kind.

Simulation for Section 3 (`scripts/research/pointwise/window_measure.py`, placed here with the
other checks): a sequence of `6 · 10^7` digits from the measure `μ` of Theorem 3.1 with
`θ₀ = 1/2`. The largest window means are `1.6074, 1.6549, 1.7215, 1.7216, 1.7219` for
`θ = 0.3, 0.4, 0.5, 0.6, 0.8`; Proposition 3.2 predicts `1.6076, 1.6553, 1.7219, 1.7219, 1.7219`.
The least value of `-log2 μ(cylinder)/n` is `0.9402`; the prediction is `0.9406`.

### 5.3 Numeric check

`scripts/research/pointwise/carpet_counts.py` counts exactly, with integers and fractions, the
pieces of level `l'` that meet the ball of radius `n^(-l)`, for `l = 2…7` and `l' ≤ 16`, on two
carpets with 2 columns and 3 rows.

- At 10 random points the ratio (ball count) / (formula of Lemma 5.1) is between `1.2` and `11.8`
  for all 39 pairs of levels. It stays bounded, as Theorem 5.2 needs.
- At the point `(1/2, 0)` of the carpet with the cells `(0,0), (0,1), (1,0)`, seen from the left
  (column digits `0 1 1 1 …`), the neighbour strip has the column digits `1 0 0 0 …`. The ball
  count follows the formula of the neighbour: for `(l, l') = (6, 16)` the ball count is
  `16 810 857`, the formula for `x` gives `746 496`, the formula for the neighbour gives
  `11 943 936`. So the condition "no long runs" is needed.

### 5.4 The level sets

**Question 5.4 (Open).** Find `dim_H { x ∈ K : φ̄_x(θ) = s }`. By Theorem 5.2 this is the
dimension of a level set `{ x : Ā_η(x) = c }` of window means, with the window ratio `η = θ` for
`θ ≥ γ` and `η = γ` for `θ ≤ γ`. So only ratios `η ≥ γ` are needed.

In the symbolic space of Section 3 the answer is the straight line `θ F_1 + (1-θ) F_0`. On a
carpet the dimension of a measure already uses the windows `(l, l/γ]`: the mass of a piece is
`∏_{p ≤ l} P(i_p, j_p) · ∏_{l < p ≤ l/γ} Q(i_p)` with the column weights `Q`. Take a measure with
the law `P_2` inside the windows `(K_j, K_j/η]` and the law `P_1` outside (entropies `H_1`, `H_2`,
column entropies `h_1`, `h_2`, means `c_1`, `c_2` of `c`). Almost every point has
`Ā_η = max(c_1, c_2)`. The local dimension has four corners. In units of `log n` its values are

    H_1 + (1/γ - 1) h_1                                        at l = γ K_j,
    H_1 + (1/η - 1) h_2 + (1/γ - 1/η) h_1                      at l = K_j,
    H_1 + (η/γ - 1) h_1 + (1/γ)(1 - η) h_2                     at l = γ K_j/η,
    η H_1 + (1 - η) H_2 + (1/γ - 1) h_1                        at l = K_j/η.

The least of the four, made as large as possible over `P_1` and `P_2` with `c_2` equal to the
level and `c_1` at most the level, is a lower bound for the dimension of the level set
(Sketch). It is open whether it is the true value, or whether laws that change inside one
window do better.

---
## 6. What is known (literature check of 2026-12-09)

Only statements that were read in the source are given as known. "Not found" means: a search
found no such result; it is not a proof that none exists.

**Section 1 and 2 (learning, estimates).** No paper was found that uses the Assouad spectrum
or a two-scale dimension for learning rates. Known with one scale: the doubling dimension
(the Assouad dimension) in nearest-neighbour search and in regression (Kpotufe,
arXiv:1110.4300; Indyk and Xu, arXiv:2310.19126). The risk bound of Proposition 1.1 is the
standard two-point argument and is not new; its use with a two-scale count is.

**Section 3 (level sets for a measure).**
- Anttila and Suomala, arXiv:2401.03953, Theorems 1.2 and 3.1: for all pairs of scales,
  `dim_H {dim_A(μ, x) = α}` is the sub-level spectrum. This is the case `θ → 1` of Theorem 3.1.
- The top level is known. Zou (Czechoslovak Math. J. 61, 2011, Theorem 1.2) and Zheng
  (arXiv:1805.04744, Corollary 1.2): for the longest run `r_n` in the first `n` digits,
  `dim_H {limsup r_n/n = b} = 1 - b`. A run of length `bn` that ends at `n` is a window with
  `θ = 1 - b`. This agrees with the value `θ` of Theorem 3.1 at the top level.
- Other windows: Chen, arXiv:1804.06608 (the largest mean over blocks of length `φ(n)` with
  `φ(n)/n → 0`: the spectrum below the mean and `1` above it), and Chen, arXiv:1809.08000
  (blocks whose length does not depend on the position).
- Not found: windows of linear length with a general level. So Theorem 3.1 seems to be new
  between its two ends.

**Section 4 (prescribed dimension).**
- Käenmäki and Rutar, arXiv:2309.11971 version 2, Proposition 2.4 in the PDF (the HTML page
  numbers it 2.5): (i) the sets `{x : dim_A(K, x) ≥ s}` are Gδ; (ii) the dimension is a function
  of Baire class 2; (iii) level sets are Borel. In the introduction they ask: "What is the
  structure of the level set of pointwise Assouad dimension `{x ∈ K : dim_A(K, x) = α}` for
  some `α ≥ 0`?"
- Not found: a theorem that prescribes the pointwise Assouad dimension or that says which
  functions occur.
- Results of the same kind for other local quantities: Jaffard's theorem for the pointwise
  Hölder exponent (Theorem 2 in Seuret's survey, arXiv:2001.11834: the exponents are exactly
  the lower limits of continuous functions); the survey lists the same problem for local
  dimensions of measures as open. For the Assouad spectrum of a whole set: Rutar,
  arXiv:2206.06921.
- So Theorems 4.1 and 4.2 and Corollary 4.4 seem to be new. Corollary 4.4 answers the question
  of Käenmäki and Rutar on the side of Borel classes, for sets that contain a flat compact set.

**Section 5 (carpets).**
- The pointwise Assouad dimension of carpets is known: Käenmäki and Rutar, arXiv:2410.19404
  version 2. Theorem 3.12: a formula for `dim_A(K, x)` at regular points of a Gatzouras–Lalley
  carpet, and `dim_A(K, x) ≥ dim_B K` at all points. Theorem 3.14:
  `dim_H {x : dim_A(K, x) = α} = dim_H K` for `dim_B K ≤ α ≤ dim_A K`, and `dim_A(K, x) = dim_A K`
  at almost every point for the Hausdorff measure of dimension `dim_H K`. So the last line of
  Corollary 5.3 (`dim_A(K, x) = dim_A K` at typical points) is known in this form.
- The Assouad spectrum of the whole carpet is known (Fraser and Yu for Bedford–McMullen;
  Banaji, Fraser, Kolossváry and Rutar, arXiv:2401.07168, Theorem A, for Gatzouras–Lalley).
- The pointwise spectrum of a carpet: no theorem was found. Version 1 of arXiv:2309.11971,
  Section 1.3, has these sentences: "as θ→0 one would expect to only witness the box dimension
  at every point in K, and as θ→1 one would expect to witness the Hausdorff dimension of a
  maximal tangent", and for the values between "it is likely that the value would depend in an
  essential way on the local dimensions of Bernoulli measures projected onto the first
  coordinate axis". Theorem 5.2 agrees with the first and the third expectation (the value at
  `θ → 0` is the box dimension; the values between use the means of `log_n C_i` over windows of
  column digits). Corollary 5.3 shows that the second expectation fails at typical points: the
  limit for `θ → 1` is `log_m M + c̄`, less than the dimension of a largest tangent, when the
  columns have different numbers of cells. The reason is the one that separates the
  quasi-Assouad dimension from the Assouad dimension.

Sources: arXiv:2309.11971, arXiv:2410.19404, arXiv:2401.03953, arXiv:2401.07168,
arXiv:2206.06921, arXiv:1805.04744, arXiv:1804.06608, arXiv:1809.08000, arXiv:2001.11834,
arXiv:1110.4300, arXiv:2310.19126, https://www.dml.cz/handle/10338.dmlcz/141793 (Zou).

---

## 7. Files and how to run

Lean (all in `lean/Fractals/Pointwise/`, 2 393 new lines; `lake build` and `lake build Audit` pass
for all 52 modules, record `lake-build-3.log` in this folder; the new theorems rest on
`propext`, `Classical.choice`, `Quot.sound` only):

| File | Subject |
|---|---|
| `Learning.lean` | Theorem 1.2 and the statements of 1.4 (b), (c) |
| `LocalMean.lean` | the error of a local mean (upper bound in Proposition 1.1) |
| `Slopes.lean` | Propositions 2.1 and 2.2 |
| `PrescribedTools.lean`, `PrescribedSet.lean`, `Prescribed.lean` | Theorems 4.1, 4.2 and Corollary 4.3 |

Experiments (`scripts/research/pointwise/`):

| Script | Needs | Subject |
|---|---|---|
| `learning_rate.py` | NumPy | Section 1.5 |
| `three_slopes.py` | NumPy | Section 2.3 |
| `embedding_scales.py <file.safetensors> …` | PyTorch, safetensors, a local model file | Section 2.4 |
| `carpet_counts.py` | Python only | Section 5.3 |
| `window_measure.py` | NumPy | the measure of Section 3 |

## 8. Status of the main statements

| Statement | Status |
|---|---|
| 1.1 minimax risk at a point for an evenly spread design | Hand (upper bound of the mean: Lean) |
| 1.2 limits of the learning exponent = crossing with the two spectra | Lean |
| 1.3 the same for the minimax risk | Hand |
| 1.4 (b), (c) inverse map, rate curves that occur | Lean |
| 1.4 (d) change of the rate at `α = 1/p` | Hand, Numeric |
| 2.1, 2.2 the two rules as bounds for two slopes; window slope above any number for small `θ` | Lean |
| 2.3 the neighbour estimate is the window slope when the count is regular; not in general | Hand, Numeric |
| 3.1 level sets of the spectrum of a Bernoulli measure: `θ F_1 + (1-θ) F_0` | Hand |
| 3.2 all parameters at once, one family | Hand |
| 4.1, 4.2 prescribed pointwise Assouad dimension on a flat compact set | Lean |
| 4.3 dimension 2 at irrational points, 1 at rational points | Lean |
| 4.4 level sets are exactly the Fσδ sets | Hand |
| 4.5 Gδ property for the spectrum | Sketch |
| 5.2, 5.3 pointwise spectrum of a carpet at points with no long runs; typical points | Hand, Numeric |
| 3.3, 4.6, 5.4 | Open |
