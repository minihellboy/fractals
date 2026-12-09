# The open problems, stated exactly

Written on 3 December 2026. This list gives each open problem of the research part of the
book as a mathematical statement: the objects, the question, what is known with numbers, and
the first case that is open. Results marked *ours* are written proofs of this project. Nobody
outside the project has refereed them.

## Notation

- `N_r(E)` is the least number of closed balls of radius `r` that cover a bounded set `E`.
- The *upper box dimension* is `dim_B E = limsup_{r → 0} log N_r(E) / log(1/r)`.
- The *Assouad dimension* `dim_A E` is the infimum of the `s ≥ 0` for which there is `C` with
  `N_r(E ∩ B(x,R)) ≤ C (R/r)^s` for all `x ∈ E` and `0 < r ≤ R`.
- For `0 < θ < 1`, the *Assouad spectrum* `dim_A^θ E` is defined in the same way, but only the
  pairs with `r = R^{1/θ}` and `R ≤ 1` count. The *quasi-Assouad dimension* is the limit of
  `dim_A^θ E` as `θ → 1`.
- `dim_H` is the Hausdorff dimension. Always `dim_H E ≤ dim_B E ≤ dim_A E`.
- `π_θ` is the orthogonal projection of the plane to the line in the direction `θ`. The
  *profile* of a bounded set `F ⊂ ℝ²` is the function `φ_F(θ) = dim_A π_θ F`.

## Part A. Rough graphs

Setting. Let `b ≥ 2` be a whole number, `1/b < a < 1`, and `φ` a Lipschitz function of period
1. Put `f(x) = Σ_{j ≥ 0} a^j φ(b^j x)` and suppose that `f` is not Lipschitz. Put
`α = log(1/a)/log b` and `D = 2 − α`; `D` is the box dimension of the graph of `f`. Write
`A = dim_A graph(f)`. The *Takagi function* `T_a` has `b = 2` and `φ(x)` = distance from `x`
to the nearest whole number. The *Weierstrass function* has `φ(x) = cos(2πx)`.

A *column* of level `k` is an interval `[i b^{−k}, (i+1) b^{−k}]`. Let `S_n` be the largest
number of columns of level `m + n`, inside one column of level `m`, on which `f` takes one
common value; the maximum is over all `m`, all columns and all values.

> **Known (ours; Lean for the Takagi functions).** `S_{n+k} ≤ S_n S_k`, and
>
> `A = 1 + lim_{n → ∞} log S_n / (n log b)`.
>
> Always `S_n ≥ c b^{n(1−α)}`, which is the count for an average line, and `A = D` exactly
> when `S_n` grows no faster than `b^{n(1−α)}` up to factors below every power.

#### Problem A1. The value of the Assouad dimension

> Compute `A` for the Takagi functions `T_a`, `1/2 < a < 1`, and for the Weierstrass
> functions. This is Question 17.11.1 of Fraser's book for these graphs.

Known for `T_a`. (i) If `2a` is a root of a polynomial with `k` terms and coefficients `±1`,
then `A ≥ 1 + 1/k`; this is above `D` when `(2a)^k < 2` (Yu for `b > 2`; ours for `b = 2`).
The smallest case is `k = 7`, `a_0 ≈ 0.54314`, where `D ≈ 1.1194` and `A ≥ 8/7` (Lean).
(ii) At `a = 7/10`: `D ≈ 1.4854` and `A ≤ 1.573568424` (Lean, with one compiled check).
(iii) Floating-point bounds, not certified: `A ≤ 1.503` at `a = 0.7`, and `A − D < 0.005` for
`a` from 0.86 to 0.98.
(iv) Published and preprint bounds for all `a`: `A < 2` (Anttila, Bárány and Käenmäki for
`b = 2`; Chrontsios Garitsis, arXiv:2608.11145, for every whole `b` with `ab > 1`, with an
explicit number only when `ab ≥ 3`). `A ≥ 1 + sup_y dim_B L(y)`, where `L(y)` is the level set
at height `y` (Yu, Selmi, Liu and Liang, arXiv:2610.37477). Our formula with `S_n` implies this
lower bound, because `S_n` counts level sets inside one column. The explicit bound of
arXiv:2608.11145 needs `ab ≥ 3`, so it does not apply to `b = 2`.

Open, in order of size:

1. Is there one ratio `a` in `(1/2, 1)` for which `A(T_a)` is known exactly? We know none.
2. Is `A(T_a) > D` for some `a > 0.5432`? Is `A(T_a) = D` for every `a` from some value on?
3. For the Weierstrass function, is `A = D`?

#### Problem A2. The special ratio

> Let `a_0 ≈ 0.54314` be the ratio of Problem A1 (i) with `k = 7`. Find `A(T_{a_0})`.

Known: `8/7 ≤ A(T_{a_0})`. A floating-point grid of 25,600 by 51,200 cells gave the upper
bound 1.3402 (our run of 13 November 2026, not certified and not on a page). The exact line
counts to level 18 do not decide the rate, because they still grow like `n²`.

#### Problem A3. One bound for all densities

For a zoomed column `g` (the function on a column, with both axes scaled to size 1) and
`s > 0`, take the largest part of `[0,1]` on which `g` stays within `s` of one value. Let
`P(s)` be the supremum over all values and all zoomed columns.

> **Known (ours).** `S_n` equals `b^n P(a^n)` up to constant factors. So `P(s)` decays like
> `s^δ` with `0 ≤ δ ≤ 1`, and `A = 2 − αδ`.

> **Problem.** Prove, for one function `f` of the setting, that the distributions of the
> heights of all zoomed columns have densities with one common bound in `L^p` for some
> `p > 1`. This gives `A ≤ 2 − α(1 − 1/p)`. A common bound in `L^∞` gives `A = D`.

Known: for `b = 2` and `a = 2^{−1/m}`, `m ≥ 7`, the heights of `T_a` itself have a density in
`L²` (Imkeller, Menoukeu Pamen and Proske, arXiv:2107.07185, preprint). That is one column,
not all zoomed columns with one bound. For the Weierstrass function no density is proved.

#### Problem A4. Real bases

> Let `b > 1` be a real number with `ab > 1`. Extend the formula for `A` to such `b`.

Known: the lower bound on the oscillation, which Question 6.1 of arXiv:2610.37477 asks for,
holds for every real `b > 1` (ours, a Fourier argument, not formal). The columns of a real
base do not nest, so the count `S_n` has no direct meaning.

## Part B. Shadows

A function `φ` from the directions to `[0,1]` has upper level sets of type `G_δ` if every set
`{θ : φ(θ) ≥ s}` is a countable intersection of open sets.

> **Known.**
>
> 1. `φ` is the profile of some bounded planar set if and only if its upper level sets are of
>    type `G_δ`. The set can be compact and countable with `dim_A = 0` (ours; Lean).
> 2. If `dim_A F = a`, then `φ_F(θ) ≥ min{1, a}` outside a countable set of directions (Wu,
>    arXiv:2503.21923).
> 3. `φ_F(θ) + φ_F(ψ) ≥ dim_A F` for two different directions (known: it follows from the
>    inequality for products, see the survey of Falconer, arXiv:2602.22002; our Lean file
>    checks the covering step).
> 4. **New, 3 December 2026 (ours).** If `φ_F(θ_1) + φ_F(θ_2) = dim_A F` and
>    `0 < φ_F(θ_1) ≤ φ_F(θ_2) < 1`, then `φ_F(θ) > φ_F(θ_2)` for every third direction `θ`.
> 5. **New, 3 December 2026 (ours).** Let `0 < a < 2`. Let `φ` have the value 1 outside three
>    directions and the values `0 < b ≤ c ≤ d` in them. Then `φ` is the profile of a compact
>    set of dimension `a` if and only if `b + c ≥ a` and, in the case `b + c = a` and `c < 1`,
>    also `d > c`.
> 6. **New, 3 December 2026 (ours).** The *local profile* `ψ_F(θ)` is the least exponent `s`
>    such that, for all `x ∈ F` and `r < R`, the shadow of `F ∩ B(x, R)` in the direction `θ` is
>    covered by `C (R/r)^s` sets of diameter `r`. Then `ψ_F ≤ φ_F` and `ψ_F ≤ dim_A F`, and the
>    results 3 and 4 hold for `ψ_F` in place of `φ_F`. For the set of result 1, `ψ_F = 0`.
> 7. **New, 3 December 2026 (ours).** Take finitely many directions with rational slopes. An
>    inequality between the values of `ψ_F` in these directions holds for all bounded sets
>    if and only if the same inequality holds between the logarithms of the numbers of points
>    of the projections of every finite subset of `ℤ²` (Theorem 12 of the proof note).
> 8. **New, 3 December 2026 (ours).** Result 5 holds for every finite number of special
>    directions with arbitrary real cross-ratios (Theorem 17 of Part VI). For the
>    values `v_1 ≤ v_2 ≤ v_3 ≤ …` the conditions are `v_1 + v_2 ≥ a` and, in the case
>    `v_1 + v_2 = a` and `v_2 < 1`, also `v_3 > v_2`.

So the results 1, 2 and 3 together are not sufficient: three directions of value `1/2` and the value 1
elsewhere satisfy them for `a = 1`, and no set of dimension 1 has this profile.

#### Problem B1. Two small shadows and the usual value below one

> Let `0 < a < 1` and `0 < b ≤ c < a` with `b + c ≥ a`. Is there a compact `E ⊂ ℝ²` with
> `dim_A E = a`, `dim_A π_0 E ≤ b`, `dim_A π_{π/2} E ≤ c`, and `dim_A π_θ E = a` for every
> other direction `θ`?

If yes, every function with upper level sets of type `G_δ`, the values `b`, `c` in two
directions and values at least `a` elsewhere is a profile at dimension `a`. First case: `a = 1/2`, `b = c = 1/4`.
**Proved obstruction.** Proposition 26 of Part VII rules out every product of two non-singleton self-similar line sets. For commensurable homogeneous ratios a sparse series produces uncountably many slopes where the projected cylinders violate weak separation, giving global dimension one. For multiplicatively independent ratios use Anttila and Fraser, Theorem 2.1. Corollary 26a also excludes any compact set having a weak tangent that contains such a product or a noncollinear planar self-similar set. The planar self-similar obstruction itself follows from Fraser–Orponen, Theorem 2.4. The question for general compact sets remains open.

#### Problem B2. Four directions

Three directions can be moved, by a linear map, to the shadows `x`, `y`, `x + y`. A fourth
direction then is `x + ty`, and the number `t` cannot be changed.

> For which real `t ∉ {0, 1}` and which `0 < b < 1` is the following true: for every `ε > 0`
> there is a compact `E ⊂ ℝ²` with `dim_A E = 2b` whose shadows `x`, `y`, `x + y`, `x + ty`
> all have Assouad dimension at most `b + ε`?

**Answered by Theorem 17 (Part VI).** Every real `t ∉ {0,1}` and every `0 < b < 1` work.
Use many independently rescaled copies of the same finite digit set. Its initial minimum gap
is a fixed factor in the final separation bound. This removes the uniform-exponent hypothesis
of Proposition 15 and extends the construction to every finite family of slopes. Theorem 9
excludes equality at `b` in all four directions.

#### Problem B3. All profiles at a given dimension

> Fix `0 < a ≤ 2`. Describe the profiles of the bounded planar sets of Assouad dimension `a`.

It is enough to describe the smallest ones: `φ` is such a profile if and only if its upper
level sets are of type `G_δ` and it lies above the profile of some set of dimension `a`. Settled: profiles
with a zero, with one direction below `min{1, a}`, and with the value 1 outside finitely many
directions (result 8). Result 4 is the first known condition on
more than two directions. All known lower bounds for `φ_F` are bounds for the local profile
`ψ_F`. Is that always so: is `φ` a profile at dimension `a` exactly when its upper level sets
are of type `G_δ` and `φ ≥ φ_E` for some set `E` of dimension `a` with `φ_E = ψ_E`?

Part VI also gives an obstruction for B3. A countable profile with distinct special values strictly decreasing to `a/2` and value 1 elsewhere passes every finite realization test at dimension `a`, although Theorem 18 excludes it.

Theorem 23 in Part VII proves the core assertion at `a≥1` for every finite family of exceptional directions that a single linear change makes algebraic. This includes all profiles with at most three exceptions in that dimension range. The general core assertion remains open.

#### Problem B4. Higher dimensions

> (Fraser, Question 17.8.1, for lines.) Let `F ⊂ ℝ^d`, `d ≥ 3`. Is the set of directions in
> which the shadow of `F` on a line has Assouad dimension below `min{1, dim_A F}` of
> Hausdorff dimension at most `d − 2`?

> (Planes.) For shadows on `k`-planes, `k ≥ 2`, find the sharp bound for the dimension of the
> set of exceptional planes. A square shows that it is at least `k(d − k) − 1` (Selmi,
> arXiv:2610.23295).

**Status from the December project review.** For lines the sharp bound is `d−2`. Project
first onto a typical two-plane and apply the planar theorem there. A set of exceptional
directions of dimension greater than `d−2` would have positive-dimensional sections on
a positive-measure family of projective lines, by slicing in projective charts. A line
segment attains the bound. The sharp upper bound for projections onto higher-dimensional
planes remains open here.

#### Problem B5. The Assouad spectrum of shadows

> (Falconer, Fraser and Käenmäki, arXiv:2606.28830, Question 2.12.) Let `F ⊂ ℝ²` be bounded
> and `0 < θ < 1`. Does `dim_A^θ π_e F` take one value for almost every direction `e`?

The words of the paper are: "Is there a Marstrand projection theorem for the Assouad spectrum
of bounded planar sets?" The statement above is our exact form of it.

Known: for unbounded sets the answer is no. The countable set of result 1 has box
dimension 0, so its shadows have spectrum 0; it gives no example.

#### Problem B6. The inequalities of the local profile

In this problem `x`, `y`, `x + y`, `x − y` stand for the four linear forms on the plane.

> Find the least `λ` such that `ψ_F(x − y) ≤ λ max{ψ_F(x), ψ_F(y), ψ_F(x + y)}` for every
> bounded `F ⊂ ℝ²`.

The December review gives `1.77898884 < λ ≤ 1.8263483657187` from the external lower and upper certificates. The classical bounds are `1.77898 < λ ≤ 11/6`. By result 7 this is the problem of sums and differences of Katz
and Tao for three slopes, a known open problem: the upper bound is Theorem 1.1 of Katz and
Tao (arXiv:math/9906097), the lower bound is from Lemm (arXiv:1404.3745). A preprint of
November 2026 (Farnamfar, arXiv:2611.19594) gives the upper endpoint `209357544569848128/114631769327023765 ≈ 1.8263483657186` for integer sets. The December project review replayed the supplied certificates. Independent review of the preprint is outstanding. No inequality of this
kind holds for the profile `φ_F`, by result 1. The arithmetic Kakeya conjecture is, by result
7, the statement: for every `ε > 0` there are finitely many rational slopes `r_i ≠ −1` with
`ψ_F(x − y) ≤ (1 + ε) max_i ψ_F(x + r_i y)` for every bounded `F ⊂ ℝ²`.

**Fixed dimension (Theorem 22).** The sharp constant at ambient dimension `a` is
`min{λ,2/a}` for all `0<a≤2`. In particular `λ(1)=λ`. Proposition 25 shows that every finite
cardinality or entropy witness has ratio strictly below `λ`. Corollary 25a gives a 15-point law improving the published 13-point ratio by between `4·10^(−35)` and `5·10^(−35)`. Corollary 22a shows that testing the arithmetic Kakeya conjecture at any one fixed dimension below two is equivalent to testing it without a dimension restriction. The numerical value of `λ` remains open.

#### Problem B7. Infinitely many small shadows

> Let `0 < a < 2`. Is there a compact `E ⊂ ℝ²` with `dim_A E = a` and infinitely many
> directions `θ_1, θ_2, …` with `φ_E(θ_n) → a/2`?

**Answered by Theorem 18 (Part VI).** For every fixed set of dimension `a ∈ (0,2)` there is
`ε_E > 0` such that at most two directions have dimension at most `a/2+ε_E`. The proof uses
one fixed shadow of dimension below one to control occupied rows even when the three tested
directions approach each other. Corollary 18a gives the same gap for the local profile. Theorem 17 allows any finite number of prescribed shadows
within a given tolerance by choosing a new set.

## Part C. Carpets

A *Gatzouras–Lalley carpet* with `N` maps has an Assouad spectrum `θ ↦ dim_A^θ` that is
piecewise analytic. Let `f(N)` be the largest number of points at which it is not analytic,
over all such carpets with `N` maps. Question 2.5 of Banaji, Fraser, Kolossváry and Rutar
(arXiv:2401.07168) asks whether `f(N)` is finite for all `N`, and for its value or an estimate.

> **Known (ours).** `f(3) = f(4) = 2`, `f(5) = 6`, `f(6) = 10`, and
> `f(N) ≥ 3N − 8` for even `N ≥ 6`, `f(N) ≥ 3N − 9` for odd `N ≥ 7`, and `f(N) ≤ N² − 5N + 6`
> for `N ≥ 4` (Corollary 24a gives a little more; the earlier bound was `N² − 5N + 8`). Two columns with two maps each have pressures
> that are equal at most twice on `t > 0` (Lean). The six-map example with exactly ten points
> is checked by Lean.

#### Problem C1. Six maps

> Is `f(6) = 10`?

**Answered by Theorem 24.** Every nonidentical binary–ternary pressure pair meets at most
four times. An exact polynomial certificate covers all positive energy parameters and a
perturbation argument handles repeated energies and tangencies. The project already had a
six-map example attaining ten transitions. The upper-bound verifier runs in ordinary Python
and has a second integer-polynomial backend. Corollary 24a gives `f(8)≤26` and `f(9)≤38`.
The exact maximum for seven maps remains open.

#### Problem C2. The growth of `f(N)`

> Is `f(N) = O(N)`?

Known since 3 December 2026 (ours): the model behind the bound `3N − 9` (one column with
three maps and `k` columns with two maps, near one configuration where the pressures touch
to order four) gives at most `3N − 8` points. A better lower bound needs columns of another
kind. First case: is `f(7) ≥ 14`, or `f(8) ≥ 18`?

#### Problem C3. Two columns

> Let two columns have `n_1` and `n_2` maps and different, non-homogeneous pressures. Are the
> pressures equal at most `n_1 + n_2 − 1` times on `t > 0`?

The sharp bounds are two for `n_1 = n_2 = 2` and four for `(2, 3)` by Theorem 24. The count of free
parameters suggests `n_1 + n_2 − 1`.

## Part D. Overlaps

#### Problem D1. Exact overlaps in space

> Let `{f_i(x) = r_i U_i x + t_i}` be a finite system of contracting similarities of `ℝ^d`,
> `d ≥ 3`, with attractor `K` and with `Σ r_i^s = 1`. Suppose that no two different finite
> compositions are equal, and that the rotations `U_i` do not generate a virtually solvable
> group. Under which further condition is `dim_H K = min{d, s}`?

In `ℝ^d` the statement needs a condition that excludes systems on products and on
invariant subspaces; we do not fix its form here. On the line the conjecture is proved in a
preprint of Kittle and Kogler (arXiv:2610.10511, with a Lean proof) and, independently, in
manuscript 148 of `openai/math`. Kittle and Kogler state that their method extends to every
dimension when the rotations generate a virtually solvable group, which includes every system
in the plane, and that they have not made significant progress on the general case. Their key
step uses that addition is commutative. This book marks the line case as a preprint until it
is refereed. Related: Troscheit (arXiv:2612.09661) shows that for self-conformal sets on the
line that are not analytic, the absence of exact overlaps does not prevent any dimension drop,
so the conjecture needs another notion of overlap there.

#### Problem D2. Markov measures

> Prove the dimension formula of the line case for measures in which the choice of a map
> depends on the map before it (Käenmäki, Prokaj, Simon and Troscheit, 2026).

Source: arXiv:2611.09066, §1. The authors note that such a version would extend Kittle and
Kogler as Jordan and Rapaport extended Hochman's theorem to ergodic measures, and that it would
remove the projective exponential separation condition from their Theorem A. A natural first
step: the entropy inequality of Kittle and Kogler for sums whose summands form a Markov chain
rather than independent variables.

#### Problem D3. The quasi-Assouad dimension

> (Fraser, Question 17.5.3.) Is `dim_qA K = dim_B K` for every self-similar set `K ⊂ ℝ`?

Known: with overlaps `dim_A K` can be 1 while `dim_B K < 1`. Equality is known for maps with
algebraic parameters and no exact overlaps.

#### Problem D4. Bernoulli convolutions

> Is there a `λ` in `(1/2, 1)` such that the Bernoulli convolution `ν_λ` has dimension below 1
> and `1/λ` is not a Pisot number?

**Answered in a preprint for degree 4.** Cheng, Fang, Ma and Zhang (arXiv:2610.12072, October
2026) prove that `dim_H ν_{1/β} < 1` for every Salem number `β` of degree 4. The proof turns
large Fourier coefficients into a deficit of entropy and does not use a computer. Separate exact
computations give `dim_H ν_{1/β_1} < 1 − 1.4 · 10^{−23}` and `dim_H ν_{1/β_2} < 1 − 7.8 · 10^{−22}`
for the two such numbers in `(1, 2)`. A companion preprint (arXiv:2610.09902) proves that the
correlation dimension is below 1. Dimension below 1 implies singularity, so this also gives a
proof by people of the claim of manuscript 153 of `openai/math` for degree 4.

Still open: Salem numbers of degree 6 and more, and algebraic `λ` for which `1/λ` is neither
Pisot nor Salem. Known: such a `λ` is algebraic. The entropy rate is at least
`0.44 · min{1, log_2 M_λ}`, with `M_λ` the Mahler measure (Breuillard and Varjú).

#### Problem D5. Self-affine sets

> Does every self-affine set have a box dimension, that is, are its upper and lower box
> dimensions equal?

**Answered no in a preprint.** Banaji (arXiv:2612.11237, 7 December 2026) gives finitely many
affine maps of `ℝ^3` with one common invertible diagonal linear part whose attractor has
different lower and upper box dimensions. Known in the other direction: the box dimension
exists when the upper box dimension is at most 1, under strong irreducibility and strong
pinching (Bárány, Käenmäki and Kolossváry, arXiv:2607.14740, Corollary 1.6). Still open: does
every self-affine set in the plane have a box dimension?

## Part E. Other problems that the book states

| Problem | Exact question | Known |
|---|---|---|
| Favard length | Let `K_n` be step `n` of the four-corner Cantor set. Find the rate at which the mean length of its shadows tends to 0. | The gap between the lower bound `c log n / n` and the upper bounds is open (Nazarov, Peres and Volberg). Best upper bound: `n^{−1/5+ε}` (Marshall, arXiv:2509.02882, preprint). |
| Mandelbrot set | Is the Mandelbrot set locally connected? | Open; known in important cases of renormalization. |
| Self-avoiding walk | Does the planar walk have a scaling limit, and is it `SLE_{8/3}`? | Neither existence nor conformal invariance is proved. |
| Percolation | Do all planar lattices have the limit and the exponents of site percolation on the triangular lattice? | No refereed proof gives the limit or an exponent for another lattice. |
| Diffusion-limited aggregation | Does a mass–radius exponent exist, and is it near 1.71? | Kesten: the radius of `n` particles is at most `C n^{2/3}`. |
| Liouville quantum gravity | Find the dimension `d_γ` of the metric for each `γ`. | Known only at `γ = √(8/3)`, where it is 4. |

## Part F. Claimed in 2026 and not yet refereed

The book treats these as claims. Each needs an independent check, by a specialist or by a
rebuild of the formal proof.

| Statement | Claim |
|---|---|
| Exact overlaps on the line: `dim_H K = min{1, s}` without exact overlaps | Two preprints (a machine-written manuscript; Kittle and Kogler, with Lean). Extended to diagonal self-affine sets by Rapaport (arXiv:2612.02048) |
| Kakeya sets in `ℝ^n` have Hausdorff dimension `n` | Machine-written manuscript with a Lean proof that we did not rebuild |
| Falconer's distance conjecture: `dim_H F > d/2` gives a distance set of positive length | Machine-written manuscript; two proofs by people that follow its plan (arXiv:2611.13789, arXiv:2611.14867); all preprints |
| Some doubling subset of Hilbert space has no bi-Lipschitz embedding into any `ℝ^N` (a negative answer to Lang and Plaut) | Machine-written manuscript; not rebuilt here |
| `ν_λ` is singular for the inverse of every Salem number of degree 4 in `(1, 2)` | Machine-written manuscript of 3 October 2026; a stronger statement (dimension below 1) in a preprint by people, arXiv:2610.12072 (Problem D4) |

## Part G. Formal proofs that are missing

1. The Assouad dimension is not in Mathlib. Our definitions (`lean/Fractals/Assouad.lean`) are
   a possible start. The box dimension is in an open pull request (#42041). The library
   PaperLib of `google-deepmind/formal-papers` (created 4 December 2026; its README says the
   content is written by AI and may contain axioms) has a file `AssouadDimension.lean` and files
   on the Assouad and lower spectra. Compare the definitions before offering ours anywhere.
2. The formula `A = 1 + lim log S_n / (n log b)` is formal only for `T_a`. Missing: other
   whole `b`, the cosine wave.
3. The spectrum formula of Gatzouras–Lalley carpets and Corollary D of arXiv:2401.07168, on
   which every count of Part C rests.
4. Results 4 and 5 of Part B, and Theorems 6 to 8 of our note. Result 4 needs the
   inverse theorem of Hochman, which is not formal anywhere that we know.

## Part H. The spectrum at one point

Added on 9 December 2026. For a point `x` of a set `K ⊂ ℝ^d` and `0 < θ < 1`, the *pointwise
Assouad spectrum* is `φ_x(θ) = limsup_{r → 0} log N_r(K ∩ B(x, r^θ)) / ((1 − θ) log(1/r))`.
The lower limit gives the *pointwise lower spectrum*. The *pointwise Assouad dimension*
`dim_A(K, x)` is the infimum of the `s ≥ 0` for which there are `C` and `ρ > 0` with
`N_r(K ∩ B(x,R)) ≤ C (R/r)^s` for all `0 < r ≤ R < ρ`. *Rule 1*: `(1 − θ) φ(θ)` does not
increase. *Rule 2*: `(d − (1 − θ) φ(θ)) / θ` does not increase. For a measure `ν`, the
*pointwise Assouad spectrum* `dim_A^θ(ν, x)` is the least `s` for which there is `C` with
`ν(B(x, R)) / ν(B(x, R^{1/θ})) ≤ C (R / R^{1/θ})^s` for all small `R`.

> **Known (ours, Lean).** A function `φ` on `(0,1)` with values in `[0,d]` is `φ_x` for a point
> `x` of a set in `ℝ^d` if and only if it obeys rule 1 and rule 2. Let `X ⊂ ℝ^D` be compact
> with first coordinate `0` at each of its points, and let `ψ` be a function on `X`. A compact
> `K ⊇ X` in `ℝ^D` with `dim_A(K, x) = ψ(x)` for all `x ∈ X` exists if and only if
> `dim_A(X, x) ≤ ψ(x) ≤ D` on `X` and each set `{x ∈ X : ψ(x) ≥ s}` is a `G_δ` set in `X`.
> If `N_r(K) ≤ C r^{−s_0}` for all `r ≤ 1`, then `dim_H {x ∈ K : φ_x(θ) ≥ g} ≤ (s_0 − (1 − θ) g) / θ`.
>
> **Known (ours, by hand).** Let `ν` be a Bernoulli measure on sequences of `m` digits. Let
> `F_0(α)` be the Hausdorff dimension of the set of points where `ν` has the local dimension `α`
> (the classical spectrum), and let `F_1(α) = max_{β ≤ α} F_0(β)`. Then
> `dim_H {x : dim_A^θ(ν, x) = α} = θ F_1(α) + (1 − θ) F_0(α)`. For a Bedford–McMullen carpet
> with `m` columns and `n` rows let `γ = log m / log n`, let `M` be the number of columns with
> a chosen cell and `C_i` the number of chosen cells in the column `i`. At a point `x` whose
> column digits have no long runs, `φ_x(θ) = log_m M + A_θ(x)` for `θ ≥ γ`. Here `A_θ(x)` is the
> upper limit of the mean of `log_n C_i` over the column digits of `x` at the places
> `k + 1, …, k/θ`.

#### Problem H1. The spectrum at a point of a set with a given spectrum

> Let `Φ` be the Assouad spectrum of a set in `ℝ^d`. Which functions are `φ_x` for a point `x`
> of a set with the Assouad spectrum `Φ`?

Necessary (ours, Lean): rule 1, rule 2, `φ_x ≤ Φ`, and
`(1 − η) φ_x(η) ≤ (θ − η) φ_x(η/θ) + (1 − θ) Φ(θ)` for `η < θ`. It is open whether these
conditions are enough. A first case: `Φ` constant.

#### Problem H2. Level sets for a measure, all parameters at once

> Let `ν` be a Bernoulli measure with unequal weights. Which functions `ψ` on `(0,1)` are
> `θ ↦ dim_A^θ(ν, x)` for a point `x`? For such `ψ`, is
> `dim_H {x : dim_A^θ(ν, x) = ψ(θ) for all θ} = inf_θ [θ F_1(ψ(θ)) + (1 − θ) F_0(ψ(θ))]`?

Known (ours, by hand): the upper bound `≤`, and equality for one family of functions (digits
of a second law in windows of one ratio). Also open: the same question for self-similar
measures whose pieces have two different sizes.

#### Problem H3. A chosen dimension without the extra coordinate

> Let `X ⊂ ℝ^d` be compact and let `ψ : X → [0, d]` satisfy `dim_A(X, x) ≤ ψ(x)` and the `G_δ`
> condition. Is there a compact `K` with `X ⊆ K ⊂ ℝ^d` and `dim_A(K, x) = ψ(x)` for all `x ∈ X`?

The theorem above gives `K` in `ℝ^{d+1}`. A first case: `X` the middle-third Cantor set in
the line and `ψ` with values in `[log 2 / log 3, 1]`.

#### Problem H4. A chosen spectrum at every point

> Let `X` be as in the theorem. For each `x ∈ X` let `φ_x` be a function that obeys rule 1 and
> rule 2 and is at least the pointwise Assouad spectrum of `X` at `x`. Suppose that each set
> `{x ∈ X : φ_x(θ) ≥ s}` is a `G_δ` set. Is there a compact `K ⊇ X` whose pointwise Assouad
> spectrum at each `x ∈ X` is `φ_x`?

Known (ours, sketch): the `G_δ` condition is necessary. A first case: conditions at two values
of `θ` only.

#### Problem H5. Level sets on a carpet

> For a Bedford–McMullen carpet `K` and `0 < θ < 1`, find `dim_H {x ∈ K : φ_x(θ) = s}`.

Known (ours, by hand): the value of `φ_x(θ)` at points with no long runs, and at almost every
point for each Bernoulli measure. A first case: 2 columns, 3 rows, column counts 2 and 1,
`θ = log 2 / log 3`.

#### Problem H6. The bound for crowded points

> For which `θ`, `g` and `s_0` is there a set with `N_r(K) ≤ C r^{−s_0}` and
> `dim_H {x ∈ K : φ_x(θ) ≥ g} = (s_0 − (1 − θ) g) / θ`?

Known: the segments at the heights `1/n` with `s_0 = 3/2`, for each `θ < 1/2` at one value of
`g` (ours, Lean). Each Bedford–McMullen carpet, for each `θ ≤ log m / log n` at one value of
`g` (ours, by hand).

## Part I. Questions from the literature of 2026

Added on 9 December 2026 after a survey of the literature (record:
`research/2026-12-09-frontier/frontier.md`). Each question is stated in the source named. The
remarks marked *ours* are ideas, not proofs.

#### Problem I1. Spectra of shadows

> (Käenmäki, blog post of 30 June 2026.) Which functions of the direction `e` are
> `e ↦ dim_A^θ π_e F` for a compact `F ⊂ ℝ²` and a fixed `θ`? Which families of such functions,
> one for each `θ`, occur together? Is the spectrum dimension profile `θ ↦ dim_A^{θ,1} F`
> continuous, and does it have a limit as `θ → 1`?

Known: for the Assouad dimension the answer is our classification (Part B): a profile exists if
and only if each set where it is at least `s` is a `G_δ` set. For unbounded sets the spectrum
of the shadows can be prescribed on open sets of directions (arXiv:2606.28830).
*Ours, sketch.* The proof that level sets are `G_δ` uses only strict inequalities between
counts at two scales, and for the spectrum the two scales are tied by `r = R^{1/θ}`. So the
same proof should show that `{e : dim_A^θ π_e F ≥ s}` is a `G_δ` set for each `θ`. Our
construction does not carry over: its set has box dimension 0, so every spectrum of every
shadow is 0. A first case: `θ = 1/2` and a function with two values.

#### Problem I2. Crowded points of a carpet

> (Käenmäki, blog post of 24 August 2026.) For a self-affine measure on a Gatzouras–Lalley
> carpet, is the pointwise Assouad dimension of the measure equal to the Assouad dimension of
> the measure at almost every point? Does the abundance of maximal tangents (Käenmäki and
> Rutar, arXiv:2410.19404) hold for every dominated self-affine set?

This is next to Part H: our formula for `φ_x(θ)` on Bedford–McMullen carpets uses the column
digits of `x`, and the conjectured formula uses the column coding too.

#### Problem I3. Distance sets and the Assouad dimension

> (Fraser, Questions 17.9.1, 17.9.3 and 17.9.4.) If `F ⊂ ℝ^d` with `d ≥ 3`, is
> `dim_A D(F) ≥ min{(2/d) dim_A F, 1}`? If `F ⊂ ℝ²` and `dim_A F > 1`, is there `x ∈ F` with
> `dim_A D_x(F) = 1`? For each dimension `dim`, what is `inf{dim D(F) : dim F = s}`?

Known: `dim_A F ≥ d/2` gives `dim_A D(F) = 1` (Shmerkin and Wang). The new proofs of
Falconer's conjecture (Part F) concern the Hausdorff dimension and need `dim_H F > d/2`.
*Ours, remark.* Weak tangents turn the Assouad dimension of `F` into the Hausdorff dimension
of a tangent set, but in the pinned question the pin `x` must stay fixed while the scale
changes, and a tangent at a sequence of points does not give that.

#### Problem I4. Lower dimension

> (Fraser, Question 17.2.1.) Is there a compact `F ⊂ ℝ^d` with `dim_L μ < dim_L F` for every
> doubling measure `μ` with support `F`? (Bonus question 2.) If `d ≥ 2` and `F` is the attractor
> of finitely many `C^{1+α}` bi-Lipschitz contractions and not a point, is `dim_L F > 0`?

On the line the answer to the second question is yes (Ruan, Sun and Yin, as Fraser records).

#### Problem I5. Which orders of dimensions occur for self-affine sets

> (Fraser, Question 17.5.2.) Which orders of the lower, Hausdorff, box and Assouad dimension
> occur for self-affine sets? Fraser's book marks the open cases in its Table 1.

Known: Bárány, Käenmäki and Yu give a planar self-affine set with
`dim_L F < dim_H F = dim_B F < dim_A F`. For carpets the four dimensions have explicit formulas, so a
computer search over carpets can test the other orders.

