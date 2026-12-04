# Deeper results, 15 November 2026: complete written proofs

Status of everything in this file: written proofs of our own, not refereed. Where a Lean file
or an exact certificate covers a step, the step says so.

Contents

- Part I. Which functions are projection profiles: a complete classification.
- Part II. Carpets: ten transitions with six maps, sixteen with eight, and `f(N) ≥ 3N − 9`.
- Part III. What is still open.
- Part IV. Review and extensions: prescribing the dimension of the original set. With
  Theorems 9 and 10 of 3 December 2026: a condition on three directions.
- Part V. Local profiles and arithmetic projections (3 December 2026): the local profile, a
  dictionary to the projections of finite sets, any finite number of special directions.

---

## Part I. Projection profiles

### I.1 Statement

Directions. `T = ℝ/πℤ` is the circle of unoriented directions, with the distance
`d(θ, θ') = min_k |θ − θ' + kπ| ∈ [0, π/2]`. For a real `θ` put `e_θ = (cos θ, sin θ)` and
`π_θ(x) = ⟨x, e_θ⟩`. Since `π_{θ+π} = −π_θ`, the set `π_θ F` is defined up to a reflection for
`θ ∈ T`, and its Assouad dimension is well defined.

Covering numbers. For a bounded set `E` of a metric space, `N_r(E)` is the least number of
closed balls of radius `r` (centres anywhere) that cover `E`. The Assouad dimension `dim_A E` is
the infimum of the `s ≥ 0` for which there is `C` with `N_r(E ∩ B(x, R)) ≤ C (R/r)^s` for all
`x ∈ E` and `0 < r ≤ R`.

A function `φ : T → [0, 1]` is called a *profile* if there is a non-empty bounded set `F ⊂ ℝ²`
with `dim_A π_θ F = φ(θ)` for every `θ`.

> **Theorem 1 (classification).** For `φ : T → [0, 1]` the following are equivalent.
>
> 1. `φ` is a profile.
> 2. `φ` is the profile of a compact countable set `F ⊂ ℝ²` with `dim_A F = 0`.
> 3. For every `s ∈ (0, 1]` the set `{θ : φ(θ) ≥ s}` is a `G_δ` set (a countable intersection
>    of open sets).
> 4. `φ` is the pointwise limit of a decreasing sequence of lower semicontinuous functions
>    `T → [0, 1]`.

This answers Bonus question 1 in Fraser's list of updates to Chapter 17 of *Assouad dimension
and fractal geometry* ("Which functions can be realised as `π ↦ dim_A πF` for a fixed compact
set `F ⊆ ℝ²`? For example, is it true that if `φ` is Baire 2, then …?"). The class in 3–4
contains every upper semicontinuous function (the theorem of Fraser and Käenmäki,
arXiv:1811.00951), every lower semicontinuous function and every function of Baire class 1. It
does not contain every function of Baire class 2: the indicator of a countable dense set is
Baire 2 and fails 3.

What was known, and what is new.

- 2 ⇒ 1 is trivial.
- 1 ⇒ 3 is the earlier necessary condition (Lean: `isGδ_setOf_shadow_assouadDim_ge` in
  `lean/Fractals/Shadows.lean`; the mechanism is in Fraser–Miao–Troscheit, §6.4). The Lean
  statement is for real angles `θ`; a `G_δ` set of the line that has the period `π` is a `G_δ`
  set of `T`.
- 3 ⇔ 4 is classical descriptive set theory; a short proof is in I.2.
- 3 ⇒ 2 is new here, and it is checked by Lean: `exists_compact_countable_profile` in
  `lean/Fractals/Profile/Main.lean` (five files, 2,124 lines, standard axioms only). The formal
  proof follows the written proof below; its small technical differences are listed at the top
  of that file. The theorem `isProfile_iff_isGδ` in `lean/Fractals/Profile/Classification.lean`
  states 1 ⇔ 3 as one equivalence, for real angles and a function with the period `π`. The earlier structural note proved 3 ⇒ 2 for functions with values in
  `{0, 1}` and `{α, 1}`. Two ideas remove that restriction: a system of open sets that is
  monotone in the level and in the value at once (I.3), and blocks whose heights shrink so fast
  that their shadow has the right covering bound in *every* direction (Lemma B (i)).

### I.2 Proof of 3 ⇔ 4

4 ⇒ 3. Let `φ = inf_n l_n` with `l_n` lower semicontinuous. Then
`{φ < s} = ⋃_n {l_n < s} = ⋃_n ⋃_k {l_n ≤ s − 1/k}`, a countable union of closed sets. Its
complement `{φ ≥ s}` is `G_δ`.

3 ⇒ 4. For rational `s ∈ (0, 1]` write `{φ ≥ s} = ⋂_n W_{s,n}` with `W_{s,n}` open and decreasing
in `n`. Put `h_{s,n} = s + (1 − s)·1_{W_{s,n}}`. The indicator of an open set is lower
semicontinuous, so `h_{s,n}` is. We have `h_{s,n} ≥ φ`: on `W_{s,n}` the value is 1, and off
`W_{s,n}` we are outside `{φ ≥ s}`, so `φ < s = h_{s,n}`. And `inf_{s,n} h_{s,n} = φ`: if
`φ(θ) < s` then `θ ∉ W_{s,n}` for some `n`, so `h_{s,n}(θ) = s`; take `s ↓ φ(θ)`. Enumerate the
pairs `(s, n)`; the minimum of the first `m` functions `h` is lower semicontinuous and decreases
to `φ`. ∎

### I.3 Proof of 3 ⇒ 2

Throughout, `φ : T → [0, 1]` satisfies 3.

#### Gauges

Say that a subset `E` of a metric space has gauge `(σ, K)`, where `0 ≤ σ ≤ 1` and `K ≥ 1`, if

`N_r(E ∩ B(x, R)) ≤ K (R/r)^σ (1 + log(R/r))` for every point `x` of the space and `0 < r ≤ R`.

Five facts.

- (G1) A subset of a set with gauge `(σ, K)` has gauge `(σ, K)`. (Centres of covering balls are
  arbitrary, so `N_r` is monotone.)
- (G2) If `E₁` has gauge `(σ, K₁)` and `E₂` has gauge `(σ, K₂)`, then `E₁ ∪ E₂` has gauge
  `(σ, K₁ + K₂)`. A gauge `(σ, K)` is also a gauge `(σ', K)` for `σ' ≥ σ`.
- (G3) Let `h : E → E'` be onto with `(κ/L)|u − v| ≤ |h(u) − h(v)| ≤ κL|u − v|` for some `κ > 0`,
  `L ≥ 1`. If `E` has gauge `(σ, K)`, then `E'` has gauge `(σ, c_L K)` with
  `c_L = 4L²(1 + log 4L²)`.
  *Proof.* If `E' ∩ B(x', R)` is empty there is nothing to do. Otherwise fix `u₀ ∈ E` with
  `h(u₀) ∈ B(x', R)`. If `h(u) ∈ B(x', R)` then `|u − u₀| ≤ 2RL/κ`. Cover
  `E ∩ B(u₀, 2RL/κ)` by balls of radius `r/(2κL)`. The part of `E` in one such ball has diameter
  at most `r/(κL)`, so its image has diameter at most `r` and lies in one ball of radius `r`.
  (This radius is at most `2RL/κ` because `r ≤ R`.) The number of balls is at most
  `K (4L²R/r)^σ (1 + log(4L²R/r))`. Now `(4L²)^σ ≤ 4L²` because `σ ≤ 1`, and
  `1 + log(ab) ≤ (1 + log a)(1 + log b)` for `a, b ≥ 1`. ∎
- (G4) A set with at most `M` points has gauge `(0, M)`.
- (G5) If `N_r(E ∩ B(x, R)) ≤ K (R/r)^σ (1 + log(R/r))^2` for all `x ∈ E`, `0 < r ≤ R`, then
  `dim_A E ≤ σ`, because `(1 + log u)^2 ≤ C_ε u^ε` for `u ≥ 1`.

#### Lemma L (lacunary sets)

Let `Z ⊂ (0, ∞)` be such that `z' ≤ z/2` whenever `z' < z` are in `Z`. Then `Z` and `−Z` have
gauge `(0, 5)`.

*Proof.* Fix `x` and `0 < r ≤ R`. One ball covers `Z ∩ (0, r]`. At most one point of
`Z ∩ B(x, R)` is larger than `4R`: two such points `z' < z` have `z − z' ≥ z/2 > 2R`. The points
of `Z` in `(r, 4R]` number at most `1 + log₂(4R/r)`. In total at most
`5 + log₂(R/r) ≤ 5(1 + log(R/r))` balls. ∎

#### Lemma C (finite Cantor sets)

Let `s ∈ (0, 1]`, `λ = 2^{−1/s} ∈ (0, 1/2]`, `n ≥ 1`, and

`Y = Y_{s,n} = { (1 − λ) Σ_{l=1}^n a_l λ^{l−1} : a_l ∈ {0, 1} } ⊂ [0, 1)`.

Then `Y` has `2^n` points, two different points of `Y` are at least `λ^n` apart, and `Y` has
gauge `(s, 16)`.

*Proof.* For a word `w ∈ {0,1}^l`, `0 ≤ l ≤ n`, let `Y_w` be the points whose digits start with
`w`, and `y_w = (1 − λ) Σ_{i ≤ l} w_i λ^{i−1}`. Then `Y_w ⊂ [y_w, y_w + λ^l)`, and it has
`2^{n−l}` points. If `w ≠ w'` have length `l` and first differ at the digit `j`, then
`|y_w − y_{w'}| ≥ (1 − λ)λ^{j−1} − (λ^j − λ^l) = λ^{j−1}(1 − 2λ) + λ^l ≥ λ^l`. With `l = n` this
gives the separation. It also shows that an interval of length `2R` meets at most
`2R/λ^l + 2` of the sets `Y_w` with `|w| = l`.

Fix `x` and `0 < r ≤ R`, and put `R' = min(R, 1)`. Let `l` be the largest index in `{0, …, n}`
with `λ^l ≥ R'`. At most 4 sets `Y_w`, `|w| = l`, meet `B(x, R)` (if `R > 1` then `l = 0` and
there is one). Let `m` be the least index in `{l, …, n}` with `λ^m ≤ r`, or `m = n` if there is
none. Each `Y_w` is the union of `2^{m−l}` sets `Y_{w'}`, `|w'| = m`, and each of these lies in
one ball of radius `r` (its diameter is below `λ^m ≤ r`, or it is one point). Now
`2^{m−l} = (λ^l/λ^m)^s`. If `l < n` then `λ^{l+1} < R'`, so `λ^l < R/λ`; if `l = n` then `m = n`
and the count is 1. If `m > l` then `λ^{m−1} > r` or (`m = n` and `λ^n > r`), so `λ^m > λr`; if
`m = l` the count is 1. Hence `2^{m−l} ≤ (R/(λ²r))^s = 4 (R/r)^s`, and
`N_r(Y ∩ B(x, R)) ≤ 16 (R/r)^s`. ∎

#### Lemma B (blocks)

Let `s, λ, n, Y` be as in Lemma C, `M = 2^n`, and `y_0, …, y_{M−1}` an enumeration of `Y`. Put
`ρ = λ^n / 1000` and `z_j = ρ^{j+1}` for `0 ≤ j < M`. For real `a ≥ 0` and `b` let

`Q(a, b) = { a y_j + b z_j : 0 ≤ j < M } ⊂ ℝ`.

There are absolute constants `K₀, K₁` (they do not depend on `s, n, a, b`) such that:

- (i) **every direction:** `Q(a, b)` has gauge `(s, K₀)`;
- (ii) **aligned:** if `|b| z_0 ≤ a λ^n / 10` and `a > 0`, then the `M` points of `Q(a, b)` are
  at least `0.9 a λ^n` apart and lie within `1.2 a` of each other. So for `x ∈ Q(a, b)`,
  `R = 2a`, `r = aλ^n/4`: `N_r(Q(a,b) ∩ B(x, R)) = 2^n = (R/(8r))^s ≥ (1/8)(R/r)^s`, with
  `R/r = 8λ^{−n} ≥ 2^{n+3}`;
- (iii) **far from aligned:** if `a ≤ |b| z_{M−1} / 10`, then `Q(a, b)` has gauge `(0, K₁)`;
- (iv) **in the plane:** if `e, f` are orthonormal and `0 ≤ a ≤ z_{M−1}/10`, then
  `{ a y_j e + z_j f : 0 ≤ j < M }` has gauge `(0, K₁)`.

*Proof.* Write `q_j = a y_j + b z_j`. Note `z_{j+1} = ρ z_j` with `ρ ≤ 1/2000`.

(iii) For `j < k`: `a |y_j − y_k| ≤ a ≤ |b| z_{M−1}/10 ≤ |b| z_k / 10`, and
`|b|(z_j − z_k) ≥ |b| z_j (1 − ρ) ≥ 1999 |b| z_k`. So `|q_j − q_k|` is between `0.99` and `1.01`
times `|b| |z_j − z_k|`. Thus `Q(a, b)` is the image of the lacunary set `bZ`, `Z = {z_j}`, under
a map as in (G3) with `κ = 1`, `L = 1/0.99`. Lemma L and (G3) give the gauge. (If `b = 0` then
`a = 0` and `Q` is one point.)

(iv) The same computation: the distance between the points `j < k` is between `z_j − z_k` and
`(z_j − z_k) + a ≤ 1.01 (z_j − z_k)`.

(ii) For `j ≠ k`: `|b| |z_j − z_k| ≤ |b| z_0 ≤ aλ^n/10 ≤ a|y_j − y_k|/10`. So
`|q_j − q_k| ≥ 0.9 a |y_j − y_k| ≥ 0.9 a λ^n` and `|q_j − q_k| ≤ 1.1 a < 1.2a`. A ball of radius
`r = aλ^n/4` has diameter `aλ^n/2 < 0.9aλ^n`, so it holds one point of `Q`; all `M` points lie
in `B(x, 2a)`. And `2^n = λ^{−ns}`.

(i) If `a = 0` this is Lemma L (or one point). Let `a > 0`. Split the indices:

`J₁ = { j : |b| z_j ≤ aλ^n/10 }`, `J₃ = { j : |b| z_j > 10a }`, `J₂` = the rest.

`J₂` has at most one element: its `z_j` lie in an interval `(u, 100u/λ^n]`, and two consecutive
`z`'s differ by the factor `1000/λ^n`. For `j ≠ k` in `J₁`, as in (ii),
`|q_j − q_k|` is between `0.9` and `1.1` times `a|y_j − y_k|`; so `{q_j : j ∈ J₁}` is the image of
a subset of `Y` under a map as in (G3) with `κ = a`, `L = 10/9`, and it has gauge `(s, 16 c_L)`
by Lemma C, (G1), (G3). For `j < k` in `J₃`: `a|y_j − y_k| ≤ a < |b| z_j/10` and
`|b|(z_j − z_k) ≥ 0.999 |b| z_j`, so `|q_j − q_k|` is between `0.89` and `1.11` times
`|b||z_j − z_k|`, and `{q_j : j ∈ J₃}` has gauge `(0, 5c_{L'})`, `L' = 1/0.89`, by Lemma L, (G1),
(G3). Add the three parts with (G2) and (G4). ∎

The point of (i): the bound holds for all `a, b`, with one constant. This is what allows values
of the profile below 1. It works because the heights `z_j` shrink by the factor `ρ`, which is
smaller than the ratio of the smallest gap of `Y` to its diameter: at any tilt, at most one
point of the block is at the scale where the two coordinates compete.

<!-- figure:block -->

#### Lemma G (gluing)

Let `0 < ρ < 1`, `0 < c ≤ C`, and let `ζ_m` (`m ≥ 1`) be points of a Euclidean space with
`|ζ_m| ≤ Cρ^m` and `|ζ_m − ζ_k| ≥ cρ^m` for `k > m`. Let `E_m ⊂ B(ζ_m, cρ^m/10)` have gauge
`(σ, K)`, the same for all `m`. Then `E = {0} ∪ ⋃_m E_m` satisfies

`N_r(E ∩ B(x, R)) ≤ K' (R/r)^σ (1 + log(R/r))^2` for all `x` and `0 < r ≤ R`,

with `K'` depending on `ρ, c, C, K` only. The same holds for the union of `E` with finitely many
more sets of gauge `(σ, K)`, with a constant that also depends on their number.

*Proof.* Let `𝓜` be the set of `m` with `E_m ∩ B(x, R) ≠ ∅`. If `𝓜` is empty one ball is
enough. Otherwise let `m₀ = min 𝓜`, put `C' = C + c/10`, and let `L ≥ m₀` be the least integer
with `C'ρ^L ≤ r`. The point 0 and all `E_m` with `m ≥ L` lie in the ball `B(0, r)`. If `L = m₀`
we are done. Each `E_m` with `m₀ ≤ m < L` costs at most `K (R/r)^σ (1 + log(R/r))` balls. It
remains to count these `m` when there are at least two in `𝓜`, say `m₀ < m₁ < L`. Points `p ∈ E_{m₀}` and `p' ∈ E_{m₁}` in
`B(x, R)` satisfy `2R ≥ |p − p'| ≥ cρ^{m₀} − cρ^{m₀}/10 − cρ^{m₁}/10 ≥ (4c/5)ρ^{m₀}`. By the
choice of `L`, `C'ρ^{L−1} > r`. Hence `ρ^{L−1−m₀} > r/(C'ρ^{m₀}) ≥ 2cr/(5C'R)`, that is
`L − m₀ < 1 + log(5C'R/(2cr))/log(1/ρ)`. So there are at most `c₁(1 + log(R/r))` such `m`, and
the bound follows. The last sentence is (G2). ∎

#### The open sets

Enumerate the rational numbers of `(0, 1]` as `s_1, s_2, …`. For each `j` write

`D_j := {θ : φ(θ) ≥ s_j} = ⋂_n W_{j,n}`, with `W_{j,n} ⊂ T` open and decreasing in `n`.

For `1 ≤ i ≤ n` put

`U_{i,n} = ⋂ { W_{j,n} : j ≤ n, s_j ≤ s_i }`.

This is a finite intersection (it contains `W_{i,n}` itself), so `U_{i,n}` is open. Three
properties:

- (U1) `D_i ⊂ U_{i,n}` for all `n ≥ i`. Indeed if `s_j ≤ s_i` then `D_i ⊂ D_j ⊂ W_{j,n}`.
- (U2) `U_{i,n} ⊂ W_{j,n}` whenever `j ≤ n` and `s_j ≤ s_i`.
- (U3) If `φ(θ) < s_j`, there is `N ≥ j` such that `θ ∉ U_{i,n}` for all `n ≥ N` and all
  `i ≤ n` with `s_i ≥ s_j`. Indeed `θ ∉ D_j`, so `θ ∉ W_{j,N₀}` for some `N₀`, hence
  `θ ∉ W_{j,n}` for `n ≥ N₀`; take `N = max(N₀, j)` and use (U2).

(U3) is the point where the earlier argument needed the value 1. For a general profile, a
direction `θ` must be protected from *all* blocks of value above `φ(θ) + ε` except boundedly
small ones. With the sets `W_{i,n}` alone the bound would depend on `i`. With `U_{i,n}` one
index `j` protects against all larger values at once.

#### The blocks

Fix `1 ≤ i ≤ n` and `c ∈ U_{i,n}`. Let `s = s_i`, and let `λ, Y, M, ρ, z_j` be as in Lemma B for
`(s, n)`. Put

`η = min{1, d(c, T ∖ U_{i,n})}` (`η = 1` if `U_{i,n} = T`), `ε = η z_{M−1}/100`,
`ω = ε λ^n / 100`,

`P_{i,n,c} = { ε y_j e_c + z_j e_{c+π/2} : 0 ≤ j < M }`, `V_{i,n,c} = {θ : d(θ, c) < ω} ⊂ U_{i,n}`.

`V_{i,n,c}` is an open ball; it lies in `U_{i,n}` because `ω < η`.

The block lies in `B(0, 2)`. For a direction `θ`, choose the representative with
`δ := θ − c ∈ (−π/2, π/2]`. Then `π_θ P_{i,n,c} = Q(a, b)` with `a = ε cos δ ≥ 0`, `b = sin δ`.

- (P1) In the plane, `P_{i,n,c}` has gauge `(0, K₁)`: Lemma B (iv), since `ε ≤ z_{M−1}/10`.
- (P2) For every `θ`, `π_θ P_{i,n,c}` has gauge `(s_i, K₀)`: Lemma B (i).
- (P3) If `θ ∈ V_{i,n,c}`, then `|δ| < ω ≤ 1/100`, so `a ≥ 0.99ε` and
  `|b| z_0 ≤ ω = ελ^n/100 ≤ aλ^n/10`. By Lemma B (ii) the shadow contains `2^n` points in a ball
  of radius `R` about one of them, any `r`-ball holds at most one of them,
  `2^n ≥ (1/8)(R/r)^{s_i}`, `R/r ≥ 2^{n+3}`.
- (P4) If `θ ∉ U_{i,n}`, then `|δ| ≥ η`, so `|b| ≥ 2|δ|/π ≥ 2η/π`, and
  `a ≤ ε = η z_{M−1}/100 ≤ |b| z_{M−1}/10`. By Lemma B (iii) the shadow has gauge `(0, K₁)`.

(P1)–(P4) are unchanged when the block is moved and scaled.

#### The set

For each pair `i ≤ n` the balls `V_{i,n,c}`, `c ∈ U_{i,n}`, cover `U_{i,n}`. The circle has a
countable base, so countably many of them cover. Enumerate the chosen triples `(i, n, c)` over
all pairs as `m = 1, 2, …` (a finite or empty enumeration is allowed), write `P_m` for the block
and put

`t_m = (2^{−m}, 4^{−m})`, `v_m = 2^{−m² − 10}`, `F = {0} ∪ ⋃_m (t_m + v_m P_m)`.

`F` is countable. It is compact: every block is finite, the `m`-th block lies within `2v_m` of
`t_m`, and `t_m → 0`.

**The set has dimension 0.** `|t_m| ≤ 2·2^{−m}`, `|t_m − t_k| ≥ 2^{−m−1}` for `k > m`, and
`2v_m ≤ 2^{−m−1}/10`. By (P1) and Lemma G with `σ = 0`, and (G5), `dim_A F = 0`.

**Upper bound.** Fix `θ` and let `β = φ(θ)`. If `β = 1` there is nothing to prove, because
`π_θ F ⊂ ℝ`. Let `β < 1` and take a rational `s_j ∈ (β, 1]`. Let `N` be as in (U3). Consider a
block with triple `(i, n, c)`:

- if `s_i < s_j`, its shadow has gauge `(s_j, K₀)` by (P2) and (G2);
- if `s_i ≥ s_j` and `n ≥ N`, then `θ ∉ U_{i,n}` and its shadow has gauge `(0, K₁)` by (P4);
- if `s_i ≥ s_j` and `n < N`, it has at most `2^N` points, gauge `(0, 2^N)` by (G4).

So all shadows of blocks have the gauge `(s_j, K_θ)`, `K_θ = max(K₀, K₁, 2^N)`. The shadows of
the centres are `ζ_m = 2^{−m} cos θ + 4^{−m} sin θ`. If `cos θ ≠ 0`, then for all large `m`:
`|ζ_m| ≤ 2·2^{−m}`, `|ζ_m − ζ_k| ≥ |cos θ| 2^{−m}/2 − 4^{−m} ≥ |cos θ| 2^{−m}/4` for `k > m`, and
`2v_m ≤ |cos θ| 2^{−m}/40`. If `cos θ = 0`, then `ζ_m = ±4^{−m}` and the same holds with `ρ = 1/4`.
Lemma G for the tail (renumbered) plus the finitely many first blocks gives
`N_r(π_θF ∩ B(x, R)) ≤ K' (R/r)^{s_j}(1 + log(R/r))^2`, so `dim_A π_θF ≤ s_j` by (G5). Let
`s_j ↓ β`.

**Lower bound.** Let `β = φ(θ) > 0` and take a rational `s_i ≤ β`. Then `θ ∈ D_i ⊂ U_{i,n}` for
every `n ≥ i` (U1), so for every `n ≥ i` one of the chosen balls `V_{i,n,c}` contains `θ`. By
(P3) the shadow of `F` has, for every `n ≥ i`, a point `x ∈ π_θF` and scales with
`N_r(π_θF ∩ B(x, R)) ≥ (1/8)(R/r)^{s_i}` and `R/r ≥ 2^{n+3}`. For `t < s_i` and any `C`,
`(1/8)u^{s_i} > C u^t` when `u` is large. So `dim_A π_θF ≥ s_i`. Let `s_i ↑ β`. ∎

### I.4 Remarks

- The construction follows Fraser and Käenmäki in its outline: finite Cantor sets, a second
  coordinate that hides them, a sequence of small copies. Their proof needs upper
  semicontinuity for the upper bound. Here the upper bound comes from three things: the open
  sets `U_{i,n}`; the number of points of a block is tied to the level `n` and not to the place
  of the block in the enumeration; and the bound (i) of Lemma B.
- The class of profiles is closed under maxima of finitely many functions and under limits of
  decreasing sequences. It is not closed under limits of increasing sequences.
- Examples that are profiles by Theorem 1 and were not covered before: `1 −` Thomae's function;
  the indicator of the irrational directions (already in the structural note); every function
  of Baire class 1, for example every derivative with values in `[0, 1]`.
- The literature check of 15 November 2026 (arXiv, the citing papers we could reach, Fraser's
  list dated 8 January 2025) found the question still listed as open and no paper with this
  classification. This does not establish priority.

### I.5 The dimension of the set itself

Theorem 1 gives a set of Assouad dimension 0. Which other dimensions `a = dim_A F` can a set
with a given profile have? Part IV collects the proofs and extends this question to several
exact cases, so that the dimension arguments have one home in this note.

The two-projection bound is `a ≤ φ(θ) + φ(ψ)` for any two different directions. In the other
direction, adjoining a Cantor set on a line gives a realization at any `a ≥ 0` such that
`a ≤ φ(θ)` outside at most one direction. Thus every
`0 ≤ a ≤ sup_{θ_0} inf_{θ ≠ θ_0} φ(θ)` is realizable, and every realizable `a` is at most
`inf_{θ ≠ ψ} (φ(θ) + φ(ψ))`. The supremum endpoint is included: there cannot be two values
below it, since then every infimum in its definition would be bounded by their maximum.
Wu's theorem
(arXiv:2503.21923, Theorem 1.15) adds that `φ ≥ min(1, a)` outside a countable set.

Proposition 5 in Part IV gives the obstruction and its coordinate Lean formalization;
Theorems 6–8 give the exact cases. These include the exact ambient-dimension interval
when one profile value is zero.

---

## Part II. Carpets

Notation as in the earlier notes. A column `j` has `n_j` maps, width `e^{−A_j}` and heights
`e^{−B_{ji}}`, `B_{ji} > A_j > 0`. `S_j(t) = Σ_i e^{−B_{ji}t}` and `ψ_j(t) = −log S_j(t)/A_j`. By
Corollary D of Banaji–Fraser–Kolossváry–Rutar, if the spectrum partition of `[t_min, t_max]` has
`m` parts, all from non-homogeneous columns, and no change of column is tangential, then the
spectrum is non-analytic at exactly `2m` points. `f(N)` is the supremum, over all
Gatzouras–Lalley carpets with `N` maps, of the number of points where the spectrum is not
analytic (Question 2.5 in the version of the paper that we have; the number differs between
versions).

### II.1 Descartes' rule for exponential sums

> **Lemma D.** Let `E(t) = Σ_{i=1}^n c_i e^{−r_i t}` with `r_1 < … < r_n` and all `c_i ≠ 0`. Let `V`
> be the number of `i` with `c_i c_{i+1} < 0`. Then `E` has at most `V` real zeros, counted with
> multiplicity.

*Proof (Laguerre).* Induction on `V`. If `V = 0` all terms have one sign. Otherwise choose `k`
with `c_k c_{k+1} < 0` and `r_k < ρ < r_{k+1}`. The function `G(t) = e^{ρt}E(t)` has the same
zeros with the same multiplicities. `G'(t) = Σ c_i (ρ − r_i) e^{(ρ−r_i)t}` has the coefficients
`c_i(ρ − r_i)`: the sign of `c_i` is kept for `i ≤ k` and reversed for `i > k`, so `G'` has
`V − 1` changes of sign. By induction `G'` has at most `V − 1` zeros, and by Rolle's theorem `G`
has at most `V`. ∎

For two columns, `(ψ_1 − ψ_2)' = E/(A_1A_2S_1S_2)` with
`E(t) = Σ_{i,l} (A_2B_{1i} − A_1B_{2l}) e^{−(B_{1i}+B_{2l})t}`. So `ψ_1 − ψ_2` has at most `V + 1`
zeros on the line, with multiplicity, where `V` is read off from the parameters.

### II.2 A two-map column and a three-map column can change four times

> **Theorem 2.** The carpet with the columns
>
> | column | `A` | `B` |
> |---|---|---|
> | 0 | 1/100 | 10⁶ |
> | 1 | 9/10 | 1, 1001 |
> | 2 | 36/25 | 2, 902, 1402 |
>
> (all multiplied by the common factor 10 to get widths and heights) has six maps, and its
> Assouad spectrum is non-analytic at exactly ten points. Hence `10 ≤ f(6) ≤ 14`.

*Proof.* `A_2/A_1 = 8/5`, so the sign of `ψ_1 − ψ_2` is the sign of `S_2^5 − S_1^8`. With
`x = e^{−t}` this is the sign of `(x² + x^{902} + x^{1402})^5 − (x + x^{1001})^8`.

*Signs.* At `x = 9999/10000, 799/800, 9977/10000, 9967/10000, 1991/2000` the signs are
`−, +, −, +, −`, and at the last point `S_1 = x + x^{1001} > 1`, so `ψ_1 < 0` there. This is exact rational arithmetic. Lean: `exists_four_changes` in
`lean/Fractals/TenTransitions.lean`. The script `certify_ten.py` checks the same pattern at
`t = 1/10000, 1/800, 23/10000, 33/10000, 45/10000` with interval bounds for the exponential.

*No more than four.* The coefficients of `(50/9)E`, in the order of the rates
`3, 903, 1003, 1403, 1903, 2403`, are `−2, −4502, 7998, −7002, 3498, 998`. They change sign three
times. By Lemma D and Rolle, `ψ_1 − ψ_2` has at most four zeros with multiplicity. So there are
exactly four, all simple: at each change of column the two derivatives differ.

*The carpet.* `Σ_j e^{−2A_j} > 1`, so the exponent `d` of the projection (before the common
factor) is above 2. At `τ = 1/10000`: `Σ_j e^{−A_jd}S_j(τ) ≤ e^{−100} + 2e^{−9/5} + 3e^{−72/25} < 1`,
so `t_min < τ`. At `t = 45/10000`, `S_1 > 1`, so `t_max` is later. Column 0 has `ψ_0 > 0` for
`t > 0` and is never the lowest. All `B` exceed their `A`, and after the common factor 10 the
widths sum to less than 1 and the heights in each column sum to less than 1. So this is a
Gatzouras–Lalley carpet with strict gaps, the spectrum partition has exactly five parts
(columns 1, 2, 1, 2, 1), all non-homogeneous, with no tangential change. Corollary D gives
exactly ten points. The upper bound 14 is the earlier theorem. ∎

The project's own solver (`gl.py`, 60 digits) finds the same partition and ten points.

*Where the example comes from.* Normalise the two columns to `S_1 = 1 + e^{−t}` and
`S_2 = e^{−dt}(1 + e^{−pt} + e^{−qt})`, and put `α = A_2/A_1`. Then `ψ_1 − ψ_2` has the sign of

`F(t) = −dt + log(1 + e^{−pt} + e^{−qt}) − α log(1 + e^{−t})`.

The derivatives of `F` at `t = 0` are cumulants: `F(0) = log 3 − α log 2`,
`F'(0) = −d − (p+q)/3 + α/2`, `F''(0) = κ_2 − α/4`, `F'''(0) = −κ_3`,
`F''''(0) = κ_4 + α/8`, where `κ_k` are the cumulants of the uniform distribution on `{0, p, q}`.
The four parameters can make the first four vanish: `α = log 3/log 2`, `q = 2p`,
`p² = 3α/8`, `d = α/2 − p`. Then `F''''(0) = α(4 − 3α)/32 ≠ 0`. So the two pressures touch to
order four at `t = 0`, and a small change of the four parameters gives four simple zeros at
small positive `t`. The map from the parameters to the first four Taylor coefficients has an
invertible derivative there (`α` moves `F(0)`, `d` moves `F'(0)`, and `(p, q) ↦ (κ_2, κ_3)` is a
local diffeomorphism at `q = 2p`). The parameters of Theorem 2 are a rational point of this
family (`p = 0.9`, `q = 1.4`, `α = 1.6`, `d = 0.0004`), far enough from the touching point for
round numbers.

For two two-map columns the same computation gives `α = 1` and equal spreads: the columns are
then identical. This matches the bound of two crossings for such a pair.

<!-- figure:cross -->

### II.3 Several two-map columns around one three-map column: `f(N) ≥ 3N − 9`

> **Theorem 3 (certified carpets).** `f(7) ≥ 12`, `f(8) ≥ 16` and `f(9) ≥ 18`.

> **Theorem 4 (every number of maps).** For every `k ≥ 1`, `f(2k + 4) ≥ 6k + 4` and
> `f(2k + 5) ≥ 6k + 6`. That is: `f(N) ≥ 3N − 8` for even `N ≥ 6`, and `f(N) ≥ 3N − 9` for odd
> `N ≥ 7`.

The bound of the structural note was `2N − 4` for odd `N` and `2N − 6` for even `N`.

#### Proof of Theorem 3

*Seven maps.* Add a fourth map with `B = 10⁵` to column 2 of Theorem 2, and take `B_0 = 10⁸`.
For `t ≥ 10^{−4}` the new term `e^{−10⁵t}` is at most `e^{−10}`, too small to change the
pattern. At `t = 10^{−6}` it is close to 1: there `S_2 ≈ 4`, and `4^5 > 2^8`, so column 2 is the
lower one. This is the idea; the proof is the exact check (`certify_ten.py`): signs `+, −, +, −, +, −` at
`t = 10^{−6}, 10^{−4}, 1/800, 23/10000, 33/10000, 45/10000`; the coefficients of `E` change sign
four times, so there are exactly five simple crossings; `t_min < 10^{−6}`. Six parts, twelve
points.

*Eight maps.* Take two columns with two maps each (columns 1 and 2) and one column `c` with
three maps; the parameters are in `sixteen-transition-certificate.json`. The script
`certify_sixteen.py` checks with exact rational arithmetic (interval bounds for the exponential
and the logarithm):

- at `t = 0.1, 0.6, 1.5, 2.06, 2.15, 2.4, 2.68, 3.2` the strictly lowest column is
  `1, 2, c, 2, c, 1, c, 1`. So the partition has at least eight parts.
- Every change of column is simple. For the pairs `(1, c)` and `(2, c)`, Lemma D and Rolle allow
  at most four zeros of the difference with multiplicity, and the samples show four changes of
  sign. For the pair `(1, 2)`, two different two-map pressures are equal at no more than two
  points `t > 0` (Lean: `twoMap_crossings_le_two`), and the samples show two changes of sign. So the difference `F` has exactly two zeros. If one of
  them had multiplicity 2 or more, it would be a zero of `(F/t)'`, and Rolle's theorem gives one
  more zero of `(F/t)'` between the two zeros of `F/t`. But `(F/t)'` has at most one zero on
  `t > 0`: this is the strict monotonicity of the entropy ratio (`ent_ratio_lt` in the Lean
  file). The Lean theorem itself says "at most two points"; this last step is on paper. So all
  crossings of all pairs are simple.
- `t_min < 0.1`, the lowest pressure is negative at `t = 3.2`, heights are below widths, and the
  common factor `10⁷` gives strict gaps.

Corollary D gives at least sixteen points. The solver `gl.py` (90 digits) finds exactly eight
parts and sixteen points.

*Nine maps.* Add a fourth map with `B = 300` to column `c` and take `B_0 = 100`. The same script
finds the lowest columns `c, 1, 2, c, 2, c, 1, c, 1` (the first sample is `t = 1/2000`), with
simple changes. Eighteen points. ∎

#### Lemma M (from a model to carpets)

> Let `k ≥ 1`, and let `M_1, …, M_k` be polynomials `M_i(s) = −s⁴ + a s³ + u_i s² + v_i s + w_i`
> with the same `a`. Let `0 < s_0 < s_1`. Suppose that on `[s_0, s_1]` the lower envelope of the
> functions `0, M_1, …, M_k` has `m` parts, that at every point of `[s_0, s_1]` where more than
> one of the functions has the lowest value, exactly two have it and their derivatives differ
> there, and that the lowest function is unique at `s_0` and at `s_1`. Then there is a Gatzouras–Lalley carpet with `2k + 4` maps whose
> spectrum is non-analytic at `2m` points or more.

*Proof.* Put `G(t) = log(1 + e^{−pt} + e^{−qt})` and `L(x) = log(1 + e^{−x})`. Let column `c` have
`A_c` and the heights `D, D + p, D + q`, and let column `i` (`1 ≤ i ≤ k`) have two maps,
`A_i = A_c/α_i` and the heights `B_i, B_i + g_i`. Then

`ψ_i(t) − ψ_c(t) = F_i(t)/A_c`, `F_i(t) = −d_i t + G(t) − α_i L(g_i t)`, `d_i = D − α_i B_i`.

So the order of the pressures of the columns `c, 1, …, k` is the order of `0, F_1, …, F_k`.
With the cumulants `κ_1, …, κ_4` of the uniform distribution on `{0, p, q}`,

`F_i(t) = (log 3 − α_i log 2) + (α_i g_i/2 − κ_1 − d_i) t + (κ_2 − α_i g_i²/4) t²/2 − κ_3 t³/6 + (κ_4 + α_i g_i⁴/8) t⁴/24 + t⁵ R_i(t)`,

where `R_i` and its derivative are bounded on `|t| ≤ 1`, uniformly for parameters near the base
point `α = α_0 := log 3/log 2`, `g = 1`, `p = p_0 := (3α_0/8)^{1/2}`, `q = 2p_0` of II.2. At the
base point `κ_2 = α_0/4`, `κ_3 = 0` and `κ_4 + α_0/8 = −24 c_4` with
`c_4 = α_0(3α_0 − 4)/768 > 0`.

Let `ε > 0` be small. Keep `p = p_0` and choose `q` near `2p_0` with `κ_3 = −6 c_4 a ε`; this is
possible because the derivative of `κ_3` in `q` is `p_0²/3 ≠ 0` at the base point. For each `i`
choose, in this order,

`α_i` with `log 3 − α_i log 2 = c_4 w_i ε⁴`; `g_i > 0` with `κ_2 − α_i g_i²/4 = 2 c_4 u_i ε²`;
`d_i` with `α_i g_i/2 − κ_1 − d_i = c_4 v_i ε³`.

All parameters tend to the base point as `ε → 0`, and

`F_i(εs)/(c_4 ε⁴) = w_i + v_i s + u_i s² + a s³ − λ_i s⁴ + ε s⁵ R_i(εs)/c_4`, with `λ_i → 1`.

So `F_i(εs)/(c_4ε⁴) → M_i(s)` uniformly on `[0, s_1]`, with the first derivative. Because the
changes of the model are simple, there are no other ties for the lowest value, and the lowest
function is unique at the ends, for small `ε` the
lower envelope of `0, F_1, …, F_k` on `[εs_0, εs_1]` has the same `m` parts in the same order,
with simple changes.

Now fix such an `ε`, small enough that also `εs_1 ≤ 1` and `εs_1 (D + q + 1) < log 2` below. Take `D = 1`
(then `D > d_i`, because `d_i` is near `α_0/2 − p_0 < 1/10`), `B_i = (D − d_i)/α_i > 0`, and
`A_c > 0` below `D` and below every `α_i B_i`. Then all heights are below the widths. Every one
of these columns has `S(t) > 1` on `[0, εs_1]`: `S_c(t) ≥ 3e^{−(D+q)t}` and
`S_i(t) ≥ 2e^{−(B_i+g_i)t}`, and `B_i + g_i < D + q + 1` near the base point (`B_i` is near 0.62,
`g_i` near 1). So all these pressures are negative there. Add a
column 0 with one map such that `t_min = εs_0` exactly (the construction of the first note; it
needs `S > 1` at `εs_0` for the other columns, and column 0 is never the lowest). A common
factor gives strict gaps. The spectrum partition of this carpet starts with the `m` parts found
above (the last of them may be longer than in the model). All columns in it are
non-homogeneous, and the changes between these parts are simple. So, in the notation of
Corollary D,

`θ_{1,min} < θ_{1,max} < θ_{2,min} < θ_{2,max} < … < θ_{m,min} < θ_{m,max}`:

the inequality inside a part is strict because the column is not homogeneous, and the
inequality between two parts is strict because the two derivatives differ at the change. These
are `2m` different points of non-analyticity, whatever happens after `εs_1` (the last part may
be longer, there may be more parts, and a tangential change there can only make `θ_{m,max}`
equal to the next value). The carpet has `1 + 2k + 3` maps. ∎

This lemma is an existence statement. The `ε` it needs is very small, so the columns of these
carpets differ only far behind the decimal point. The explicit carpets of Theorem 3 were found
by solving for the positions of the crossings directly.

#### Lemma K (a chain with `3k + 2` parts)

> Let `k ≥ 1`, `m_j = 6j + 1`, `θ_1 = 0`, `θ_{j+1} = θ_j + 6/(j + 1)`, and for `r > 0`
>
> `P_j(s) = −(s + R_j)(s − T_j)(s − 3j)(s − 3j − 1)`, `R_j = r + (m_j − θ_j)/2`, `T_j = r − (m_j + θ_j)/2`.
>
> The four roots of `P_j` add up to 0, so `P_j(s) = −s⁴ +` (a quadratic). For all large `r` the
> lower envelope of `0, P_1, …, P_k` on the line has exactly `3k + 2` parts, in the order
>
> `P_k, P_{k−1}, …, P_1, 0, P_1, 0, P_2, 0, …, P_k, 0, P_k`,
>
> every change is simple, and at every other point the lowest function is unique.

*Proof.* Write `n_j = 3j(3j + 1)` and `ρ_j = R_j T_j = r² − θ_j r − (m_j² − θ_j²)/4`. Multiplying
out, `P_j(s) = −s⁴ + q_j(s)` with

`q_j(s) = ρ_j (s − 3j)(s − 3j − 1) + (m_j² − n_j) s² − m_j n_j s`.

*The roots.* `θ_{j+1} − θ_j ≤ 3 < 6 = m_{j+1} − m_j`, so `R_j` increases with `j` and `T_j`
decreases. For large `r`: `−R_k < … < −R_1 < 3 < 4 < 6 < 7 < … < 3k < 3k + 1 < T_k < … < T_1`.

*The middle.* On `(−R_1, T_k)` every `P_j` is negative exactly on `(3j, 3j + 1)`. So the parts
there are `0, P_1, 0, P_2, …, P_k, 0`: `2k + 1` parts, and each change is at a simple root of one
`P_j` where the other `P_i` are positive.

*Pairs.* Let `i < j`. `P_j − P_i = q_j − q_i` is a quadratic with the leading coefficient
`ρ_j − ρ_i + O(1) = −(θ_j − θ_i) r + O(1) < 0`. It is positive at `3i + 1/2` (there
`P_i < 0 < P_j`) and negative at `3j + 1/2`. So it has two simple roots `σ_{ij} < 3i + 1/2 < μ_{ij} < 3j + 1/2`,
and `P_j < P_i` exactly outside `[σ_{ij}, μ_{ij}]`.

*The right end.* For `s ≥ T_k` we have `s > μ_{ik}` for every `i < k`, so `P_k` is below every
other `P_i`; and `P_k < 0` for `s > T_k`. One part, `P_k`.

*The left end.* Put `s = −r x`. From the formula for `q_j`,
`q_j(−rx) = r⁴x² + r³ x (m_j − θ_j x) + O(r²)`, uniformly for `x` in a compact set, with the
derivative in `x`. So `(P_j − P_i)(−rx)/r³ → x (ℓ_j(x) − ℓ_i(x))` with the lines
`ℓ_j(x) = m_j − θ_j x`, and `σ_{ij}/r → −x_{ij}`, where `x_{ij} = (m_j − m_i)/(θ_j − θ_i)` is the
point where `ℓ_i` and `ℓ_j` meet. The slopes `−θ_j` decrease with `j`, and
`x_{j,j+1} = 6/(θ_{j+1} − θ_j) = j + 1` increases with `j`. Hence for `i < j` the number `x_{ij}`,
a weighted mean of `x_{i,i+1}, …, x_{j−1,j}`, lies in `[i + 1, j]`, with `x_{ij} < j` if
`i < j − 1` and `x_{ij} > i + 1` if `j > i + 1`. For large `r` this gives

`σ_{k−1,k} < σ_{k−2,k−1} < … < σ_{12} < −R_1`, `σ_{ij} > σ_{j−1,j}` for `i < j − 1`, `σ_{ij} < σ_{i,i+1}` for `j > i + 1`

(recall `−R_1/r → −1` and `x_{12} = 2`). Put `σ_{01} = −R_1` and `σ_{k,k+1} = −∞`. For
`s ∈ (σ_{j,j+1}, σ_{j−1,j})` and `i < j` we have `s < σ_{j−1,j} ≤ σ_{ij}`, so `P_j < P_i`; and for
`i > j` we have `s > σ_{j,j+1} ≥ σ_{ji}` and `s < μ_{ji}`, so `P_j < P_i`. So `P_j` is the lowest of
the `P`'s on this interval, and it is negative there because `P_1 < 0` for `s < −R_1`. These are
`k` parts, `P_k, …, P_1` from left to right, and each change is at a simple root of one
difference where the other `P`'s are strictly higher. At `−R_1` the change is between `P_1` and
`0`, at a simple root of `P_1`, and the other `P_j` are positive there.

In total `k + (2k + 1) + 1 = 3k + 2` parts. ∎

The script `chain_model.py` computes this envelope with exact rational arithmetic for
`k = 1, …, 8` (with `r` between 50 and 500) and finds the stated order of parts. How large `r`
must be grows like `6k²`: in computations for `k ≤ 8` the order is as stated as soon as the
leading coefficient of `P_k − P_{k−1}` is negative.

#### Proof of Theorem 4

*Even `N`.* Let `P_1, …, P_k` be as in Lemma K, with `r` so large that the lemma holds. All
`3k + 1` changes lie in a bounded interval. Choose `s_* > 0` so large that they lie in
`(s_0 − s_*, s_1 − s_*)` for some `0 < s_0 < s_1`, and put `M_i(s) = P_i(s − s_*)`. Then
`M_i(s) = −s⁴ + 4 s_* s³ + …`: all `M_i` have the same cubic term. By Lemma M with `m = 3k + 2`
there is a carpet with `2k + 4` maps and at least `6k + 4` points.

*Odd `N`.* Use the model on `[0, s_1]`. The interval `[0, s_0]` lies to the left of all
changes: in the coordinates of Lemma K it is where `P_k` is negative and strictly the lowest of
the `P`'s. In the proof of Lemma M the convergence holds on `[0, s_1]`. So `ε` can be chosen so
small that, in addition, on `[0, εs_0]`

`F_k ≤ −μ` and `F_k ≤ F_i − μ` for every `i ≠ k`, for some `μ > 0`.

Now build the columns as in Lemma M, and, before column 0 is chosen, give column `c` a fourth
map with the height `e^{−E}`, `E` large. Every `F_i` becomes `F_i + h`, with the same
`h(t) = log(1 + e^{−Et}/S_c(t)) > 0` for all `i`. So the order among the two-map columns does
not change. As `E → ∞`, `h → 0` on `[εs_0, εs_1]` with its derivative, so the `m` parts with their
simple changes stay.

On `[0, εs_0]` column `k` stays strictly the lowest of the two-map columns, so only `c` and `k`
matter. At `t = 0`, `F_k + h = log 4 − α_k log 2 > 0`. At a zero of `F_k + h` in `(0, εs_0]` we
have `h = −F_k ≥ μ`, hence `e^{−Et}/S_c ≥ e^{μ} − 1`, and the derivative of `h` is below
`−(E − D − q)(1 − e^{−μ})`. For large `E` this is below `−max |F_k'|`. So at every such zero
the derivative of `F_k + h` is negative: there is exactly one zero `t_c`, it is simple, column
`c` is the lowest on `(0, t_c)`, and column `k` is the lowest on `(t_c, εs_0]`. Choose column 0
such that `t_min` is a point of `(0, t_c)`. The partition now starts with `m + 1` parts with
simple changes. The carpet has `2k + 5` maps and at least `2(m + 1) = 6k + 6` points. ∎

*A limit of this family.* The review of 15 November showed that the lower envelope of `0` and
`k ≥ 2` polynomials `−s⁴ + a s³ +` (quadratic) has at most `4k` parts (the second referee
found this count). Proposition E below, of 3 December 2026, improves this to `3k + 2` for
every `k`, which is the number of Lemma K. For `k = 2` this is 8: eight parts is the most that
two two-map columns and one three-map column can give near the touching point.

<!-- figure:bounds -->

#### Proposition E (the model gives no more than `3k + 2` parts)

Added on 3 December 2026. It answers the question on the model in Part III, item 2.

> Let `M_1, …, M_k` be as in Lemma M, and suppose that every change of the lowest function
> is as in Lemma M (exactly two functions, with different derivatives). Then the lower
> envelope of `0, M_1, …, M_k` on the whole line has at most `3k + 2` parts. So `3k + 2`, the
> number of Lemma K, is the largest possible.

*Proof.* Add `s⁴ − a s³` to all functions. The order of the values does not change. So we
count the parts of the lower envelope of `Z(s) = s⁴ − a s³` and `k` polynomials `Q_i` of
degree at most 2. Write the envelope as a word in the letters `Z, 1, …, k`.

*The letters `1, …, k`.* Delete the letters `Z` from the word and join equal neighbours. Call
the length of the result `L`. The result has no pattern `i … j … i … j` with `i ≠ j`,
because `Q_i − Q_j` has degree at most 2 and changes sign at most twice. Such a word (a
Davenport–Schinzel sequence of order 2) has length at most `2k − 1`. Proof by induction on
`k`: let `x` be the letter whose first occurrence is the latest. If `x` occurred twice,
some letter `y ≠ x` would stand between the two occurrences, and `y` also occurs before the
first `x`; that is the pattern `y … x … y … x`. So `x` occurs once. Delete it, and join its
two neighbours if they are equal. The new word has `k − 1` letters and is at most two letters
shorter. So `L ≤ 2k − 1`.

*The letter `Z`.* The set `S_i = {Z ≤ Q_i}` is the set where a polynomial of degree 4 with
leading coefficient 1 is not positive. It is empty, one interval, or two intervals, which
we call the *lobes* of `i`. The lowest function is `Z` exactly on `V = S_1 ∩ … ∩ S_k`. An
intersection of `k` sets, each a union of at most two intervals, has at most `k + 1`
components. So the letter `Z` occurs `z ≤ k + 1` times.

*Equal neighbours of `Z`.* Let `e` be the number of letters `Z` whose two neighbours are the
same letter `i`. Such a part of `Z` is a component `[x, y]` of `V` with `Q_i < Z` just to the
left of `x` and just to the right of `y`. So `[x, y]` is a lobe of `i`. Every lobe of `i`
begins at the first root of `Z − Q_i` or ends at its last root. In the first case `Q_i < Z`
on all of `(−∞, x)`, so `[x, y]` is the first component of `V`. In the second case it is the
last component. Hence `e ≤ 2`.

*Count.* Two parts of the same `Q_i` are neighbours after the deletion of `Z` exactly when
one `Z` stood between them. So the number of parts of the `Q_i` is `L + e`, and the number
of all parts is `L + e + z ≤ (2k − 1) + 2 + (k + 1) = 3k + 2`. ∎

A numerical test, which is not part of the proof: the script `envelope_search.py` counts the parts for 20,000 random sets of quadratics and
20,000 random changes for each of `k = 1, …, 6`. The configuration of Lemma K gives exactly
`3k + 2` parts, and no set gives more.

**Consequence.** The carpets of Lemma M have `2k + 4` maps and at most `2(3k + 2) = 3N − 8`
points that come from this model. So the method of Theorem 4 cannot improve the bound
`f(N) ≥ 3N − 8`. A better lower bound needs columns of another kind: several columns with
three or more maps, or a contact of higher order.

### II.4 Evidence that four is the maximum for this pair, so that `f(6) = 10`

For six maps, the columns that occur in the partition have five maps or fewer (one map at
least is in a column that never occurs). The splits are: one column (one part); two two-map
columns (at most three parts, by the bound of two crossings); a two-map and a three-map column.
A homogeneous column gives a line, which meets a strictly concave pressure at most twice, and a
part of a homogeneous column gives one point, not two; such carpets have at most six points.
So

`10 ≤ f(6) ≤ max(10, 2 + 2Z)`,

where `Z` is the largest number of points `t > 0` at which a two-map pressure and a three-map
pressure (both non-homogeneous, not identical) can be equal.

The general bound available in Part II gives `Z ≤ 6`. Part VII, Theorem 24, proves `Z ≤ 4`. The reduction and numerical evidence below motivated that proof.

- *A reduction to one function of one variable.* With the normal form of II.2,
  `(F(t)/t)' = (α H_1(t) − H_2(t))/t²`, where `H_1` and `H_2` are the entropies of the Gibbs
  distributions `∝ e^{−E t}` on the levels `{0, 1}` and `{0, p, q}`. So the number of zeros of
  `F` is at most `2 +` the number of critical points of the ratio `R = H_1/H_2` on `t > 0`.
  (`F/t = const` has at most one more solution than `F/t` has critical points; these are the
  solutions of `R = 1/α`; and `R` takes a value at most once more than it has critical points.)
- *Three scans* (`entropy_ratio_scan.py`, results in `entropy-ratio-scan.txt`). On a grid of
  57,600 pairs `(p, q)` with `p` from 0.00103 to 1029 and `1.0001 ≤ q/p ≤ 10^6`, `R` has at most two
  critical points. (242 of these pairs lie where double precision is not enough, near `p = 1`
  with `q` close to `p`; they were recomputed with 60 digits.) On a fine grid of the region where
  anything happens (`0.7 ≤ p ≤ 1.4`, `1 ≤ q ≤ 2`, 40 digits) the same holds. Two critical points
  occur only in a small curved triangle with corners near `(0.83, 1.55)`, `(1, 1)`, `(1, 1.5)`.
  A random search over 400,000 parameter sets `(α, d, p, q)` found no `F` with more than four
  changes of sign.

A scan is not a proof. If `R` has at most two critical points for every `(p, q)`, then `Z = 4`
and `f(6) = 10`.

In the language of fewnomials, the crossings are the solutions of `x + y = 1`,
`Σ_{i=1}^3 x^{d_i} y^{e_i} = 1` with real exponents: a trinomial and a polynomial with four terms.
The general bounds of that theory are weaker than ours: 14 from Li–Rojas–Wang (their bound
`2^m − 2` for a trinomial and an `m`-term polynomial; it allows real exponents), and 62 from
the polynomial bound of Koiran–Portier–Tavenas, which is better only for many terms. The bound
6 above uses the special form of the pressures.

Descartes' rule alone cannot give `Z ≤ 4`: there are admissible parameters for which the
coefficients of `E` change sign five times, and for which Laguerre's refinement for the interval
`(0, 1)` (signs of the partial sums) also allows five zeros.

---

## Part III. What is still open

The list below records the earlier stages of the project. Parts VI and VII supply the subsequent results for finite profiles, accumulation at half dimension, and the exact six-map maximum.

1. The bounds at this stage allow 10, 12 or 14 for `f(6)`. Part VII, Theorem 24, proves the first value is the maximum. (An odd number of points needs a tangential change of column.
   That is a zero of multiplicity at least 3, and then five or six changes have total
   multiplicity above the bound 6.) Prove that the entropy ratio `R` of II.4 has at most two
   critical points.
2. The growth of `f(N)`. We have `3N − 9 ≤ f(N) ≤ N² − 5N + 8`. Is `f` linear? In the model of
   Lemma M the largest number of parts is exactly `3k + 2` (Proposition E, 3 December 2026),
   so this model cannot give more than `3N − 8`. A pair of
   columns with `n_1 + n_2` maps has `n_1 + n_2 − 1` essential parameters, which suggests at most
   `n_1 + n_2 − 1` crossings for a pair; no such bound is proved beyond two two-map columns.
3. Profiles of sets with a given dimension `a = dim_A F > 0`. Three conditions are necessary:
   every upper level set is `G_δ`; `φ(θ) < min(1, a)` for at most countably many directions
   (Wu); `φ(θ) + φ(ψ) ≥ a` for any two different directions (Proposition 5). They are not
   sufficient: Theorem 9 below (3 December 2026) gives a fourth condition, on three
   directions. Theorem 6 settles profiles with a zero, Theorem 7 one exceptional direction,
   and Theorem 10 every profile that differs from 1 in at most three directions. Theorem 14
   (Part V) does the same for any finite number of directions with algebraic cross-ratios.
   Open: profiles whose usual value is `a < 1` with two smaller values, some transcendental
   cross-ratios, infinitely many special directions, and the general case (IV.7, V.7). The same questions for projections from `ℝ^d` to `k`-planes
   remain to be investigated.
4. Lean: the spectrum formula and Corollary D of the carpet paper are not formalized, and
   neither are Lemma M and Lemma K.
5. A scan for question 1, made on 2 December 2026. Let `E` be the numerator of
   `(ψ_1 − ψ_2)'` for a two-map and a three-map column. The crossings on `t > 0` are at most
   one more than the zeros of `E` on `t > 0`. A rule of Budan–Fourier type bounds these zeros
   by a count of sign changes at `t = 0` along a sequence of generalized derivatives. The scan
   used two such sequences and took the smaller bound. For 200,000 random pairs of columns
   the bound was at most 3 in 199,996 cases, which gives at most four crossings there. In the
   other 4 cases the bound was 4, and the true number of zeros was 0 or 2. So these two
   sequences do not prove that four is the maximum. The rule allows a free shift in each
   step, and the scan did not use it. The sequences are our reading of the abstract of
   F. Bihan, arXiv:2611.12613; the paper itself was not read. Script:
   `scripts/research/carpets/budan_fourier_probe.py`.

---

## Part IV. Review and extensions: prescribing the ambient dimension

The classification in Part I prescribes all shadows simultaneously, but its realizing set
has dimension zero. Fixing the dimension of the original set is a different problem. The
following extensions combine that classification with standard product and Cantor-set
arguments. No priority claim is made for these consequences.

### IV.1 Two projections control the original set

> **Proposition 5 (two-projection bound).** If a non-empty bounded planar set `F` has
> dimension `a = dim_A F` and profile `φ`, then for any two distinct directions of `T`,
>
> `a ≤ φ(θ) + φ(ψ)`.

*Proof.* The linear map `L(x) = (π_θ x, π_ψ x)` is invertible when the directions are distinct
modulo `π`. It is bi-Lipschitz, and `L(F) ⊆ π_θ F × π_ψ F`. Multiplying local covers in the
maximum metric gives `dim_A(A × B) ≤ dim_A A + dim_A B`: take exponents strictly above the
two dimensions, multiply their covering constants, and then let the exponents decrease.
Monotonicity and bi-Lipschitz invariance give the result. ∎

Consequently every profile of a set of dimension `a` satisfies `φ(θ) ≥ max(0, a − 1)`.
In particular dimension 2 forces the constant profile 1, and at most one direction can have
value strictly below `a/2`.

This bound is known. The survey of Falconer (arXiv:2602.22002, February 2026) states the last
consequence, with the same reason: the inequality for the Assouad dimension of a product.

The covering-product step is formalized in `lean/Fractals/Profile/Positive.lean` as
`assouadDimLE_of_coordinate_images`. The same file proves that zero-dimensional shadows in
the two coordinate directions force zero ambient dimension, and rules out every positive
ambient dimension for such a profile. The passage from arbitrary distinct directions to
coordinates is the elementary invertible-linear-map argument above, not part of that file.

Wu (arXiv:2503.21923, Theorem 1.15) proves that the set of directions where
`φ(θ) < min(1, a)` is at most countable. That condition and the `G_δ` condition alone are
**not sufficient** at fixed `a`. For example, prescribe value 0 in two perpendicular
directions and value 1 everywhere else, and ask for `a = 1`. Its upper level sets are open
apart from the trivial empty/full cases, and there are just two exceptional directions;
nevertheless Proposition 5 forces `a = 0`. Part I does realize this profile at dimension 0.

### IV.2 Exact answer when one shadow has dimension zero

> **Theorem 6 (profiles with a zero).** Let `φ : T → [0,1]` have `G_δ` upper level sets and
> `φ(θ_0) = 0`. Put `b = inf_{θ ≠ θ_0} φ(θ)`. The ambient dimensions of its bounded planar
> realizations are exactly the interval `[0,b]`. Every dimension in this interval has a
> compact realization.

*Proof.* Necessity follows from Proposition 5 applied to `θ_0` and every other direction.
For sufficiency choose `0 ≤ a ≤ b`. By Theorem 1 there is a compact set `F_0` of dimension
zero with profile `φ`. Place a compact set `C_a` of Assouad dimension `a` on the line
`ker π_{θ_0}`. Its projection has dimension 0 at `θ_0` and dimension `a` in every other
direction, because every nonzero linear map on a line is a similarity. Hence its profile
is bounded above by `φ`. The compact set `F_0 ∪ C_a` has ambient dimension `a` and profile
`φ`, by stability of Assouad dimension under finite unions. ∎

Here and below, for `0 < a < 1`, one may use the two-branch Cantor set with contraction
`λ_a = 2^{−1/a}`; it is `a`-Ahlfors regular. For the endpoints use a point and an interval.
Ahlfors regularity gives both Hausdorff and Assouad dimension `a`.

Thus two zero values force ambient dimension zero. Even a single zero value forces that
conclusion if the other values have infimum zero. This is an exact consequence of Part I
and Proposition 5; the realization argument in this subsection is not formalized in Lean.

### IV.3 Exact answer with at most one exceptional direction

> **Theorem 7.** Fix `0 ≤ a ≤ 2`, and let `φ : T → [0,1]` have `G_δ` upper level sets.
> Suppose `{θ : φ(θ) < min(1,a)}` has at most one element. Then `φ` has a compact realization
> of ambient dimension `a` if and only if `φ(θ) ≥ max(0,a−1)` for every `θ`.

*Proof.* Necessity is Proposition 5. For sufficiency it is enough to construct a compact
set `E` with dimension `a` and profile bounded above by `φ`: adjoining the zero-dimensional
realizer `F_0` from Theorem 1 then gives precisely `φ`. If `a = 0`, use `F_0` itself.

Suppose first `0 < a < 1`. If there is no exceptional direction, the union of two copies
of `C_a` on nonparallel lines has constant profile `a`, as required. Otherwise rotate
coordinates so the exceptional direction is horizontal, and put `b = φ(0) < a`.
For `b = 0`, use `C_a` on the vertical axis. For `0 < b < a`, let `g : C_a → C_b` be the
address-preserving bijection between the two binary Cantor sets, and put
`E = {(g(x), x) : x ∈ C_a}`.
This construction has the stronger property of being `a`-Ahlfors regular and having
exactly the value `b` in the exceptional direction and `a` in every other direction,
before adjoining `F_0`.

We verify all its projections. If the addresses of `x,y` first differ at digit `j`, then

`|x − y| ≥ (1−2λ_a)λ_a^{j−1}`, `|g(x) − g(y)| ≤ λ_b^{j−1}`.

Thus `g` is Lipschitz, and on any level-`n` cylinder its Lipschitz constant is at most
`L_n = (λ_b/λ_a)^n/(1−2λ_a)`, which tends to zero. The graph is bi-Lipschitz to `C_a`,
so it is `a`-Ahlfors regular and its ambient dimension is `a`; its horizontal shadow is
exactly `C_b`. For any other
direction `θ`, choose `n` so that `|cos θ| L_n ≤ |sin θ|/2`. On each level-`n` cylinder,
the projection `x ↦ cos θ g(x) + sin θ x` has distance between images at least
`|sin θ| |x−y|/2` and at most `(|sin θ| + |cos θ| L_n)|x−y|`. It is therefore
bi-Lipschitz on each of finitely many cylinders, each of dimension `a`. Finite-union
stability gives projection dimension `a`. This proves the required bound in every direction.

Now suppose `1 ≤ a ≤ 2`. If there is an exceptional direction, let its value be `b` and
rotate it to the horizontal axis; otherwise select any direction and put `b = 1`.
By the assumed lower bound `0 ≤ a−b ≤ 1`. Take
`E = C_b × C_{a−b}` in these coordinates. The product of the regular measures is
`a`-Ahlfors regular, so `dim_A E = a`. Its selected shadow has dimension `b`, and all other
shadows have dimension at most 1, the prescribed value in those directions. This finishes
the construction. ∎

### IV.4 Two exceptional directions when the ambient dimension is at least one

> **Theorem 8.** Fix `1 ≤ a ≤ 2`. Suppose `φ : T → [0,1]` has `G_δ` upper level sets and
> differs from 1 in at most two directions. It has a compact realization of dimension `a`
> if and only if `φ(θ) + φ(ψ) ≥ a` for every two distinct directions.

*Proof.* Necessity is Proposition 5. If there are fewer than two exceptional directions,
use Theorem 7. Otherwise call their values `b,c`. The condition `b+c ≥ a` permits
`u ∈ [0,b]`, `v ∈ [0,c]` with `u+v = a` (for example `u = a−c`, `v = c`;
`a ≥ 1 ≥ c` ensures `u ≥ 0`). Let `L(x) = (π_θ x, π_ψ x)` and set
`E = L^{−1}(C_u × C_v)`. It has dimension `a` and its two specified shadows have
dimensions `u,v`, no larger than `b,c`. All other shadows have dimension at most 1.
Adjoin `F_0` from Theorem 1 to make every shadow exactly the prescribed value. ∎

For example, two directions of value `1/2` and value 1 everywhere else are realizable at
ambient dimension 1: use the inverse coordinate image of `C_{1/2} × C_{1/2}` and adjoin
the zero-dimensional realizer. No assertion about the other projections of that product
is needed beyond their universal upper bound 1. Theorems 7 and 8 are written proofs;
their Cantor/product constructions are not formalized in the new Lean file.

### IV.5 A tight pair of shadows forces every third shadow to be larger

Added on 3 December 2026. The three necessary conditions of Part III, item 3, are not
sufficient. The reason is a new necessary condition on three directions.

> **Theorem 9 (three shadows).** Let `F ⊂ ℝ²` be bounded and non-empty, with `a = dim_A F` and
> profile `φ`. Let `θ_1 ≠ θ_2` be directions with `φ(θ_1) + φ(θ_2) = a`. Put `b = φ(θ_1)` and
> `c = φ(θ_2)`, and suppose `0 < b ≤ c < 1`. Then `φ(θ) > c` for every direction `θ` other
> than `θ_1` and `θ_2`.

Proposition 5 gives `φ(θ) ≥ a − b = c`. The theorem says that equality is impossible. Each
hypothesis is needed. If `b = 0`: a Cantor set of dimension `a < 1` on a line has the shadows
`0, a, a`. If `c = 1`: the set `C_b × [0,1]` has the shadows `b, 1, 1`. If the pair is not
tight: the graph in the proof of Theorem 7 has the shadows `b' < a`, `a`, `a`.

For a product `F = A × A` the third shadow in the direction of the diagonal is `A + A`, and
the statement `dim_A(A + A) > dim_A A` for `0 < dim_A A < 1` is Corollary 2.4 of Fraser,
Howroyd and Yu (arXiv:1802.03324). Theorem 9 uses the same tool, the inverse theorem of
Hochman. What is added here is the step from a set with a tight pair of shadows to a product.

*Earlier work.* A search of the literature on 3 December 2026 found no statement of Theorem 9
and no condition on three or more directions for the Assouad dimension. This does not
establish priority. The nearest statements that we found are these.

- Theorem 2.1 of Fraser, Howroyd and Yu is a statement for two different sets on the line.
  It is for the upper box dimension of `F_1 + F_2`, under the condition `dim_A F_1 < 1`. For
  a product `A × B`, Theorem 9 probably follows from it with weak tangents. We have only a
  sketch of that. It does not cover sets that are not products.
- Anttila and Fraser (arXiv:2610.26119, October 2026) write that the only results on the
  Assouad dimension of sumsets known to them are that Corollary 2.4 and the general theorems
  on projections.
- For sets of dimension 1 that are regular in the sense of Ahlfors and David, and at one
  scale, three directions with projections of size `δ^{−1/2−ε}` are the start of Bourgain's
  proof of his discretized projection theorem. We know this from the description in the
  introduction of Orponen, arXiv:1504.07189; we did not read Bourgain's paper. The same
  introduction names the four corners Cantor set of dimension 1: three of its projections
  are small. Its two coordinate shadows have dimension `1/2`, and its shadow at 45° has
  dimension `log 3/log 4 > 1/2`. This agrees with Theorem 9.

**The tool.** `D_n` is the partition of `ℝ` into the intervals `[k 2^{−n}, (k+1) 2^{−n})`.
For a probability measure `μ` on `[0,1)`, `H(μ, D_n)` is the Shannon entropy (base 2) of `μ`
on `D_n`, and `H_n(μ) = H(μ, D_n)/n`. For `D ∈ D_i` with `μ(D) > 0`, the *component* `μ^D` is
`μ` restricted to `D`, normalized, and moved to `[0,1)` by the affine map that sends `D` to
`[0,1)`.

> **Theorem H** (Hochman, Annals of Mathematics 180 (2014); Theorem 2.8 in arXiv:1212.1873).
> For every `ε > 0` and integer `m ≥ 1` there is `δ = δ(ε, m) > 0` such that for every
> `n > n(ε, δ, m)` the following holds. Let `μ, ν` be probability measures on `[0,1]`. Suppose
> that `H_m(μ^D) < 1 − ε` for a set of components of probability more than `1 − ε`, when the
> level `i` is uniform in `{0, …, n}` and `D ∈ D_i` is chosen with probability `μ(D)`. If
> `H_n(ν) > ε`, then `H_n(μ ∗ ν) ≥ H_n(μ) + δ`.

Hochman states it as a conclusion from his Theorem 2.7, the inverse theorem, and gives no
separate proof. In the proof below we use it only when **every** component of `μ` has
`H_m(μ^D) < 1 − ε`. The proof of Theorem 16 in Part V uses the statement as it is.

*Proof of Theorem 9.*

**Step 0: coordinates.** Let `ℓ_1 = π_{θ_1}`, `ℓ_2 = π_{θ_2}`, `ℓ_3 = π_θ`. These linear forms
are pairwise not proportional, so `ℓ_3 = αℓ_1 + βℓ_2` with `α, β ≠ 0`. The map
`L(z) = (αℓ_1(z), βℓ_2(z))` is a linear bijection of the plane, hence bi-Lipschitz. Replace
`F` by `L(F)`. Then, with

`A = {x : (x,y) ∈ F}`, `B = {y : (x,y) ∈ F}`, `S = {x + y : (x,y) ∈ F}`,

we have `dim_A A = b`, `dim_A B = c`, `dim_A F = a = b + c`, and `S` is the shadow `π_θ F`
of the original set. We prove `dim_A S > c`.

**Step 1: constants.** For each `η > 0` there is `C_η ≥ 1` such that for every interval `J`
and every `0 < r ≤ |J|`,

`N_r(A ∩ J) ≤ C_η (|J|/r)^{b+η}`, `N_r(B ∩ J) ≤ C_η (|J|/r)^{c+η}`.

(If `J` meets `A` at `x_0`, then `J ⊂ B(x_0, |J|)`.) A closed interval of length `2r` meets at
most three intervals of a partition of the line into intervals of length `r`. So:

(∗) if `J` is an interval and `J` is cut into `2^m` equal intervals, at most
`3 C_η 2^{(b+η)m}` of them meet `A`, and at most `3 C_η 2^{(c+η)m}` of them meet `B`.

The statement (∗) does not change when `A` and `B` are translated and scaled.

Fix the parameters in this order. Put `η_0 = (1 − c)/2` and `ε_H = min{(1 − c)/4, b/4}`.
Choose an integer `m_H` with `log_2(3 C_{η_0})/m_H < (1 − c)/4`. Then

(1) `c + η_0 + log_2(3 C_{η_0})/m_H < 1 − (1 − c)/4 ≤ 1 − ε_H`.

Let `δ = δ(ε_H, m_H)` and `n_H = n(ε_H, δ, m_H)` be the numbers of Theorem H. Put
`η = min{δ/40, b/40}`. The numbers `δ` and `η` depend only on `b`, `c` and `C_{η_0}`.

We show: for every integer `n > max{n_H, log_2(3 C_η)/η}` there are `z ∈ S` and `0 < s < R`
with `R/s = 2^{n+1}` and

(2) `N_s(S ∩ B(z, R)) ≥ 2^{(c + δ/2)n} / 10`.

Since `n` is arbitrary, (2) gives `dim_A S ≥ c + δ/2`. Fix such an `n`, and put `κ = η²/16`
and `ε = min{η/2, κ/(20n)}`.

**Step 2: a full window.** *Claim: there are arbitrarily large multiples `N` of `n` and a
square `Q_0` such that, when `Q_0` is cut into `4^N` equal squares, at least `2^{(a − 2ε)N}`
of them meet `F`.*

For every `K_0` there are `x ∈ F` and `0 < r < R` with `R/r ≥ K_0` and
`N_r(F ∩ B(x,R)) ≥ (R/r)^{a−ε}`. Otherwise this fails for some `K_0`, and since
`N_r(B(x,R)) ≤ (2K_0 + 1)²` when `R/r < K_0`, the exponent `a − ε` would work in the
definition of `dim_A F`. Let `Q_0` be the half-open square with centre `x` and side `ρ = 4R`,
and let `N` be the largest multiple of `n` with `ρ 2^{−N} ≥ r`. A square of side `ρ 2^{−N}`
lies in a ball of radius `2^n r`, which at most `4^{n+2}` balls of radius `r` cover. So the
number `M` of the small squares that meet `F` is at least `(R/r)^{a−ε} 4^{−n−2}`. Since
`2^N ≤ ρ/r = 4R/r` and `a ≤ 2`, `M ≥ 2^{(a−ε)N − 2n − 8}`, and `M ≥ 2^{(a−2ε)N}` as soon as
`N ≥ (2n+8)/ε`. Also `N → ∞` as `K_0 → ∞`. This proves the claim.

Translate and scale so that `Q_0 = [0,1)²`. Dimensions, (∗) and the claim (2) are not
affected. Let `X` be the set of the `M` squares of side `2^{−N}` in `[0,1)²` that meet `F`.

**Step 3: one component that is almost a product.** Choose a square of `X` uniformly at
random and let `(x, y)` be its lower left corner. For `0 ≤ k ≤ N` let `x_k`, `y_k` be the
first `k` binary digits of `x` and `y`. All entropies are in bits.

- `H(x_N, y_N) = log_2 M ≥ (a − 2ε)N`.
- `H(x_N) ≤ (b + ε)N + log_2(3C_ε)` and `H(y_N) ≤ (c + ε)N + log_2(3C_ε)`, by (∗) with
  `J = [0,1)` and `m = N`, because `x_N` takes only values whose interval meets `A`.

For `j = 0, …, N/n − 1` and a square `Q` of side `2^{−jn}` that the pair `(x_{jn}, y_{jn})`
names with positive probability `p(Q)`, let `ϑ_Q` be the conditional law, given `Q`, of the
pair (next `n` digits of `x`, next `n` digits of `y`). It is a probability on `G × G`,
`G = {0, …, 2^n − 1}`. Write `ϑ_Q^x`, `ϑ_Q^y` for its marginals and
`I(ϑ_Q) = H(ϑ_Q^x) + H(ϑ_Q^y) − H(ϑ_Q) ≥ 0` for its mutual information.

By the chain rule,

`H(x_N, y_N) = Σ_j Σ_Q p(Q) H(ϑ_Q)`.

Conditioning does not increase entropy, so

`H(x_N) = Σ_j H(x_{(j+1)n} | x_{jn}) ≥ Σ_j H(x_{(j+1)n} | x_{jn}, y_{jn}) = Σ_j Σ_Q p(Q) H(ϑ_Q^x)`,

and the same holds for `y`. Let `Av` be the mean over `j` uniform in `{0, …, N/n − 1}` and `Q`
with weight `p(Q)`. Then, for `N` large,

(3) `Av H(ϑ_Q) = (n/N) log_2 M ≥ (a − 2ε)n`,

(4) `Av I(ϑ_Q) ≤ (n/N)(H(x_N) + H(y_N) − H(x_N,y_N)) ≤ 4εn + 2n log_2(3C_ε)/N ≤ 5εn`.

In (4) we used `a = b + c`. This is the place where the tight pair enters.

The first marginal `ϑ_Q^x` is carried by the intervals, among the `2^n` equal parts of the
side of `Q`, that meet `A`. By (∗) and the choice of `n`,
`H(ϑ_Q^x) ≤ (b + η)n + log_2(3C_η) ≤ (b + 2η)n`, and `H(ϑ_Q^y) ≤ (c + 2η)n`. So
`H(ϑ_Q) ≤ (a + 4η)n`, and `D(Q) = (a + 4η)n − H(ϑ_Q) ≥ 0` has `Av D ≤ (4η + 2ε)n ≤ 5ηn` by
(3). By Markov's inequality, `D ≥ 20ηn` has weight at most `1/4`, and `I ≥ 20εn` has weight
at most `1/4`. So there is a `Q` with `D(Q) < 20ηn` and `I(ϑ_Q) < 20εn ≤ κ`. Fix it and write
`ϑ = ϑ_Q`. Then

(5) `H(ϑ^y) ≥ H(ϑ) − H(ϑ^x) > (c − 18η)n`, and in the same way `H(ϑ^x) > (b − 18η)n`.

**Step 4: from almost independent to independent.** Let `P` be the law of `u + v` for
`(u,v)` with law `ϑ`, and `P_0 = ϑ^x ∗ ϑ^y` the law of `u' + v'` for independent `u'`, `v'`
with the laws `ϑ^x`, `ϑ^y`. The divergence of `ϑ` from `ϑ^x ⊗ ϑ^y` is `I(ϑ) < κ` bits, so by
Pinsker's inequality the total variation distance is `τ ≤ √κ = η/4`. Take a coupling of
`(u,v)` and `(u',v')` in which they differ with probability `τ`, and let `Z` be the indicator
that they differ. On `Z = 0` the sums agree, and a sum takes fewer than `2^{n+1}` values. So

`H(P_0) ≤ H(Z) + H(u'+v' | Z) ≤ 1 + H(u+v | Z) + τ(n+1) ≤ H(P) + 1 + ηn/2`.

(6) `H(P) ≥ H(P_0) − ηn − 1`.

**Step 5: the inverse theorem.** Let `μ` be the measure on `[0,1)` with the mass `ϑ^y(v)` at
`v 2^{−n}`, and `ν` the measure with the mass `ϑ^x(u)` at `u 2^{−n}`. Then
`H(μ, D_n) = H(ϑ^y)`, `H(ν, D_n) = H(ϑ^x)`, and `H(μ ∗ ν, D_n) = H(P_0)`, because `μ ∗ ν`
has the mass `P_0(k)` at `k 2^{−n}`.

Every component of `μ` has `H_{m_H} < 1 − ε_H`. Indeed let `D ∈ D_i` with `μ(D) > 0`. The
entropy `H(μ^D, D_{m_H})` is at most `log_2` of the number of the `2^{m_H}` equal parts of
`D` that carry mass. A point `v 2^{−n}` carries mass only if the corresponding part of the
side of `Q` meets `B`. If `i + m_H ≤ n`, the number of parts of `D` that carry mass is at
most `3C_{η_0} 2^{(c+η_0) m_H}` by (∗). If `i ≤ n < i + m_H`, each part holds at most one
point of `2^{−n}ℤ`, and `D` holds at most `3C_{η_0} 2^{(c+η_0)(n−i)}` points with mass. If
`i > n`, `D` holds one point. In all cases, by (1),
`H_{m_H}(μ^D) ≤ c + η_0 + log_2(3C_{η_0})/m_H < 1 − ε_H`.

Also `H_n(ν) > b − 18η ≥ b/2 > ε_H` by (5). Since `n > n_H`, Theorem H gives
`H_n(μ ∗ ν) ≥ H_n(μ) + δ`, that is

`H(P_0) ≥ H(ϑ^y) + δn > (c − 18η + δ)n`.

With (6) and `19η < δ/2`,

(7) `H(P) > (c + δ/2)n − 1`.

**Step 6: counting.** Let `W = {u + v : ϑ(u,v) > 0}`. Then `|W| ≥ 2^{H(P)} > 2^{(c+δ/2)n}/2`.
Let `s = 2^{−(j+1)n}` and let `q` be the lower left corner of `Q`. If `ϑ(u,v) > 0`, the
square with the corner `q + (us, vs)` and side `s` meets `F`, so `S` has a point in
`[σ + ks, σ + (k+2)s)`, where `k = u + v` and `σ` is the sum of the coordinates of `q`. A
closed interval of length `2s` meets at most five of these intervals. All of them lie in an
interval of length `2^{n+1} s`, hence in a ball `B(z, R)` with `z ∈ S` and `R = 2^{n+1} s`.
So `N_s(S ∩ B(z,R)) ≥ |W|/5`, which is (2). ∎

**Remarks.** (i) The gain `δ` depends on `b`, `c` and on one covering constant of `B`. It is
not uniform: for the sets of Lemma P below the third shadow is as close to `c` as we like.
(ii) The proof does not use the Balog–Szemerédi–Gowers theorem. For the Assouad dimension
the loss `ε` can be taken to zero while the block length `n` stays fixed. Then one block
has mutual information close to zero in absolute terms, not only relative to `n`.

### IV.6 Exact answer with at most three special directions

> **Lemma N (digit sets).** Let `n_k ≥ 1` be integers and `ρ_k ∈ (0,1)`, both from finite
> lists, with `n_k ρ_k ≤ 1` for all `k`. Put `π_0 = 1`, `π_k = ρ_1 ⋯ ρ_k` and
> `M = {Σ_{k≥1} f_k π_k : 0 ≤ f_k < n_k}`. Then for every interval `I` of length `R ≤ 1` and
> `0 < r ≤ R`,
>
> `N_r(M ∩ I) ≤ 3 Π_{k_1 < k ≤ k_2} n_k`,
>
> where `k_1` is the largest `k` with `π_k ≥ R` and `k_2` the least `k` with `π_k ≤ r`.
> Moreover the points `Σ_{k ≤ K} f_k π_k` of level `K` are pairwise at least `π_K` apart.

Longer intervals need no separate bound, because `M ⊂ [0,1]`.

*Proof.* From `n_i ρ_i ≤ 1` we get `(n_i − 1)π_i ≤ π_{i−1} − π_i`, so
`Σ_{i>K}(n_i − 1)π_i ≤ π_K`. Thus `M` is the union of the *pieces* of level `K`: translates,
by the points of level `K`, of one set of diameter at most `π_K`. If two points of level `K`
first differ at the digit `i_0`, their distance is at least
`π_{i_0} − Σ_{i_0 < i ≤ K}(n_i − 1)π_i ≥ π_K`. An interval of length `R ≤ π_{k_1}` meets at
most three pieces of level `k_1`. Each of them is the union of `Π_{k_1<k≤k_2} n_k` pieces of
level `k_2`, and each such piece has diameter at most `π_{k_2} ≤ r`. ∎

> **Lemma P (a product with a small sum).** Let `0 < b ≤ c < 1` and `ε > 0`. There are
> compact sets `A, B ⊂ ℝ` with
>
> `dim_A A ≤ b`, `dim_A B ≤ c`, `dim_A(A × B) = b + c`, `dim_A(A + B) ≤ c + ε`.

*Proof.* Put `a = b + c` and `t = b/c ∈ (0,1]`. For an integer `q ≥ 2` let `p = ⌊q^t⌋` and
consider the two *types* `(p, q)` and `(p+1, q)`. A type `(p', q)` has the ratio
`ρ = (p'q)^{−1/a}` and the three exponents

`u = log p'/log(1/ρ)`, `v = log q/log(1/ρ) = a − u`, `w = log(p' + q − 1)/log(1/ρ)`.

Since `log p ≤ t log q < log(p+1)`, the first type has `u_1 ≤ b` and the second has
`u_2 > b`. As `q → ∞`, both `u_1, u_2 → b`, both `v → c`, and
`w ≤ v (1 + log 2/log q) → c`, because `p' + q − 1 ≤ 2q`. Fix `q` so large that `p ≥ 2`,
`u_2 < 1`, `v_1 < 1` and `w_1, w_2 ≤ min{c + ε, 1}`. Then `p'ρ < 1`, `qρ < 1` and
`(p' + q − 1)ρ ≤ 1` for both types.

Let `g_i = (u_i − b) log(1/ρ_i)` for the two types, so `g_1 ≤ 0 < g_2`. Choose the types of
the levels `k = 1, 2, …` one after the other: with `S_0 = 0`, the level `k` gets the first
type if `S_{k−1} > 0` and the second type otherwise, and `S_k = S_{k−1} + g`, where `g` is the
number of the chosen type. Then `g_1 ≤ S_k ≤ g_2` for all `k`, so every sum of the `g` over
consecutive levels is at most `G = g_2 − g_1` in absolute value. Let `p_k`, `ρ_k`, `π_k` be the
numbers of the levels and

`A = {Σ d_k π_k : 0 ≤ d_k < p_k}`, `B = {Σ e_k π_k : 0 ≤ e_k < q}`.

Then `A + B = {Σ f_k π_k : 0 ≤ f_k < p_k + q − 1}`. By Lemma N, with `ρ_min` the smaller
ratio and `k_1 < k_2` as there, `π_{k_1}/π_{k_2} ≤ ρ_min^{−2} R/r`. Further

`Π p_k = exp(Σ (b log(1/ρ_k) + g)) ≤ e^G (π_{k_1}/π_{k_2})^b`,

`Π q = Π ρ_k^{−a}/p_k ≤ e^G (π_{k_1}/π_{k_2})^{a−b}`,

`Π (p_k + q − 1) = Π ρ_k^{−w} ≤ (π_{k_1}/π_{k_2})^{c+ε}`,

all products and sums over `k_1 < k ≤ k_2`. So Lemma N gives `dim_A A ≤ b`, `dim_A B ≤ c`
and `dim_A(A + B) ≤ c + ε`. The product inequality in the proof of Proposition 5 gives
`dim_A(A × B) ≤ b + c`. For the other direction take `z ∈ A × B` and levels `k_1 < k_2`. The
ball `B(z, 2π_{k_1})` contains a product of two pieces of level `k_1`. It contains the
`Π p_k q = (π_{k_1}/π_{k_2})^a` pairs of points of level `k_2` in it, and two of these pairs
are at least `π_{k_2}` apart. So `N_r ≥ (R/(8r))^a` for `R = 2π_{k_1}`, `r = π_{k_2}/4`. ∎

> **Theorem 10 (three special directions).** Let `0 < a < 2`. Let `φ : T → [0,1]` have `G_δ`
> upper level sets and take the value 1 outside three directions, where its values are
> `b ≤ c ≤ d` with `b > 0`. Then `φ` has a compact realization of dimension `a` if and only if
>
> 1. `b + c ≥ a`, and
> 2. if `b + c = a` and `c < 1`, then `d > c`.

For such a function the hypothesis on the level sets always holds: every upper level set is
the whole circle of directions without at most three points, which is open. For `b = 0`
Theorem 6 gives the answer: `a ≤ c`. The values may be 1, so the theorem
includes the case of two special directions for every `a` in `(0,2)`; Theorem 8 had `a ≥ 1`.

*Proof.* Necessity: condition 1 is Proposition 5 and condition 2 is Theorem 9.

Sufficiency. As in Theorems 7 and 8 it is enough to find a compact `E` with `dim_A E = a`
whose shadows in the three directions are at most `b`, `c`, `d`; then `E ∪ F_0` realizes `φ`.
Use the coordinates of Step 0 above, for the three directions in the order of the values
`b, c, d`. In these coordinates the three shadows of a product `A × B` are scaled copies of
`A`, `B` and `A + B`.

*Case `c = 1`.* Then `d = 1` and `b ≥ a − 1`. Take `A = C_u` with `u = max{a − 1, 0} ≤ b` and
`B = C_{a−u}`; here `a − u ≤ 1`.

*Case `c < 1` and `b + c = a`.* By condition 2, `d > c`. Lemma P with `ε = d − c` gives `A`
and `B`.

*Case `c < 1` and `b + c > a`.* The open interval from `max{0, a − c}` to `min{b, a}` is not
empty. Take `b'` in it and `c' = a − b'`. Then `0 < b' < b`, `0 < c' < c ≤ d`, and
`b' + c' = a`. Lemma P for the pair `b', c'` (in increasing order, with the roles of `A` and
`B` exchanged if `b' > c'`) and `ε = d − max{b', c'} > 0` gives `A` and `B`. ∎

**Example.** Let `a = 1`. Three directions of value `1/2` and the value 1 elsewhere satisfy
the three conditions of Part III, item 3, and are not realizable at dimension 1. Three
directions with the values `1/2`, `1/2`, `d` and the value 1 elsewhere are realizable at
dimension 1 exactly when `d > 1/2`. A concrete set for `d` close to `1/2`: let `A_L` be the
set of numbers with digits `0, …, L − 1` in base `L²`. Then `A_L × A_L` has dimension 1, its
coordinate shadows have dimension `1/2`, and its shadow along the diagonal is `A_L + A_L`,
with digits `0, …, 2L − 2` and dimension `log(2L − 1)/(2 log L)`, which tends to `1/2`.

### IV.7 What is open for profiles after Theorem 10

1. **Generic value below one.** Let `0 < a < 1` and `0 < b ≤ c < a` with `b + c ≥ a`. Is there
   a compact `E ⊂ ℝ²` with `dim_A E = a`, with shadows of dimension at most `b` and `c` in
   two directions, and with `dim_A π_θ E = a` in every other direction? Theorem 9 does not
   forbid it. The first case is `a = 1/2`, `b = c = 1/4`. Products of two self-similar Cantor
   sets do not give such a set in the cases that we can decide. (i) If the ratios of the two
   sets are multiplicatively independent, every other shadow has Assouad dimension 1
   (Anttila and Fraser, arXiv:2610.26119, Theorem 2.1). (ii) If the ratios are equal, the
   shadow with slope `t` is the self-similar set `A + tB`. A self-similar set on the line
   without the weak separation property has Assouad dimension 1 (Fraser, Henderson, Olson
   and Robinson, arXiv:1404.1016, Advances in Mathematics 273 (2015)). We expect that every
   such product has slopes without this property. We have a sketch of a proof (the slopes
   with exact overlaps, and Baire's theorem); it is not written out. We know nothing for
   products that are not self-similar.
2. **Four directions.** Three directions can be moved to the forms `x`, `y`, `x + y`. A fourth
   direction is then `x + ty`, and `t` (a cross-ratio) cannot be changed. For which `t` are
   there sets of dimension `2b` with four shadows of dimension close to `b`? For rational `t`
   the sets of Lemma P work, with `q` large for the given `t`. Part V, written later on the
   same day, answers this for every algebraic `t` (Theorem 14) and for almost every `t`
   (Proposition 15); what is open is in section V.7.
3. **All profiles.** A complete description of the profiles of sets of a given dimension
   `a > 0` may need conditions on every finite set of directions. Theorem 9 is the first
   one that involves more than two. For finitely many special directions with algebraic
   cross-ratios it is the only one (Theorem 14).
4. **An explicit rate.** The proof of Theorem 9 gives `φ(θ) − c ≥ δ/2`, where `δ` is the
   number of Theorem H for parameters that depend on `b`, `c` and one covering constant of
   the larger shadow. This number is not explicit. Find an explicit bound, or the best one.
   The sets of Lemma P show that the gain can be as small as a constant times `1/log q`
   while that covering constant grows like a power of `q`.

### IV.8 Scope of the review of 15 November

The classification and crossing modules were rebuilt in a fresh directory on linuxbox,
using the installed Mathlib dependencies and no previously built project modules. Exact
source hashes accompany the build. The new coordinate obstruction was then compiled
against those rebuilt dependencies. All printed theorem dependencies are the standard
axioms `propext`, `Classical.choice`, `Quot.sound`. The four exact certificate/model
programs reproduce their archived results, and the 193 JavaScript unit tests pass.
The solver regression reproduces the old interval-wide-tolerance failure on
`e^{2000t} − 5e^{1000t} + 6`: the old test returns a false root at 0, while the current
test finds `log(2)/1000` and `log(3)/1000` to over 70 decimal places. The full solver
validation suite passes. This remains a numerical solver; exact certificates carry
the rigorous transition claims.
The six browser suites for the deeper note, research guide, two preceding notes,
open-problems page and overview pass; the exported PDF includes the new results.

Two earlier project agents reviewed different portions of the written arguments. These
were internal checks, not outside peer review. No competing classification or general
carpet bound was found in the targeted literature search; citation coverage was incomplete,
so priority remains unestablished. The general carpet construction is a written existence
proof, not a family of explicit rational certificates for every map count. The published
spectrum formula and Corollary D remain external dependencies of every transition count.

---

## Part V. Local profiles and arithmetic projections

Added on 3 December 2026, after Part IV. Part I shows that the profile of a set of dimension
zero can be any function with `G_δ` upper level sets. Part IV shows that a set of positive
dimension `a` has further conditions. This part gives one reason for both facts. The profile
has a local part and a part that is not local. The local part obeys every inequality of
additive combinatorics for the projections of finite sets of points of the lattice `ℤ²`, and no
other inequality of that form. The part that is not local has no upper limit: it can raise
the profile to any function with `G_δ` upper level sets above it, and the dimension and the
local profile stay the same.

### V.1 The local profile

In this part `ℓ` is a linear form on the plane, `ℓ(x, y) = αx + βy` with `(α, β) ≠ (0, 0)`. It is
a positive multiple of an orthogonal projection, so `dim_A ℓ(F) = φ_F(θ)` for the direction `θ`
of `ℓ`. `N_r(X)` is the least number of sets of diameter at most `r` that cover `X`. (Part I
counts balls of radius `r`; the two numbers differ by bounded factors.)

**Definition.** Let `F ⊂ ℝ²` be bounded and non-empty. The *local profile* of `F` at `ℓ` is

`ψ_F(ℓ) = inf{ s ≥ 0 : there is C with N_r(ℓ(F ∩ B(x, R))) ≤ C (R/r)^s for all x ∈ F, 0 < r < R }`.

The profile `φ_F` counts the part of the shadow `ℓ(F)` in an interval of length `R`. That part
is the shadow of a strip of width `R`, and the strip goes through the whole set. The local
profile counts the shadow of the part of `F` in one ball of radius `R`.

> **Proposition 11 (first properties).** Let `F` be bounded and non-empty, `a = dim_A F`.
>
> 1. `ψ_F(ℓ) ≤ φ_F(ℓ)` and `ψ_F(ℓ) ≤ min{a, 1}` for every `ℓ`.
> 2. `a ≤ ψ_F(ℓ) + ψ_F(ℓ')` for any two forms that are not proportional.
> 3. `ψ_F(ℓ)` is at least the upper box dimension of `ℓ(F)`.
> 4. `ψ_{L(F)}(ℓ ∘ L^{−1}) = ψ_F(ℓ)` for every linear bijection `L` of the plane.
> 5. For the union of finitely many sets, `ψ` is the maximum of their local profiles.

*Proof.* 1. `ℓ(F ∩ B(x, R))` lies in `ℓ(F) ∩ B(ℓ(x), |ℓ| R)`, and `ℓ` is Lipschitz, so a cover of
`F ∩ B(x, R)` by `N` sets of diameter `r` gives a cover of its shadow by `N` sets of diameter
`|ℓ| r`. 2. This is the proof of Proposition 5 for the set `E = F ∩ B(x, R)`: the map
`z ↦ (ℓ(z), ℓ'(z))` is bi-Lipschitz, and `E` lies in the product of its two shadows. 3. Take
`x ∈ F` and `R` larger than the diameter of `F`; then `F ∩ B(x, R) = F`. 4. `L` maps balls to
sets that contain and lie in balls of comparable radius. 5. A ball with centre in the union
meets each of the sets in a subset of a ball of twice the radius with centre in that set. ∎

So the two-projection bound is a statement about the local profile. The local profile can be
much smaller than the profile. For the set `F_0` of Theorem 1 we have `dim_A F_0 = 0`, hence
`ψ_{F_0} = 0` everywhere, and `φ_{F_0}` is any function with values in `[0,1]` and `G_δ` upper level sets.

The realizations in Part IV have the form `E ∪ F_0`. So the following holds: if `φ_E ≤ φ`
for a set `E` of dimension `a` and a function `φ ≤ 1` with `G_δ` upper level sets, then `φ` is
the profile of the set `E ∪ F_0` of dimension `a`, and by Proposition 11, item 5, this set has
the local profile of `E`. The set of profiles at dimension `a` is closed upwards. The question at a given dimension is thus: how small can the shadows of a set
of dimension `a` be, in several directions at the same time?

### V.2 A dictionary between finite sets and local profiles

> **Lemma Q (digit sets of real numbers).** Let `γ > 0` and `L > 0`. Let `Δ_1, Δ_2, …` be
> finite non-empty sets of real numbers from a finite list; each has diameter at most `L`, and
> two different elements of one set are at least `γ` apart. Let `ρ_1, ρ_2, …` be numbers from a
> finite list in `(0, ρ*]`, where `ρ* < 1` and `τ = ρ* L/(1 − ρ*) ≤ γ/4`. Put `π_0 = 1`, `π_k = ρ_1 ⋯ ρ_k` and
>
> `M = {Σ_{k≥1} x_k π_k : x_k ∈ Δ_k}`.
>
> Then for every interval `I` of length `R` and every `0 < r ≤ R`,
>
> `N_r(M ∩ I) ≤ 2 Π_{k_1 < k ≤ k_2} |Δ_k|`,
>
> where `k_1` is the largest `k ≥ 0` with `γπ_k/2 ≥ R` (and `k_1 = 0` if there is none), and
> `k_2` is the least `k ≥ 0` with `γπ_k/4 ≤ r`; an empty product is 1. Moreover the points `Σ_{k ≤ K} x_k π_k` of level `K`
> are pairwise at least `3γπ_K/4` apart, and `π_{k_1}/π_{k_2} ≤ 4 ρ_min^{−2} R/r` when
> `k_1 < k_2`, where `ρ_min` is the least ratio of the list.

*Proof.* The sums `Σ_{k>K} x_k π_k` lie in a set of diameter at most
`π_K Σ_{j≥1} ρ*^j L = π_K τ ≤ γπ_K/4`. So `M` is the union of the *pieces* of level `K`: the
points of `M` with given digits `x_1, …, x_K`. A piece has diameter at most `γπ_K/4`. If two
points of level `K` first differ at the digit `i_0`, their distance is at least
`γπ_{i_0} − π_{i_0} τ ≥ 3γπ_K/4`, and the two pieces are at least `γπ_K/2` apart. An interval of
length at most `γπ_{k_1}/2` meets at most two pieces of level `k_1`; if `R > γ/2`, there is only
one piece of level 0. Each piece of level `k_1` is the union of `Π_{k_1<k≤k_2} |Δ_k|` pieces of
level `k_2`, of diameter at most `γπ_{k_2}/4 ≤ r`. For the last statement, `γπ_{k_1+1}/2 < R`
(or `k_1 = 0` and `γ/2 < R`) and `γπ_{k_2−1}/4 > r`. ∎

With one digit set `Δ` and one ratio `ρ`, Lemma Q gives a self-similar set `M` with
`dim_A M ≤ log|Δ|/log(1/ρ)`. The pieces of level `K` are `|Δ|^K` sets at least `γρ^K/2` apart,
so its upper box dimension is at least this number. So its upper box dimension and its
Assouad dimension are equal to `log|Δ|/log(1/ρ)`.

Now let `ℓ_0, ℓ_1, …, ℓ_k` be linear forms with integer coefficients. Let `Λ` be a function on
`[0, ∞)^k` with values in `[0, ∞)` that is continuous, does not decrease in each variable, and
has `Λ(λu) = λΛ(u)` for `λ ≥ 0`. Examples: `Λ(u) = Σ λ_i u_i` with `λ_i ≥ 0`, and
`Λ(u) = λ max_i u_i`.

> **Theorem 12 (dictionary).** The following two statements are equivalent.
>
> 1. There is `C` such that for every finite non-empty `G ⊂ ℤ²`,
>    `log|ℓ_0(G)| ≤ C + Λ(log|ℓ_1(G)|, …, log|ℓ_k(G)|)`.
> 2. For every bounded non-empty `F ⊂ ℝ²`, `ψ_F(ℓ_0) ≤ Λ(ψ_F(ℓ_1), …, ψ_F(ℓ_k))`.
>
> If they hold, statement 1 holds with `C = 0`.

*Proof.* 1 ⇒ 2. Let `s_i > ψ_F(ℓ_i)` and let `C_i` be constants for these exponents. Let `κ` be
the largest of the numbers `|α_i| + |β_i|`, where `ℓ_i(x, y) = α_i x + β_i y`. Fix `x ∈ F` and
`0 < r < R`, and put `E = F ∩ B(x, R)`. Let `G` be the set of `g ∈ ℤ²` such that the square
`rg + [0, r)²` meets `E`. For `g ∈ G` choose a point `e` of `E` in this square; then
`|ℓ_i(e) − r ℓ_i(g)| ≤ κr`. So `r ℓ_i(G)` lies within `κr` of `ℓ_i(E)`, and `ℓ_0(E)` lies within
`κr` of `r ℓ_0(G)`. The numbers `r ℓ_i(g)` are multiples of `r`. Hence

`|ℓ_i(G)| ≤ (2κ + 2) N_r(ℓ_i(E)) ≤ (2κ + 2) C_i (R/r)^{s_i}`, `N_r(ℓ_0(E)) ≤ (2κ + 1) |ℓ_0(G)|`.

Let `η > 0` and `T = log(R/r)`. If `T ≥ T_0 = max_i log((2κ + 2) C_i)/η`, then
`log|ℓ_i(G)| ≤ (s_i + η) T`, and statement 1 gives

`log N_r(ℓ_0(E)) ≤ log(2κ + 1) + C + T Λ(s_1 + η, …, s_k + η)`.

If `T < T_0`, then `N_r(ℓ_0(E)) ≤ 2κ e^{T_0} + 1`. So `ψ_F(ℓ_0) ≤ Λ(s_1 + η, …, s_k + η)`. Let
`η → 0` and `s_i → ψ_F(ℓ_i)`; `Λ` is continuous.

2 ⇒ 1, with `C = 0`. Let `G ⊂ ℤ²` be finite and non-empty. Let `W` be the largest diameter of
the sets `ℓ_i(G)`, let `0 < ρ ≤ 1/(4W + 5)`, and

`F_G = {Σ_{j≥1} ρ^j g_j : g_j ∈ G}`.

Then `ℓ_i(F_G) = {Σ ρ^j d_j : d_j ∈ ℓ_i(G)}`. The digits are integers, so Lemma Q applies with
`γ = 1`, `L = max{W, 1}`, and `τ = ρL/(1 − ρ) ≤ 1/4`. By the remark after Lemma Q,

`φ_{F_G}(ℓ_i) = log|ℓ_i(G)| / log(1/ρ)`, and the upper box dimension of `ℓ_i(F_G)` is the same.

By Proposition 11, `ψ_{F_G}(ℓ_i)` lies between these two numbers, so it is equal to them. Now
statement 2 for `F_G`, multiplied by `log(1/ρ)`, is statement 1 for `G` with `C = 0`. ∎

So for the sets `F_G` the profile and the local profile agree in the directions `ℓ_i`, and they
are the logarithms of the numbers `|ℓ_i(G)|` up to one common factor. By Proposition 11, item 4,
statement 2 for the forms `ℓ_i ∘ L`, with a linear bijection `L`, is the same as statement 2
for the forms `ℓ_i`. So the theorem is a statement about every finite set of directions that a
linear bijection moves to directions with rational slopes.

### V.3 Sums and differences

In this section `x`, `y`, `x + y`, … stand for the forms `(x, y) ↦ x`, `(x, y) ↦ y`,
`(x, y) ↦ x + y`, ….

> **Corollary 13 (four directions).** For every bounded non-empty `F ⊂ ℝ²`,
>
> 1. `ψ_F(x − y) ≤ (11/6) max{ψ_F(x), ψ_F(y), ψ_F(x + y)}`,
> 2. `ψ_F(x − y) ≤ (7/4) max{ψ_F(x), ψ_F(y), ψ_F(x + y), ψ_F(x + 2y)}`.
>
> Neither inequality holds for the profile `φ_F` in place of `ψ_F`.

*Proof.* Theorem 1.1 of Katz and Tao (arXiv:math/9906097; Mathematical Research Letters 6
(1999), 625–630) says: let `A`, `B` be finite subsets of an abelian group with at most `N`
elements each, and let `G ⊂ A × B` be such that the set of the sums `a + b`, `(a, b) ∈ G`, has at
most `N` elements. Then the set of the differences `a − b`, `(a, b) ∈ G`, has at most `N^{11/6}`
elements. If the set of the numbers `a + 2b`, `(a, b) ∈ G`, also has at most `N` elements, the
bound is `N^{7/4}`. For a finite `G ⊂ ℤ²` take for `A` and `B` the two coordinate shadows of `G`
and for `N` the largest of the three (or four) numbers. This is statement 1 of Theorem 12
with `Λ(u) = (11/6) max u_i` (or `(7/4) max u_i`) and `C = 0`. For the last sentence, Theorem 1
gives a set whose profile is `1/10` at the forms `x`, `y`, `x + y`, `x + 2y` and 1 in every other
direction. ∎

**How good is the constant.** Let `G` be the set of the six pairs of different elements of
`{0, 1, 3}`. Its two coordinate shadows are `{0, 1, 3}`, its sums are `{1, 3, 4}`, and its six
differences are different. Katz and Tao use this set, digit by digit, in the introduction of
their paper; they call it a variant of an example of Ruzsa. For
`ρ ≤ 1/29` the set `F_G` of the proof of Theorem 12 has three shadows of dimension
`log 3/log(1/ρ)` and the fourth shadow, in the direction `x − y`, of dimension
`log 6/log(1/ρ)`. So `11/6` cannot be replaced by a number below `log 6/log 3 = 1.6309…`. The
program `arithmetic_shadows.py` finds this value as the largest one for subsets of
`{0, …, 3}²`. Lemm (arXiv:1404.3745; Proceedings of the AMS 143 (2015), Theorem 2.1) gives
finite sets, found with a computer, that give more than `1.77898`. So the best constant `λ`
in item 1 lies between `1.77898` and `11/6 = 1.8333…`. A preprint of November 2026
(arXiv:2611.19594) claims an upper bound near `1.8263` from a computer search; we did not
check it. For a fourth form `x + sy` with a rational slope `s = a/b` other than 0 and 1, in
place of `x − y`, Tao (arXiv:2511.15135, Theorem 1.3) proves the following for the version of
these inequalities with entropies: the best constant lies between `2 − c_2/D` and `2 − c_1/D`,
where `D` is of the order of `log(2 + |a| + |b|)` and `c_1, c_2 > 0` are absolute constants.

**The arithmetic Kakeya conjecture.** Write `π_r(x, y) = x + ry` and `π_∞(x, y) = y`. The
conjecture of Katz and Tao, in the form of Green and Ruzsa (arXiv:1712.02108, Conjecture 3;
Periodica Mathematica Hungarica 78 (2019)), is: for every `ε > 0` there are
`r_1, …, r_k ∈ ℚ ∪ {∞}`, none equal to `−1`, such that `|π_{−1}(G)| ≤ max_i |π_{r_i}(G)|^{1+ε}` for
all finite `G ⊂ ℤ²`. It is known to imply that a Besicovitch set in `ℝ^n` has upper box
dimension `n`, for every `n` (abstract of the same paper). By Theorem 12 it is equivalent to the following statement about sets in the plane:

> for every `ε > 0` there are `r_1, …, r_k ∈ ℚ ∪ {∞}`, none equal to `−1`, such that
> `ψ_F(π_{−1}) ≤ (1 + ε) max_i ψ_F(π_{r_i})` for every bounded non-empty `F ⊂ ℝ²`.

Green and Ruzsa prove five equivalent forms of the conjecture; none of them uses dimensions
of sets in the plane.

**What Theorem 12 does not give.** Theorem 12 is about inequalities, which are closed
conditions. The lattice squares `{0, …, L − 1}²` have `L²` points and three shadows with
`L`, `L` and `2L − 1` points. So no inequality of the kind of Theorem 12 forbids three shadows
of dimension `a/2` for a set of dimension `a`. Theorem 16 below forbids it. It is a
statement about the boundary: the factor `2 − 1/L` does not go away, and `L` cannot grow in one
set, because long arithmetic progressions give shadows of dimension 1.

*Earlier work.* A search of the literature on 3 December 2026 found no definition of the
local profile, no statement of Theorem 12, and no paper that connects the Assouad dimension
with the sums and differences of Katz and Tao. This does not establish priority. The nearest
statements that we found are these.

- The local step is in earlier proofs. Fraser and Orponen (arXiv:1509.01128) bound the
  shadow of the part of `F` in a ball. The proof of Theorem 2.5 of Fraser (arXiv:2605.20412)
  shows an inequality for `N_r(P_i(B(x, R) ∩ X))`; for two projections of a planar set this is
  item 2 of Proposition 11.
- Cowen-Breen and co-authors (arXiv:2011.07056) state forms of the arithmetic Kakeya
  conjecture with the box and packing dimensions of sets that contain arithmetic
  progressions. These forms have no projections.
- The digit sets of sections V.4 and V.5 are the sets of Konyagin and Łaba (Israel Journal
  of Mathematics 152 (2006)) for sums of dilates of finite sets. Conlon and Lim
  (arXiv:2212.10128, Theorem 1.1) prove `|A + λA| ≥ e^{c √log|A|} |A|` for every finite
  `A ⊂ ℝ` and transcendental `λ`, and these sets show that this is sharp.

### V.4 Any finite number of special directions with algebraic cross-ratios

Theorem 10 is the exact answer for three special directions. Lattice points give the same
answer for every finite set of directions with rational slopes, and the points of a lattice in
a number field give it for algebraic slopes.

> **Lemma R (a product with several small sums).** Let `K ⊂ ℝ` be a field of finite degree `n`
> over `ℚ`, and let `s_1, …, s_m` be elements of `K` different from 0. Let `0 < b ≤ c < 1` and
> `ε > 0`. There are compact sets `A, B ⊂ ℝ` with
>
> `dim_A A ≤ b`, `dim_A B ≤ c`, `dim_A(A × B) = b + c`, `dim_A(A + s_j B) ≤ c + ε` for every `j`.

*Proof.* Choose a basis `ω_1, …, ω_n` of `K` over `ℚ`. For an integer `H ≥ 1` let `Z_H` be the
set of the sums `Σ e_i ω_i` with integers `|e_i| ≤ H`. We use three facts, with constants that
depend only on `K`, the basis and the `s_j`.

(a) There are integers `C_1 ≥ c_0 ≥ 1` with `Z_H + s_j Z_H ⊂ (1/c_0) Z_{C_1 H}` for all `j` and `H`.
Indeed `s_j ω_i` is a combination of the basis with rational coefficients; let `c_0` be a
common denominator of all these coefficients.

(b) There is `c_3 > 0` such that every `β ≠ 0` in `(1/c_0) Z_H` has `|β| ≥ c_3 H^{−(n−1)}`.
Indeed let `N_0 ≥ 1` be an integer such that all `N_0 ω_i` are algebraic integers. Then
`N_0 c_0 β` is an algebraic integer of `K` different from 0, so the absolute value of its norm
is at least 1. The norm is the product of the `n` numbers `σ(N_0 c_0 β)`, where `σ` runs over
the embeddings of `K` in `ℂ`, and one of them is the identity. Each factor has absolute value
at most `C_4 H`, with `C_4 = N_0 n max_{σ,i} |σ(ω_i)|`. So `|N_0 c_0 β| ≥ (C_4 H)^{−(n−1)}`.

(c) Every element of `(1/c_0) Z_H` has absolute value at most `C_5 H`.

Put `a = b + c` and `t = b/c ∈ (0, 1]`. For an integer `M ≥ 2` let `q = (2M + 1)^n = |Z_M|`,
`p = ⌊q^t⌋`, and consider the two types `(p, q)` and `(p + 1, q)`. A type `(p', q)` has the
ratio `ρ = (p'q)^{−1/a}`, a digit set `Δ^A` of `p'` elements of `Z_{2M}` (possible, because
`p + 1 ≤ q + 1 ≤ |Z_{2M}|`), the digit set `Δ^B = Z_M`, and the exponents

`u = log p'/log(1/ρ)`, `v = log q/log(1/ρ) = a − u`, `w = log((4 C_1 M + 1)^n)/log(1/ρ)`.

As in the proof of Lemma P, the first type has `u_1 ≤ b` and the second has `u_2 > b`, and as
`M → ∞` both `u → b`, both `v → c`, and `w → c`, because `(4C_1M + 1)^n ≤ (2C_1)^n q`.
By (a), `Δ^A + s_j Δ^B ⊂ Z_{2M} + s_j Z_{2M} ⊂ (1/c_0) Z_{2C_1M}`, a set of at most
`(4C_1M + 1)^n` elements. The differences of two elements of one of the sets `Δ^A`, `Δ^B`,
`Δ^A + s_jΔ^B` lie in `(1/c_0) Z_{4C_1M}`. By (b) and (c), these sets have gaps at least
`γ = c_3 (4C_1M)^{−(n−1)}` and diameters at most `L = 8 C_5 C_1 M`. The ratios are at most
`ρ* = (pq)^{−1/a} ≤ 2^{1/a} q^{−1/c} ≤ 2^{1/a} M^{−n/c}`, because `p ≥ q^t/2` and `1 + t = a/c`.
Since `c < 1`, the number `ρ* L/(1 − ρ*)` is at most a constant times `M^{1 − n/c}`, which is
less than `γ/4` for large `M`. Fix `M` so large that this holds, and that `w_1, w_2 ≤ c + ε`.

Choose the types of the levels `k = 1, 2, …` as in the proof of Lemma P, so that every sum of
the numbers `g = (u − b) log(1/ρ)` over consecutive levels is at most `G` in absolute value.
Let `A`, `B` be the sets of Lemma Q for the digit sets `Δ^A_k` and `Δ^B_k = Z_M` of the levels.
Then `A + s_j B` is the set of Lemma Q for the digit sets `Δ^A_k + s_j Z_M`: each sequence of
such digits comes from a pair of sequences. Lemma Q, for the three kinds of digit sets, and
the three estimates of the proof of Lemma P give

`dim_A A ≤ b`, `dim_A B ≤ c`, `dim_A(A + s_j B) ≤ c + ε`.

So `dim_A(A × B) ≤ b + c`. For the other direction take levels `k_1 < k_2`. The product of two
pieces of level `k_1` lies in a ball of radius `γπ_{k_1}`. It contains
`Π_{k_1<k≤k_2} p_k q = (π_{k_1}/π_{k_2})^a` products of pieces of level `k_2`, and these are
pairwise at least `γπ_{k_2}/2` apart. So `N_r ≥ (R/(4r))^a` for `R = γπ_{k_1}` and
`r = γπ_{k_2}/4`. ∎

> **Theorem 14 (finitely many special directions).** Let `0 < a < 2` and `k ≥ 3`. Let
> `φ : T → [0,1]` take the value 1 outside `k` directions, where its values are
> `0 < v_1 ≤ v_2 ≤ … ≤ v_k`. Suppose that the cross-ratio of every four of these directions is
> an algebraic number. Then `φ` has a compact realization of dimension `a` if and only if
>
> 1. `v_1 + v_2 ≥ a`, and
> 2. if `v_1 + v_2 = a` and `v_2 < 1`, then `v_3 > v_2`.

The hypothesis says that a linear bijection of the plane moves the special directions to
directions with algebraic slopes. Three directions have no cross-ratio, so this theorem
contains Theorem 10.
The two conditions are those of Theorem 10 for the three smallest values: for these
directions, the pair bound and Theorem 9 are the only conditions.

*Proof.* Necessity is Proposition 5 and Theorem 9. For sufficiency it is enough to find a
compact `E` with `dim_A E = a` whose shadows in the special directions are at most `v_i`; then
`E ∪ F_0` realizes `φ` (section V.1). Let `ℓ_i` be the forms of the special directions, in
the order of the values. For `i ≥ 3` write `ℓ_i = α_i ℓ_1 + β_i ℓ_2`; then `α_i, β_i ≠ 0`. The
map `z ↦ (ℓ_1(z), ℓ_2(z))` is a linear bijection, and the shadows of the preimage `E` of a
product `A × B` are `A`, `B` and `α_i(A + s_i B)` with `s_i = β_i/α_i`. The numbers `s_i/s_3` are
cross-ratios of the special directions, so they are algebraic. Write `B = (1/s_3) B'`. Then
the shadows are scaled copies of `A`, `B'` and `A + s'_i B'` with `s'_i = s_i/s_3` in the field
`K = ℚ(s'_4, …, s'_k) ⊂ ℝ`, which has finite degree. In each case below we choose `A` and `B'`;
they are called `A` and `B` there.

*Case `v_2 = 1`.* Then `v_i = 1` for `i ≥ 2` and `v_1 ≥ a − 1`. Take `A = C_u` with
`u = max{a − 1, 0}` and `B = C_{a−u}`.

*Case `v_2 < 1` and `v_1 + v_2 = a`.* By condition 2, `v_3 > v_2`. Lemma R with `b = v_1`,
`c = v_2`, `ε = v_3 − v_2` gives `A` and `B`.

*Case `v_2 < 1` and `v_1 + v_2 > a`.* Take `b'` in the open interval from `max{0, a − v_2}` to
`min{v_1, a}`, and `c' = a − b'`. Then `0 < b' < v_1`, `0 < c' < v_2`. Lemma R for the pair
`b', c'` and `ε = v_2 − max{b', c'}` gives `A` and `B`. If `b' > c'`, use the lemma with the
roles of the two sets exchanged and the numbers `1/s'_i`, which are also in `K`. ∎

The numerical test `arithmetic_shadows.py` counts the digit sets for `√2`, the golden ratio,
`1/√2` and the cube root of 2. In each case the two ratios `log|D + D|/log|D|` and
`log|D + tD|/log|D|` decrease to 1, and the largest dimension with separation increases, as
the proof says.

### V.5 A transcendental cross-ratio and the uniform exponent

Let four special directions have a transcendental cross-ratio `t`. Then Lemma R is not
available. The digits `a_0 + a_1 t + … + a_{d−1} t^{d−1}`, `0 ≤ a_i < M`, take its place. The
differences of two elements of the digit sets are the values `P(t)` of polynomials `P ≠ 0`
with integer coefficients, of degree at most `d` and with coefficients at most `4M` in
absolute value. How small such values are is a question of Diophantine approximation.

For a real number `t` and an integer `d ≥ 1`, the *uniform exponent* `ŵ_d(t)` is the supremum
of the numbers `w` such that for every large `H` there is a polynomial `P` with integer
coefficients, of degree at most `d` and with coefficients at most `H` in absolute value, with
`0 < |P(t)| ≤ H^{−w}` (Bugeaud and Laurent, arXiv:math/0406064, Definition 1.1; Annales de
l'Institut Fourier 55 (2005)).

> **Proposition 15 (one transcendental cross-ratio).** Let `0 < a < 2`. Let `φ : T → [0,1]`
> take the value 1 outside four directions with a transcendental cross-ratio `t`, where its
> values are `0 < v_1 ≤ v_2 ≤ v_3 ≤ v_4`. Put `c* = max{a/2, a − v_1}` and suppose
>
> (D) `c* < d/(ŵ_d(t) + 1)` for infinitely many `d`.
>
> Then `φ` has a compact realization of dimension `a` if and only if the two conditions of
> Theorem 14 hold.

*Proof.* Only sufficiency is new, and only the two cases with `v_2 < 1`. In both cases the
proof of Theorem 14 needs sets `A`, `B` as in Lemma R for the two numbers `s = 1` and `s = t`,
for a pair `b ≤ c` with `b + c = a` and some `ε > 0`; here `t` is the cross-ratio for the order
of the directions in that proof. We choose the pair, `ε` and a degree `d` with

(8) `d > 2c/ε` and `c < d/(ŵ_d(t) + 1)`.

In the case `v_1 + v_2 = a`: `b = v_1`, `c = v_2 = c*` and `ε = v_3 − v_2`; condition (D) gives `d`.
In the case `v_1 + v_2 > a` and `v_1 > a/2`: `b = c = a/2 = c*` and `ε = v_2 − a/2`; condition (D)
gives `d`. In the case `v_1 + v_2 > a` and `v_1 ≤ a/2`: here `c* = a − v_1 < v_2`. Put
`ε_0 = (v_2 − c*)/2`, take `d > 2/ε_0` from condition (D), then `c` with
`c* < c < min{c* + ε_0, d/(ŵ_d(t) + 1)}`, and `b = a − c < v_1`, `ε = v_2 − c > ε_0`.

Choose `w` with `ŵ_d(t) < w < d/c − 1`. By the definition of `ŵ_d(t)` there are arbitrarily
large integers `M` such that every polynomial `P ≠ 0` of degree at most `d` with integer
coefficients of absolute value at most `4M` has `|P(t)| > (8M)^{−w}`; here `P(t) ≠ 0` because `t`
is transcendental. For such an `M` let `Δ^B` be the set of the `q = M^d` digits above and `Δ^A` a
set of `p'` of the digits with `0 ≤ a_i < 2M`. The digit sets `Δ^A`, `Δ^B`, `Δ^A + Δ^B` and
`Δ^A + tΔ^B` have gaps at least `γ = (8M)^{−w}`, diameters at most a constant times `M`, and at
most `(3M)^{d+1}` elements. The ratios are at most `2^{1/a} M^{−d/c}`. Since `w < d/c − 1`, the
condition of Lemma Q holds for large `M`. The exponent of the sums is at most
`v (d + 1) log(3M)/(d log M)`, which tends to `c (d + 1)/d < c + ε/2` as `M → ∞`. The rest is
the proof of Lemma R (the letter `t` of that proof is the number `b/c`). The cross-ratio of
four directions has six values, `t`, `1/t`, `1 − t` and so on, for the different orders of the
directions. They have the same numbers `ŵ_d`: the
substitution turns a polynomial of degree at most `d` into another one (after multiplication
by `t^d` or `(1 − t)^d`), and its coefficients grow by a factor of at most `2^d`. So condition
(D) does not depend on the order. ∎

**When condition (D) holds.** We take three facts from the literature; the statements are in
Bugeaud and Laurent (Theorems 2.3 and 2.5) and in Poëls (arXiv:2405.07219).

1. `ŵ_d(t) = d` for almost every `t` and every `d` (Bugeaud, Journal of Number Theory 84
   (2000)). In the two cases with `v_2 < 1` we have `c* < 1`. So for almost every `t`
   condition (D) holds, and the answer for four directions is the same as for algebraic
   cross-ratios.
2. `ŵ_d(t) ≤ 2d − 1` for every transcendental `t` (Davenport and Schmidt, Acta Arithmetica 15
   (1969)), and `ŵ_d(t) ≤ 2d − 2` for `d ≥ 4` (Poëls, Theorem 1.1). So condition (D) holds for
   every transcendental `t` when `c* ≤ 1/2`.
3. For `d ≥ 3` it is an open question whether any transcendental `t` has `ŵ_d(t) > d` (Poëls,
   2024). For `d = 2` there are such numbers (Roy, Proceedings of the London Mathematical
   Society 88 (2004)). If every transcendental `t` has `ŵ_d(t) = d` for infinitely many `d`,
   then Proposition 15 holds without condition (D).

The program `arithmetic_shadows.py` counts these digit sets for `π` and `e` and `d = 2, 3, 4`.
The ratio `log|D + tD|/log|D|` is close to `(d + 1)/d`, and the largest dimension with
separation is near `1/2` for the small `M` of the test.

### V.6 Theorem 9 is a statement about the local profile

> **Theorem 16 (three shadows, local form).** Let `F ⊂ ℝ²` be bounded and non-empty with
> `a = dim_A F`. Let `ℓ_1`, `ℓ_2` be forms that are not proportional, with
> `ψ_F(ℓ_1) + ψ_F(ℓ_2) = a`. Put `b = ψ_F(ℓ_1)`, `c = ψ_F(ℓ_2)` and suppose `0 < b ≤ c < 1`. Then
> `ψ_F(ℓ) > c` for every form `ℓ` that is not proportional to `ℓ_1` or `ℓ_2`.

Theorem 9 follows from Theorem 16. If `φ_F(ℓ_1) + φ_F(ℓ_2) = a`, then by Proposition 11
`a ≤ ψ_F(ℓ_1) + ψ_F(ℓ_2) ≤ φ_F(ℓ_1) + φ_F(ℓ_2) = a`, so the profile and the local profile agree
at `ℓ_1` and `ℓ_2`, and `φ_F(ℓ) ≥ ψ_F(ℓ) > c`.

*Proof.* We go through the proof of Theorem 9 and say what changes. Step 0 is the same, by
Proposition 11, item 4. In
Step 1 the statement (∗) is replaced by a statement about squares:

(∗∗) for each `η > 0` there is `C_η` such that, if `Q` is a square with sides parallel to the
axes and its side is cut into `2^m` equal parts, then at most `C_η 2^{(b+η)m}` of the columns
of `Q` meet `F ∩ Q`, and at most `C_η 2^{(c+η)m}` of the rows.

Indeed if `z ∈ F ∩ Q` and `σ` is the side of `Q`, then `F ∩ Q ⊂ F ∩ B(z, 2σ)`, and the definition
of `ψ_F` gives a cover of the first shadow of this set by a constant times `2^{(b+η)m}` sets
of diameter `σ 2^{−m}`; each of them meets at most two of the parts.

Step 2 is the same. In Step 3, the variable `x_N` takes only values whose column of `Q_0`
meets `F ∩ Q_0`, and `ϑ_Q^x` is carried by the columns of `Q` that meet `F ∩ Q`. So (∗∗) gives
the same bounds, and Steps 3 and 4 are the same. Step 6 counts points of the shadow of
`F ∩ Q` in the third direction, so it gives a lower bound for `ψ_F(ℓ)`.

Only Step 5 uses more than (∗∗): a component of `μ` is the second marginal of `ϑ` on a strip
of `Q`, and (∗∗) is a statement about squares. We use Theorem H as it is stated, with a set
of components of probability more than `1 − ε_H`. The parameters are fixed in this order:
`η_0 = (1 − c)/2`, `ε_H = min{(1 − c)/4, b/4}`, an integer `m_H` with
`(log_2 C_{η_0} + 1)/m_H < (1 − c)/8`, then `δ`, `n_H` and `η` as before,
`n > max{n_H, log_2(C_η)/η, 2m_H/ε_H}`, and

`κ = min{η²/16, ε_H²/4, ((1 − c)/8)^4}`, `ε = min{η/2, κ/(20n)}`.

Let `(u, v)` have the law `ϑ` of Step 3, with `I(ϑ) < κ`. For `0 ≤ i ≤ n − m_H` let `u_i`, `v_i` be
the first `i` binary digits of `u`, `v`, and `v_{i+m}` the first `i + m_H` digits of `v`. A value
`D` of `v_i` is an interval of `D_i`, and a pair of values `(D', D)` of `(u_i, v_i)` is a square
in `Q`. Since `v_i` is a function of `v_{i+m}`,

`I(u_i ; v_{i+m} | v_i) ≤ I(u_i ; v_{i+m}) ≤ I(u ; v) < κ`.

The left side is the mean, over `D` with weight `μ(D)` and `D'` with the conditional weight
given `D`, of the divergence of `λ_{D',D}` from `λ_D`. Here `λ_D` is the law of the next `m_H`
digits of `v` given `v_i = D`, and `λ_{D',D}` is this law given `v_i = D` and `u_i = D'`. So the
set of `D` for which every `D'` has divergence more than `√κ` has weight at most `√κ`. For
every other `D` there is `D'` with divergence at most `√κ` bits. By Pinsker's inequality the
total variation distance of `λ_{D',D}` and `λ_D` is at most `κ^{1/4}`, and the coupling
argument of Step 4 gives

`H(λ_D) ≤ H(λ_{D',D}) + 1 + κ^{1/4} m_H`.

The law `λ_{D',D}` is carried by the rows of the square `D' × D` that meet `F` in this square.
By (∗∗) there are at most `C_{η_0} 2^{(c+η_0) m_H}` of them. Since `H(μ^D, D_{m_H}) = H(λ_D)`,

`H_{m_H}(μ^D) ≤ c + η_0 + (log_2 C_{η_0} + 1)/m_H + κ^{1/4} < c + (1−c)/2 + (1−c)/4 ≤ 1 − ε_H`.

So at each level `i ≤ n − m_H` the components with `H_{m_H}(μ^D) ≥ 1 − ε_H` have weight at most
`√κ ≤ ε_H/2`. The levels `i > n − m_H` are a fraction of at most `m_H/(n + 1) < ε_H/2` of all
levels. Hence the set of components with `H_{m_H}(μ^D) < 1 − ε_H` has probability more than
`1 − ε_H`, and Theorem H gives `H_n(μ ∗ ν) ≥ H_n(μ) + δ` as before. ∎

The same argument shows more than the statement. It uses the bound for the two shadows only
inside squares, and it gives the third shadow of one square.

### V.7 What is open after Part V

Part VI answers the second and third questions below. The first and fourth remain open.

1. **The inequalities of the local profile.** By Theorem 12, the inequalities of the form of
   that theorem between the values of `ψ_F` at finitely many directions with rational slopes
   are the inequalities between the sizes of the projections of finite subsets of `ℤ²`. For the four
   forms `x`, `y`, `x + y`, `x − y` the best constant `λ` in
   `ψ_F(x − y) ≤ λ max{ψ_F(x), ψ_F(y), ψ_F(x + y)}` is not known; see Corollary 13. So a
   complete description of the local profiles of sets in the plane contains this known open
   problem.
2. **Transcendental cross-ratios.** Is condition (D) of Proposition 15 necessary? It can fail
   only for a transcendental `t` with `ŵ_d(t) > d` for all large `d`, and it is not known
   whether such numbers exist (section V.5). If one exists, the first open case is: four
   shadows of dimension close to `a/2` for a set of dimension `a > 1`.
3. **Infinitely many special directions.** Let `0 < a < 2`. Is there a set of dimension `a` and
   a sequence of different directions `θ_n` with `φ(θ_n) → a/2`? The sets of Lemma R give, for
   each `ε > 0`, any finite number of directions with value at most `a/2 + ε`. A self-similar
   set `A × A` with ratio `ρ` and a digit 0 gives infinitely many directions, the slopes `ρ^k`,
   with value at most `dim_A(A + A)`, because `ρ^k A ⊂ A`.
4. **All profiles at a given dimension.** By section V.1 the profiles at dimension `a` are
   closed upwards. Is the following true: a function `φ ≤ 1` with `G_δ` upper level sets is a
   profile at dimension `a` if and only if `φ ≥ φ_E` for a set `E` of dimension `a` whose
   profile is local, `φ_E = ψ_E`? The "if" part holds. Theorem 14 describes the profiles with
   finitely many special directions with algebraic cross-ratios; it does not say whether
   the sets `E` of its proof have `φ_E = ψ_E`.

## Part VI. Finite directions, a gap at half dimension, and six-map carpets

Written on 3 December 2026. Theorems 17 and 18 answer B2 and B7 in the problem list. Corollary 18a gives the local gap. Propositions 19 and 20 cover a rectangle, an unbounded sector and a ray segment of C1. Proposition 21 treats B6 at prescribed ambient dimension. These are project proofs awaiting independent mathematical review.

### VI.1 Rescaling copies of a finite alphabet

> **Lemma S.** Let `S_1, …, S_h` be nonempty finite subsets of the real line. Put `K = max_i |S_i − S_i|`, `L = max_i diam S_i`, and let `η` be the smallest nonzero absolute difference within any one alphabet. Assume some alphabet has at least two elements. For each integer `k ≥ 1` there exist `λ_1, …, λ_k ∈ [1,2]` such that, for every `i`, the map from `S_i^k` taking a tuple to `Σ_j λ_j u_j` is injective. Its image has diameter at most `2kL` and gaps greater than `η/(4hK^k)`.

*Proof.* Choose the factors independently and uniformly on `[1,2]`. For a nonzero vector `v ∈ (S_i − S_i)^k`, fix a coordinate `j` with `|v_j| ≥ η`. Conditional on all other factors, the probability of `|Σ λ_j v_j| ≤ δ` is at most `2δ/η`, by the length of an interval. At most `h K^k` vectors enter the union bound. Choosing `δ = η/(4hK^k)` gives failure probability at most one half. Summing the diameters proves the other assertion. The finitely many inequalities are strict, so rational factors in the cube also work. ∎

> **Theorem 17 (arbitrary finite directions).** For any finite list of real numbers `s_j`, any `0 < b ≤ c < 1` and any `ε > 0`, there are compact Ahlfors regular sets `A ⊂ B ⊂ ℝ` of dimensions `b,c` with `dim_A(A × B) = b+c` and `dim_A(A+s_j B) < c+ε` for every `j`. Consequently Theorem 14 holds for every finite list of directions. In B2 every real cross-ratio `t ∉ {0,1}` and every `0 < b < 1` work.

*Proof.* Let `V_n` be the rational span of all monomials in the slopes with each exponent between 0 and `n`, and write `r_n` for its dimension. With `h` slopes we have `1 ≤ r_n ≤ (n+1)^h` and `s_j V_n ⊂ V_{n+1}`. Choose `1 < g < min{1/c, 1+ε/c}`. There is an `n` with `r_{n+1}/r_n < g`, since otherwise the dimensions grow at least geometrically. Fix this `n`, bases of the two spaces, and a large integer `M`. Form `D` from the combinations of the basis of `V_n` with coefficients in `{0,…,M−1}`. Then `m = |D| = M^{r_n}` and `0 ∈ D`.

Use the alphabets `D` and all `D+s_jD` in Lemma S, writing `h'` for their number. In the fixed basis of `V_{n+1}` the coordinates of the basis of `V_n` and of its multiples by each slope are rational. Take one common denominator. Every coordinate of every alphabet difference then belongs to a grid with this denominator in an interval of length at most `CM`, for a constant independent of `M`. Thus `K ≤ (C'M)^{r_{n+1}} < m^g` for large `M`. Fix such an `M`. At this point `η > 0` is fixed, however small it may be.

Write `D_k = Σ λ_i D` with the factors given by Lemma S, and take `ρ = m^{−k/c}`. Each enlarged alphabet is the image of its original Cartesian power. In particular `|D_k| = m^k` and `D_k+s_jD_k = Σ λ_i(D+s_jD)`. For large `k` we have

`2kL ρ/(1−ρ) < η/(16h' K^k)`,

since `K m^{−1/c} < 1`. An infinite digit expansion with ratio `ρ` therefore has a tail, after its first digit, of diameter less than a quarter of the minimum first-digit gap, simultaneously for all the alphabets. Fix such a `k`. Let `B` be the compact set of expansions `Σ_{l≥1}ρ^{l−1}d_l` with digits in `D_k`. Its level-one pieces are separated. The same holds for the set `B+s_jB` with enlarged alphabet `D_k+s_jD_k`. Its dimension is `c log|D+s_jD|/log m < cg < c+ε`, using `|S| ≤ |S−S|` for any nonempty finite alphabet. For `B` the dimension is exactly `c`.

For `A` allow the full alphabet of `B` at level `l` when `⌊lb/c⌋−⌊(l−1)b/c⌋ = 1`, and allow only zero at every other level. The number of active levels in a block of length `j` differs from `jb/c` by less than one. The uniform digit measure gives every allowed level-`j` cylinder mass comparable to `ρ^{jb}`. Cylinder diameters are at most a fixed multiple of `ρ^j`. Distinct level-`j` cylinders have distance at least a fixed positive multiple of `ρ^j`, by the first differing digit and the tail bound. A ball of radius comparable to `ρ^j` meets a bounded number of such cylinders, and a ball centered on `A` contains a cylinder a bounded number of levels deeper. This gives both Ahlfors bounds. The same argument with all levels active applies to `B` and to its separated projected systems. The product measure is `(b+c)`-regular in the maximum metric, which is bi-Lipschitz equivalent to the Euclidean metric. Finally `A+s_jB ⊂ B+s_jB`.

For the profile classification order the positive specified values `v_1 ≤ v_2 ≤ …`, with value 1 elsewhere. Necessity of `v_1+v_2 ≥ a` and of `v_3 > v_2` when `v_1+v_2=a, v_2<1` is Proposition 5 and Theorem 9. In the basis of the first two forms, every additional form is a nonzero multiple of `x+s_j y`, with real nonzero `s_j`. Apply the three cases of V.4, using the construction above, with reciprocals if the two factors must be interchanged. The zero-dimensional set of V.1 then raises the profile to the prescribed values. Specified zero values are already classified in Theorem 6. Taking `b=c` and slopes `1,t` proves B2. Theorem 9 excludes exact simultaneous equality at `b`. ∎

**Finite check.** With `D={0,1}`, `t=101/100` and contraction `1/32`, the gap `1/100` of `D+tD` is smaller than the possible tail. With factors `1,4/3,13/8` and contraction `32^{−3}`, the projected alphabet has all 64 distinct digits. Its minimum gap is `7/2400` and its tail diameter is `1273/5242720`. The other two alphabets also pass. The program `amplified_digits.py` checks all three exactly and gives sufficient amplification lengths for the family `t=1+2^{−H}`. The related finite sumset literature includes Conlon and Lim, arXiv:2212.10128, and the construction of Konyagin and Łaba discussed there.

### VI.2 A uniform gap for a fixed set

> **Theorem 18 (a gap above half dimension).** If `F ⊂ ℝ²` is bounded and `0 < dim_A F = 2d < 2`, there exists `ε_F > 0` such that at most two directions have `dim_A π_θ F ≤ d+ε_F`. Consequently the answer to B7 is no.

*Proof.* If all shadows have dimension 1, any `ε_F < 1−d` works. Otherwise fix a linear form whose shadow `P` has dimension less than some `s < 1`. There is a covering constant `C` such that for every interval of length `l` and `0 < r ≤ l`, the part of `P` in that interval can be covered by at most `C(l/r)^s` intervals of radius `r`. The same constant works for every translate and nonzero scalar multiple of `P`.

Suppose the conclusion fails. For each integer `l` choose three distinct directions with dimensions at most `d+1/l`. Apply an invertible linear change so the three forms, up to scalar multiples, are `x`, `y`, `x+y`, as in Step 0 of Theorem 9. In these coordinates the fixed shadow, after multiplication by a nonzero scalar, is the image under `y+τx`, with `|τ| ≤ 1`. Divide by the coefficient of larger absolute value and exchange the two coordinates if needed. This also covers a coefficient equal to zero. The choice of coordinates may change with `l`. The constants `s,C` remain fixed.

**A bound on rows.** Normalize any occupied square by translation and common scaling to `[0,1)²`. Cut it to depth `n`. Fix one fine column (width `2^{−n}`) and one vertical dyadic interval of length `2^{−i}`. If `i+m ≤ n`, at most `C_0 2^{sm}` of its length-`r` rows are occupied in that column, where `r=2^{−i−m}` and `C_0` depends only on `C,s`. Indeed the values of `y+τx` belong to an interval of length at most `2·2^{−i}`. Each covering interval of radius `r`, pulled back in this fixed column, meets at most six rows, since the oscillation of `τx` there is at most `2^{−n} ≤ r`. Thus `C_0 = 6·2^s C` suffices. This estimate holds in every normalized square, for every `l`.

**Choose the block length first.** Set `e = min{d/4,(1−s)/4}` and choose an integer `m` with `s+(log_2 C_0)/m < 1−e`. Write `δ>0` and `n_H` for the gain and threshold of Hochman's Theorem 2.8 (Theorem H in Part IV) for `e,m`. Fix an integer `n > n_H` with `m/(n+1) < e` and `δnd/2 > 2`. All these parameters were chosen using only `d` and the fixed shadow.

**Entropy on long windows.** For the triple at index `l`, choose a square with at least `2^{(2d−1/l)N}` occupied depth-`N` cells, with `N` an arbitrarily large multiple of `n`. This is the full-window argument in Step 2 of Theorem 9, applied after the linear change, for all sufficiently large `l`. Normalize the square and assign one representative point to each occupied cell, with equal masses. Write `X_i,Y_i,S_i` for the integer dyadic addresses at depth `i` of the two coordinates and of their sum, respectively. Within `[0,1)²` the sum lies in `[0,2)`. The supports at depth `N` of each of these three addresses have size at most `C_l 2^{(d+2/l)N}` by the respective Assouad bounds. The constant may depend on the triple, but is independent of the window and of `N`. Take `N` large enough that `(log_2 C_l)/N ≤ 1/l`.

Choose `j` uniformly from `0,…,N/n−1`, and a depth-`jn` square with its probability mass. Given that square, let `w` be the joint law of the next `n` binary digits `U,V` of the two coordinates, viewed as integers from 0 to `2^n−1`. This gives a probability law `Ξ_l` on the finite-dimensional probability simplex of `w`. All entropies below are in bits. By the chain rule,

`E H_w(U,V) ≥ (2d−1/l)n`,   `E H_w(U) ≤ (d+3/l)n`,   `E H_w(V) ≤ (d+3/l)n`.

For the marginal bounds sum the conditional block entropies and drop the other coordinate from the conditioning. For the sum we have

`E H_w(U+V) ≤ (d+3/l)n + 2`.

Indeed put `a=jn`, `b=a+n` in this paragraph only. Given `(X_a,Y_a)`, the integer `S_b` is `2^n(X_a+Y_a)+U+V` plus a carry in `{0,1}`. Hence `H(U+V | X_a,Y_a) ≤ H(S_b | X_a,Y_a)+1`. The coarse address `S_a` likewise has at most two possibilities given `(X_a,Y_a)`. By adding `S_a` to the joint entropy and dropping the two coordinate addresses from the conditioning we get `H(S_b | X_a,Y_a) ≤ H(S_b | S_a)+1`. Sum over `j` and telescope. Since `H(S_N) ≤ (d+3/l)N`, this proves the estimate. The two carry bits are an absolute error per block.

**Pass to independent block laws.** Take a weakly convergent subsequence of `Ξ_l`, with limit `Ξ`, by compactness of the space of probabilities on a compact finite-dimensional simplex. The alphabet and block length are fixed. Entropy is continuous on this simplex. The three bounds for `U,V` imply that under `Ξ` the two mean marginal entropies both equal `dn`, and the mean mutual information equals zero. Its nonnegativity implies that `w` is a product law for `Ξ`-almost every block. Also `E H_w(U+V) ≤ dn+2`.

The bound on occupied rows passes to these laws. For each fine column and vertical prefix at each `i ≤ n−m`, a violation means that more than `C_0 2^{sm}` subrows have positive mass in that column. This is open on the simplex. The simultaneous allowed patterns therefore form a closed set carrying every `Ξ_l`, hence also `Ξ`. In a product block choose any column having positive marginal probability. All occupied vertical subrows of the marginal occur in that column.

For such a block put the marginal laws of `V,U` on `[0,1)` at the points `2^{−n}V,2^{−n}U`. For the first marginal every positive-mass component at every `i ≤ n−m` has normalized `m`-level entropy at most `s+(log_2 C_0)/m < 1−e`. The last `m` levels have weight less than `e`. Thus Theorem H applies whenever `H_w(U)>en`, and gives `H_w(U+V) ≥ H_w(V)+δn`. For every other product block, independence gives `H_w(U+V) ≥ H_w(U+V | U) = H_w(V)`. The first class has probability at least `(d−e)/(1−e) ≥ d/2` since `H_w(U) ≤ n` and its mean is `dn`. Consequently `E H_w(U+V) ≥ dn+δnd/2 > dn+2`. This contradicts the carry bound. ∎

The gap depends on the fixed set. Theorem 17 supplies, for every positive tolerance and every finite number of prescribed slopes, a set with that many shadows within the tolerance of half dimension. The construction changes the set when the tolerance changes. Wu's Theorem 1.15 (arXiv:2503.21923) controls the cardinality of exceptions to the larger threshold `min{1,dim_A F}`. Here the threshold is close to half dimension and the bound is two.

> **Corollary 18a (the local gap).** Theorem 18 holds with the local profile `ψ_F` in place of `φ_F`.

*Proof.* By the local pair bound and Theorem 16 at most two directions can have `ψ_F ≤ d`. Indeed if three did, the pair bound would force all three values to equal `d` and Theorem 16 would force the third to exceed `d`. If the asserted positive gap fails, there must therefore be infinitely many distinct directions with values above and tending to `d`. Pass to a sequence converging in direction to `θ_*`. Choose one direction from the sequence, different from `θ_*`, with local value below `s<1`. Let `p_0` be its unit projection form. Choose triples from successively later terms, all with local values at most `d+1/l`. Their first two directions have angle bounded away from that of `p_0` for all sufficiently large `l`.

Use the coordinates of the proof of Theorem 18. Write `v_x,v_y` for the physical vectors in the original plane representing unit steps in the new coordinates. They belong respectively to the kernels of the second and first forms in the triple. The angle bound implies `|p_0(v_i)| ≥ σ ||v_i||` for both vectors, with one `σ>0` independent of the triple. Exchange coordinates if necessary, so `β=p_0(v_y)` has larger absolute value. Then `||v_x||, ||v_y|| ≤ |β|/σ` and the normalized auxiliary form is `y+τx` with `τ=p_0(v_x)/β`.

In a square of side `R` in the new coordinates the physical part of a fine column and an `i`-level vertical interval has diameter at most `2R |β|2^{−i}/σ`. If it meets `F`, a ball centered on `F` of that radius contains it. Apply the local covering estimate for `p_0` to this ball at diameter `|β|R2^{−i−m}`. This gives at most `C(2/σ)^s 2^{sm}` covering intervals, independently of `l`. After dividing by `|β|R` each has normalized length `2^{−i−m}`. The fine-column argument in VI.2 therefore yields the same row bound with one uniform constant. In the entropy-on-long-windows step the preimage of the *whole* square of side `R` is contained in a ball centered on `F` of radius at most `R(||v_x||+||v_y||)`. For each of the three normalized forms its physical projection mesh is a fixed positive multiple of `R2^{−N}` for that triple. The local upper estimates consequently give the three depth-`N` address counts with the permitted triple-dependent constant `C_l`. For large `N` the mesh is smaller than the ball radius. The rest of the entropy proof applies verbatim. This excludes the sequence and proves the corollary. ∎

**A consequence for B3.** Fix `0<a=2d<2`, distinct directions `θ_j` and `v_j=d+(1−d)/(j+1)` for `j ≥ 1`. Prescribe `φ(θ_j)=v_j` and `φ=1` elsewhere. Its upper level sets are complements of countable sets and hence are `G_δ`. It satisfies the pair bound and Wu's countability condition. Every finite restriction is realized at ambient dimension `a` by Theorem 17 and the classification (take value 1 at the omitted directions). Theorem 18 excludes the entire profile at that same dimension. Thus consistency on every finite family does not characterize the attainable global profiles. The purely local realization question in B3 remains open. An affirmative answer would imply B1: start with a realizable profile having the two requested small upper bounds and value 1 elsewhere (Theorems 6–10 or 17). A dominated purely local core has every shadow bounded by its ambient dimension `a` by Proposition 11. Taking its union with a zero-dimensional realization of the target function having value `a` elsewhere and the two prescribed values on the axes gives B1 by the finite-union rule.

The purely local core does exist whenever there is at most one direction below `min{a,1}`. For `a≤1` place an `a`-regular Cantor set (an interval at `a=1`) on the line perpendicular to that direction, choosing any direction if there is no exception. Its other projections are scalar copies of the original set. For `1<a≤2` take the product of a unit interval in that line with an `(a−1)`-regular Cantor set on the exceptional axis (again an interval at dimension one). Every other projection contains an interval. The exceptional value `a−1` lies below the target by the pair bound. All projections of these cores have identical upper box and Assouad dimensions, so the fixed-ball lower bound and `ψ≤φ` give equality everywhere.

**Finite experiment.** The program `projection_windows.py` takes the level-six approximant of a base-four construction. The parity of the number of ones in the binary expansion of the level index determines which of two sheared square digit sets is used. It checks all projected centers and all pairs of power-of-four radii with at least three levels between them and outer radius at most the projected diameter. For `x+4^{−1}y` the largest logarithmic score is `log 53/log 64`. In units of `1/16384` its center is 5120, its outer radius is 1024 and its cover consists of 53 intervals of radius 16. The planar infinite set has dimension one, since each level has four branches with contraction one quarter and uniform separation (all digit coordinates lie between 0 and 2). The computed scores describe finite windows only.

### VI.3 A rectangle of the six-map problem

> **Proposition 19.** For every real `199/250 ≤ p ≤ 201/250` and `187/125 ≤ q ≤ 188/125`, the binary-to-ternary Gibbs variance ratio `K(t)=V_1(t)/V_2(t)` for levels `{0,1}` and `{0,p,q}` has exactly two critical points on `0 < t < ∞`. The entropy ratio `H_1/H_2` has at most two there. Any corresponding nonidentical two-map and three-map pressures meet at most four times.

*Proof.* Write `h=q−p`, `x=e^{−t}`, `u=e^{−pt}`, `v=e^{−qt}`. The variances are `V_1=x/(1+x)^2` and `V_2=(p²u+q²v+h²uv)/(1+u+v)^2`. In the logarithmic derivative of `K`, factor `u` from the ternary numerator. Multiplying by the three positive factors `1+x`, `1+u+v`, `p²+q²e^{−ht}+h²e^{−qt}` gives the exponential sum

`G(t) = Σ a (2j−1+p+l−2E) exp(−(l+E+j)t)`,

where `(l,a)` ranges over `(0,p²),(h,q²),(q,h²)`, `E` ranges over `0,p,q`, and `j` ranges over `0,1`. Combine equal linear rate forms before sorting the rates in increasing order.

For an exponential sum `G_0=G` define `G_{i+1}=G_i'+r_i G_i`, where `r_i` is its fastest remaining rate. Stop at a single exponential. If two successive values at zero have opposite signs, Rolle gives at most one more distinct positive zero for `G_i` than for `G_{i+1}`, since the latter is the weighted derivative of `exp(r_i t)G_i`. If the signs agree, the latter function initially moves away from zero and must have another derivative zero before its first positive zero. Thus when all the values at zero are nonzero, the sign variations of the chain bound the number of distinct positive zeros of `G`.

The rational interval verifier `variance_region.py` bisects the longer parameter side starting from the displayed rectangle. On each accepted closed subrectangle it checks that the rates have the certified strict order, evaluates the successive coefficients by multiplying by the positive differences of rates, and encloses the sums of coefficients at zero. In all 29 leaves the sign sequence is `--++++--------`. On each leaf the sign of `G(3/2)` is positive, while `G(0)` and the slowest coefficient are negative. The latter coefficient is `p²(p−1)`. The exponential enclosures use outward rounding and the alternating Taylor series from `certify_six.py`. Thus there are at most two zeros, and the signs at zero, at `3/2` and eventually at infinity force two. All 29 leaves together cover the original closed rectangle. Run `python scripts/research/carpets/variance_region.py --radius 1/250` to reproduce the certificate.

For the last claims put `D=H_1−KH_2`. The Gibbs identities `H_i' = −tV_i` give `D'=−K'H_2` and `(H_1/H_2)'=tV_2 D/H_2²`. As `t → ∞`, the entropies tend to zero and `KH_2=O((1+t)e^{−t})`, by the displayed variance formulas and `H_2=O((1+t)e^{−pt})`. Hence `D → 0`. Between successive zeros of `D` there is a zero of `D'` and there is a further one after the last zero, since `D` is analytic, nonconstant and tends to zero. Equivalently one can apply this argument after any finite list of zeros using an interior extremum on the remaining half-line. Thus `D` has at most two positive zeros. The pressure reduction of II.4 now gives the bound four. ∎

The same checker accepts arbitrary rational parameter rectangles. For `59/100 ≤ p ≤ 61/100` and `131/100 ≤ q ≤ 133/100`, use `--p 59/100 61/100 --q 131/100 133/100 --upper-only`. All 24 certified leaves have chain `++------------`. Its one sign change gives at most one critical point of the variance ratio. The signs at zero and eventually at infinity are opposite, so there is exactly one, and the two pressures meet at most three times. The rectangle certificates cover a portion of C1. Section VI.4 treats a further region analytically. The ordering of the exponential rates can change and the signs at zero can pass through zero even when the true critical-point count stays unchanged. A certified count at one rational pair or in the rectangle gives no bound across such a boundary.

### VI.4 An unbounded region with at most two pressure intersections

> **Proposition 20.** If `p ≥ 1` and `q ≥ 2p`, the variance ratio `K` is strictly increasing on `t > 0`. If `0 < p ≤ 1/2` and `q = 2p`, it is strictly decreasing. On either parameter set the entropy ratio has no critical point and the two pressures meet at most twice.

*Proof.* Write `a=q/p`, `u=exp(−pt)` and `w=exp(−(q−p)t)`. Denote by `f_a` the negative logarithmic derivative of the ternary variance with respect to the variable `pt`. For binary energy gap `p` the corresponding derivative is `T=(1−u)/(1+u)=tanh(pt/2)`. Differentiating the variance formulas in VI.3 and subtracting gives

`f_a−T = w(a+(a−1)u) N / [(1+a²w+(a−1)²uw)(1+u)(1+u+uw)]`,

`N = a(a−1)(1+u)²−2u−uw[a(a+1)+(a−1)(a−2)u]`.

For `a ≥ 2` the bracket is positive and `w ≤ 1`. Therefore

`N ≥ a(a−1)+(a²−3a−2)u+2(a−1)u²`.

At `a=2` the right side is `2(1−u)² > 0`. Its derivative in `a` is `2a−1+(2a−3)u+2u² > 0` for `a ≥ 2`. Thus `f_a > tanh(pt/2)`. If `p ≥ 1`, then `K'/K = p f_a−tanh(t/2) > 0`.

For the other assertion set `a=2`, so `w=u`. Direct simplification gives

`f_2 / T = (1+u)²(u²+7u+1) / [(u²+u+1)(u²+4u+1)] < 2`.

Twice the denominator minus the numerator is `(1−u)²(u²+3u+1)>0`. If `p ≤ 1/2`, then `p f_2 < 2p tanh(pt/2) ≤ tanh(t/2)`, giving `K'/K < 0`. In both cases `D'=−K'H_2` has a strict sign and `D(∞)=0` as in VI.3. Hence `D` has a strict sign, the entropy ratio is strictly monotone with nonzero derivative, and II.4 gives at most two pressure intersections. ∎

### VI.5 The sharp sums–differences constant at fixed dimension

> **Proposition 21.** For each prescribed `0<a≤1/2`, the best constant in Corollary 13(1) over sets of Assouad dimension exactly `a` equals the unrestricted optimal constant of B6. Compact Ahlfors regular planar sets suffice. On the four tested directions they have `ψ_F=φ_F`.

*Proof.* The unrestricted inequality gives one direction. For the other, Theorem 12 identifies the unrestricted optimum with the supremum of `log|π_−G| / log max{|π_xG|,|π_yG|,|π_+G|}` over finite lattice sets with nonzero denominator. Here `π_±(x,y)=x±y`. Choose one lattice point for each distinct difference and discard the others. The numerator is preserved and the denominator can only decrease. We can restrict to `D=|G|=|π_−G| ≥ 2`, since a singleton difference contributes zero.

Apply Lemma S to the four scalar alphabets `S_j=π_jG`. Each has at most `D` elements and therefore at most `D(D−1)+1 < D²` ordered difference values, including zero. The same factors define a planar alphabet `G_k=Σ_i λ_i G`. Its difference projection has `D^k` elements, so the alphabet has exactly this size and the difference projection is injective on it. Put `ρ=D^{−k/a}`. Since `K < D² ≤ D^{1/a}`, the separation-versus-tail proof of VI.1 gives strong separation of the four scalar projected systems for all sufficiently large `k` (a singleton alphabet gives a singleton projection). Take the planar compact attractor with digits `G_k` and contraction `ρ`.

The difference projection has separated first-level pieces, which implies separation of the planar first-level pieces. The planar set is therefore `a`-Ahlfors regular. In direction `j` the projection has `|S_j|^k` distinct digits and dimension `a log|S_j|/log D`, both in the Assouad and upper box senses. One fixed ball containing the planar set in the definition of `ψ_F` gives `ψ_F(j) ≥ dim_B π_jF`. Since `ψ_F(j) ≤ φ_F(j)`, equality holds in the four directions. Taking the ratio cancels the common scale factor `a/log D` and recovers the finite witness exactly. The supremum over witnesses proves the assertion. ∎

In particular, improving the upper bound for B6 solely by prescribing any one planar dimension in `(0,1/2]` would improve the unrestricted sums–differences bound. The November preprint of Farnamfar (arXiv:2611.19594) supplies the upper endpoint `209357544569848128/114631769327023765` on the integers. Proposition 21 gives no new numerical endpoint. For `a>1/2`, the proof's universal difference-count estimate alone no longer guarantees separation.

There is an obstruction at the opposite end. Write `λ(a)` for the optimal constant at ambient dimension `a`. The pair bound for `x,y` makes the denominator at least `a/2` and `ψ_F(x−y) ≤ 1`. Thus `λ(a) ≤ min{λ,2/a}`. At `a=2` the pair bound forces every local projection to have dimension 1, so `λ(2)=1`. In particular the unrestricted value cannot persist at any `a > 2/1.77898` by the lower bound in V.3. The following extension improves the lower end of that range.

> **Corollary 21a.** In fact `λ(a)=λ` for every `0<a<λ/2`, still using compact Ahlfors regular planar sets. In particular this covers every `0<a≤0.88949` using the strict lower endpoint `λ>1.77898`. In this extension the difference projection has local profile value `a`.

*Proof.* Choose an integer witness with one point per difference, `D=|G|`, `M=max{|π_xG|,|π_yG|,|π_+G|}≥2`, and `log D/log M > 2a`. Such ratios can approach `λ`. Here `a<1` by Corollary 13. Apply the proof of Lemma S to the three input alphabets only. Their difference counts are at most `M² < D^{1/a}`. Hence with `ρ=D^{−k/a}`, for large `k` a set of factors of measure at least one half in `[1,2]^k` gives the required first-level separations in all three inputs. The first two inputs distinguish all planar tuples because their individual tuple maps are injective. For two distinct planar first-level pieces choose a coordinate where their digit tuples differ. Its separation exceeds its possible tail diameter. Thus the planar system has `D^k` separated pieces and is `a`-regular. Its input projections have the dimensions calculated in Proposition 21.

Let `T` be the one-dimensional attractor for the *original* difference alphabet `π_−G` with the same contraction `ρ`. For sufficiently large `k` this original system is strongly separated because the alphabet and its positive minimum gap are fixed. Its dimension is `a/k`. The difference projection of the amplified planar attractor is exactly the image of `T^k` under `z ↦ λ_1 z_1+…+λ_k z_k`, by exchanging the two digit sums and choosing a preimage in `G` for each original difference digit.

For almost every factor vector this image has Hausdorff dimension `a`. To verify the lower bound directly, give `T^k` its product regular probability measure `μ`. For every `0<s<a<1` it has finite `s`-energy, by summing the upper regular bound over dyadic annuli. For nonzero `v∈ℝ^k`, integration first in a coordinate with `|v_i| ≥ ||v||/√k` gives

`∫_{[1,2]^k} |λ·v|^{−s} dλ ≤ C(k,s) ||v||^{−s}`.

Indeed an interval of length `|v_i|` has integral of `|z|^{−s}` at most `2^s |v_i|^{1−s}/(1−s)`. By Tonelli the image measure has finite `s`-energy for almost every factor vector. Finite energy implies Hausdorff dimension at least `s`: on a positive-mass subset the `s`-potential is bounded, giving a mass bound by a constant times `r^s` on balls there. Intersect the full-measure events for a sequence `s ↑ a`. The upper dimension bound follows from the Lipschitz map out of `T^k`.

Select factors in the intersection of this full-measure event and the positive-measure separation event. The difference projection has Hausdorff dimension `a`, so its local value is at least `a` by the fixed-ball bound and at most `a` by Proposition 11. The ratio of local values is again the finite witness ratio. Letting it approach `λ` proves the equality. ∎

**A witness at ambient dimension one.** The six-point lattice set in the Part V finite search is
`G={(0,1),(0,3),(1,0),(1,3),(3,0),(3,1)}`.
Its first two alphabets are `{0,1,3}`, its sum alphabet is `{1,3,4}` and its differences are `{−3,−2,−1,1,2,3}`. Take two copies with factors near `(1,1/6)` and contraction `1/36`. At these central factors each of the three input alphabets has nine enlarged digits, on the grid of step `1/6`, with width `7/2` and tail diameter `1/10 < 1/6`. The nine digits are distinct since multiplying an equality by six forces the difference of the second digits, whose magnitude is at most three, to be divisible by six. These strict separation inequalities hold on an open neighborhood. The original, six-digit difference system with ratio `1/36` is also separated, since its tail diameter is `6/35 < 1`. Its Cartesian square has dimension one. The energy proof of Corollary 21a applies on the open neighborhood for all `s<1` and gives a choice of factors whose difference projection has Hausdorff dimension one. The planar attractor has 36 separated pieces and dimension one, its three input profiles are `log 3/log 6`, and its difference profile is one, both globally and locally. Hence `λ(1) ≥ log 6/log 3`. Part VII, Theorem 22, proves `λ(1)=λ` and determines the constant at every ambient dimension.

## Part VII. Fixed-dimension constants, purely local cores and the six-map maximum

### VII.1 The exact dependence of the sums–differences constant on ambient dimension

> **Theorem 22.** Write `λ` for the optimal unrestricted constant of B6 and `λ(a)` for the optimal constant among bounded planar sets of Assouad dimension exactly `a`. For every `0<a≤2`,
>
> `λ(a)=min{λ,2/a}`.
>
> In particular `λ(1)=λ`. The formula determines the entire dimension dependence even though the numerical value of `λ` is open.

*Proof.* The upper bound follows from the unrestricted inequality, the local pair bound for `x,y`, and `ψ_F(x−y)≤1`. For the lower bound we construct a witness with a well-separated difference projection and small *local* input projections. Write the three inputs as `x,y,x+y`.

**Pruning near-collisions.** Let `G⊂ℤ²` be a finite witness with one point for each distinct difference, as in Proposition 21. Put `D=|G|≥2`, `M=max_j|π_jG|` for the three inputs, and `L=log D/log M`. Fix `0<h<1`. Choose `k` independent factors uniformly on `[1,2]` and map a tuple of points of `G` to their weighted sum in the plane. There are `P=D^k` tuples. For two different tuples some coordinate of their vector of difference digits differs by a nonzero integer. Conditional on all other factors, the probability that their scalar difference projections end up within `δ=1/(4P)` of one another is at most `2δ`. The expected number of unordered colliding pairs is at most `P(P−1)δ < P/4`. Some choice of factors has at most `P/4` such pairs. Delete one endpoint of each remaining colliding pair. This leaves `m≥3P/4` planar digits whose difference projections are pairwise further than `δ` apart.

Set `ρ=m^{−1/h}`. The diameter of the retained scalar difference alphabet is at most `2k diam(π_−G)`. Its tail diameter divided by `δ` is at most a constant times `kP^{1−1/h}/(1−ρ)`, which tends to zero with `k`. Thus the difference cylinders are strongly separated. The planar cylinders are also strongly separated, since separation of their images implies separation in the plane. Both the planar attractor `W` and its difference projection are `h`-Ahlfors regular, by the separated equal-ratio cylinder estimate in VI.1. In particular `dim_A W=ψ_W(x−y)=h`.

**Local control of the three inputs.** Each retained planar digit belongs to the weighted sum of `k` copies of `G`, so each input alphabet has at most `M^k` values. An ambient ball of radius comparable to `ρ^j` meets at most a constant number of planar depth-`j` cylinders: distinct such cylinders have separation at least a fixed multiple of `ρ^j`. From each of these cylinders the projection of all descendants `n` levels later occupies at most `M^{kn}` intervals of diameter at most a fixed multiple of `ρ^{j+n}`. The constants can depend on the constructed set. Choosing these two levels for the outer and inner radii proves

`max_j ψ_W(π_j) ≤ k log M/log(1/ρ) = h k log M/log m`.

Since `3D^k/4 ≤ m ≤ D^k`, the upper bound tends to `h/L` as `k→∞`. The estimate used the separation of ambient cylinders. Scalar first-level separation in the three input directions is unnecessary. Theorem 12 lets `L` approach `λ` through finite integer witnesses. At every fixed `h<1` there are consequently sets of dimension `h` with difference value exactly `h` and maximum input value arbitrarily close from above to `h/λ`. This proves `λ(h)=λ`.

**Dimensions from one to two.** For `1≤a<2` take the union of such a set `W` with the compact dimension-`a` set of Theorem 17 for `b=c=a/2` and slope 1. Its three inputs have global, hence local, dimensions at most `a/2+ε`. Finite unions take the maximum both for ambient Assouad dimension and for each local projection (Proposition 11). The union therefore has dimension exactly `a`, difference value at least `h`, and maximum input value at most `max{h/λ+ε,a/2+ε}`, by choosing the witness and `k` sufficiently large. Taking `ε↓0` and `h↑1` gives the lower bound `1/max{1/λ,a/2}`. At `a=2` all local projections have value 1 by the pair bound, and the square realizes the ratio one. ∎

The statement concerns optimal constants, which are suprema. The padding step at `a=1` gives witnesses approaching the unrestricted ratio. No extremizer is assumed. The upper endpoint of the numerical interval for `λ` comes from Farnamfar (arXiv:2611.19594). Corollary 25a below refines the lower endpoint.

**Corollary 22a (finite rational directions).** Fix a nonzero rational output form and finitely many rational input forms with at least two distinct directions. Write `L` for their best unrestricted constant in the inequality bounding the local output by the largest local input. At every fixed dimension `0<a≤2` their best constant is `min{L,2/a}`. In particular the arithmetic Kakeya conjecture is equivalent to its statement in V.3 restricted to any single prescribed ambient dimension `0<a<2`.

*Proof.* Clear denominators in each form. Theorem 12 identifies `L` with the finite integer supremum. Keep one point of a witness for each output value. Different output digits then differ by a nonzero integer, exactly the condition used in the deletion argument of Theorem 22. Each input has at most `M^k` digits for the maximum input size `M`. For padding take the first two independent inputs as coordinates and apply Theorem 17 with `b=c=a/2` to all remaining input slopes. The pair bound for those coordinates gives the same upper bound. This proves the formula. For the arithmetic Kakeya equivalence, input lists can always be enlarged to contain two independent directions. For any fixed `a<2` and every sufficiently small `ε>0`, one has `1+ε<2/a`, so a fixed-dimension bound of `1+ε` forces the same unrestricted bound for that list. The converse follows by restriction. ∎

### VII.2 Purely local cores with finitely many algebraic exceptional directions

> **Theorem 23.** Suppose `1≤a≤2` and a realizable global profile at dimension `a` is 1 outside finitely many directions. If one invertible real linear change sends all the exceptional forms to algebraic slopes or a coordinate axis, the profile dominates the profile of a compact set `E` with `dim_A E=a` and `ψ_E=φ_E` everywhere. This includes every such profile with at most three exceptional directions and every finite family with algebraic cross-ratios.

*Proof.* The cases of at most one exception are in VI.2. A zero value forces `a≤1` by the pair bound, and a perpendicular line segment gives a core at `a=1`. At `a=2` the square works. Otherwise order the values below one as `v_1≤v_2≤…`, and use the first two as the coordinate forms. After the change allowed in the statement, use algebraic representatives for these two forms. Thus all remaining exceptional slopes belong to one number field `K⊂ℝ` of finite degree `d`. Any three projective directions can be sent to the two axes and slope one. After this normalization the other slopes are cross-ratios.

Choose `0<b≤c<1` with `b+c=a` and coordinate values bounded by the targets. If `v_1+v_2=a` take `b=v_1,c=v_2`. When a third exception exists its value is strictly greater than `c` by Theorem 9. If `v_1+v_2>a`, scale the two values by `a/(v_1+v_2)`, giving `b<v_1,c<v_2`. In either case every specified non-axis value exceeds `c`.

**Choice of base and digits.** There are arbitrarily large positive algebraic integers `β∈K` with `|σβ|<1/2` for every embedding except the given real embedding. Indeed the ring of integers forms a full lattice in the Minkowski embedding space. In its compact quotient consider the classes of `n e`, where `e` is the unit vector on the given real axis. A converging subsequence contains pairs arbitrarily far apart whose classes are arbitrarily close. Subtract the indices. Some lattice point then lies within distance less than `1/2` of a positive arbitrarily large multiple of `e`. Choose the product norm so it controls the ordinary absolute value at each real or complex embedding. For `K=ℚ` one may simply take a large positive integer.

Use an integral basis `ω_1,…,ω_d` starting with 1, which is primitive in the lattice since the rational algebraic integers are the ordinary integers. Write `D_m` for the elements with coefficients `0,…,m−1` in this basis. Then `|D_m|=m^d` and all their conjugates have magnitude at most `C m`. Nonzero differences between two such digits have real absolute value at least `(2Cm)^{−(d−1)}`, because their algebraic norm is a nonzero integer. Constants here depend on the fixed basis.

For `u=b,c` put `m=⌊β^{u/d}⌋`. Choose a step function `M_u` on the circle taking values `m,m+1` with the larger value on an interval of length chosen to give `∫ d log M_u=u log β`. Use a constant function when `β^{u/d}` is an integer. Let `T` be an irrational rotation. At level `j≥0` take the digit alphabet `D_{M_b(T^j z)} × D_{M_c(T^j z)}` with scale `β^{−j}` and one fixed initial phase `z`. Each coordinate tail after its first digit has diameter at most `2C(m+1)/(β−1)`. The first-digit gap is at least `(2C(m+1))^{−(d−1)}`. Since `(m+1)^d/β→0`, we can take `β` large enough that the tail diameter is less than half the gap in both coordinates, uniformly over phases. Distinct depth-`j` prefixes are then separated by a fixed multiple of `β^{−j}`, using the first differing digit. Their geometric tails have diameter at most a fixed multiple of `β^{−j}`.

Irrational rotation visits every interval with limiting frequency equal to its length, uniformly over initial phase. This follows by sandwiching the interval indicator between continuous functions and using unique ergodicity. Hence the logarithms of the descendant counts over every block of `n` levels are `(b+o(1))n log β`, `(c+o(1))n log β` and `(a+o(1))n log β` in the two coordinates and the plane, uniformly in the initial level. Boundedly many separated prefixes meet a scale-sized ball, and one representative from every descendant prefix is obtained by taking a zero tail. This gives coordinate and planar Assouad dimensions `b,c,a`, respectively, and the same upper box dimensions at the fixed initial phase.

**Projections defined over the field.** Clear denominators in a form `Px+Ry` with coefficients in `K`, obtaining `P,R` in the ring of integers. Multiply a depth-`j` projected prefix by `β^{j−1}`. The resulting algebraic integer is a polynomial in `β` with projected digits as coefficients. At every other embedding its absolute value is bounded independently of `j`: the conjugate digits are uniformly bounded and the geometric series has ratio below one half. Consequently distinct scaled projected prefixes have real distance at least a fixed positive constant, by the algebraic norm of their difference.

Every distinct projected prefix translation has exactly the same projected tail set, since future digit choices depend only on phase and level. A projected interval of radius comparable to `β^{−j}` meets boundedly many distinct translated tails, by the prefix spacing and tail diameter. For each translation select one actual planar prefix. Its entire projected tail comes from that prefix inside a planar ball of radius `C'β^{−j}` centered at its zero-tail point. A local upper cover at any exponent above `ψ` therefore gives a global upper cover at the same exponent. This proves `φ=ψ` for every direction defined over `K`.

For each specified non-axis integer form the projected digits have integral-basis coefficients of magnitude at most `C_{P,R}(β^{c/d}+1)`, since multiplication by either algebraic integer acts by a fixed integer matrix on the basis. Thus there are at most `C'_{P,R}β^c` distinct digits per level. Counting projected descendants gives the upper bound `c+log C'_{P,R}/log β`. These constants are independent of the choice of sufficiently large `β`. Choose the base to fit all the finitely many specified margins.

**All other projections.** Fix `x+ty` with `t∉K`. Project the product of the uniform digit laws. These circle-driven convolutions meet the continuity and non-atomicity assumptions of Shmerkin's Theorem 1.11 (arXiv:1609.07802, Definitions 1.9 and 1.10). The one-step laws are finite-valued step functions with finitely many discontinuities. Their infinite convolutions have uniformly bounded supports and are weakly continuous away from backward orbits of the endpoints, by uniform convergence of the tails. Each depth-`n` planar prefix is unique by separation on the axes. Projected prefixes are still distinct because `t∉K`. Their largest mass tends uniformly to zero, so the infinite convolutions have no atoms.

For exponential separation, multiply a depth-`n` projected prefix difference by `β^{n−1}`. The result is `U+tV` with `U,V` algebraic integers, not both zero. Their real sizes are at most `C_0β^n`, and their other conjugates are bounded by `C_0` independently of level and phase. A nonzero `V` or `U` has real size at least `c_0>0` by its norm. Consider all algebraic integers with these same bounds at each level, allowing more pairs than the actual prefixes. If `|U+tV|<β^{−3n}` for such a pair at every sufficiently large `n`, necessarily `V≠0`. The resulting slopes `r_n=−U/V` would satisfy `|r_n−t|<c_0^{−1}β^{−3n}`. Distinct successive slopes have distance at least `c_1β^{−2n−1}`: the nonzero determinant of their two numerator-denominator pairs is an algebraic integer with all other conjugates uniformly bounded, and the product of the two real denominators is at most `C_0^2β^{2n+1}`. For large `n` the two error bounds are smaller in sum than this spacing. The slopes would therefore eventually be constant and equal to `t`, contradicting `t∉K`. It follows that along infinitely many levels the actual projected prefixes are separated by at least `β^{1−4n}`, simultaneously for all phases.

Apply Shmerkin's Theorem 1.11 at moment order 2. At every phase all one-step projected digits are distinct and have mass `1/(M_b M_c)^d`. The negative log of the sum of their squared masses averages to `a log β`. The theorem gives normalized dyadic collision dimension `min{a,1}=1`. Cauchy–Schwarz bounds the number of occupied dyadic intervals below by the reciprocal of the sum of their squared masses. Thus the projected upper box dimension is one. Proposition 11 forces `ψ=φ=1` in this direction. This applies individually to every `t∉K`. Returning to the original coordinates preserves all profile comparisons by Proposition 11. ∎

Below dimension one the last argument yields projected upper box dimension `a`. The global Assouad dimension in such a direction may be larger, as Proposition 26 shows. The theorem leaves open cores for arbitrary finite transcendental cross-ratios and for general infinite exceptional sets.

### VII.3 Four pressure intersections and the exact six-map maximum

> **Theorem 24 (computer-assisted).** Two nonidentical binary and ternary column pressures intersect at most four times on `t>0`. Consequently `f(6)=10`.

*Proof.* Write the difference, up to a nonzero constant factor, as

`F(t)=u t+log(1+exp(−pt)+exp(−qt))−α log(1+exp(−bt))`,

where `b>0` is the binary energy gap, `0<p<q` are the ternary gaps, `α>0` and `u∈ℝ`. Here `u` is the negative of `d` in II.2. Put `h=q−p`. Scaling the three gaps and `u` by the same positive factor is a change of time, so the positive energy triples are represented by the simplex `b+p+h=1`. We first treat generic parameters. All exclusions and the extension to boundary parameters are described below.

**Counting sign changes on a half-line.** Let `Z(f)` count sign-changing zeros on `(0,∞)`. For a finite real exponential sum let `s(f)` denote its sign at zero and `e(f)` its eventual sign at infinity. Write `[P]` for 1 when `P` holds and 0 otherwise. If `g=f'+r f` and all endpoint signs are nonzero, then

`Z(f) ≤ Z(g)+[s(f)≠s(g)]−[e(f)≠e(g)]`.

Indeed `g` is a positive multiple of the derivative of `exp(rt) f(t)`. At successive crossings that derivative must take alternating signs, each directed toward the sign just after the crossing. It must change sign before the first crossing if its initial sign equals that of `f`, and after the last if its eventual sign differs from that of `f`. This gives the inequality. In the case of no crossings the only nontrivial situation in the bound already forces a sign change of the derivative by its endpoints. The argument also applies if `g` is any positive multiple of that derivative, including the pressure derivative numerator below. Finally `Z(f)` has parity `[s(f)≠e(f)]`. The full-line exponential Descartes bound of II.1 bounds it by the sign variations of the coefficients in rate order.

**Variance calculation.** Put `K=V_b/V_{p,q}` for the two Gibbs variances, as in VI.3 with binary gap `b`. The sign of `K'` is the sign of the fourteen-term exponential sum obtained by combining identical rates in

`G(t)=Σ w ((2j−1)b+p+l−2E) exp(−(l+E+jb)t)`,

where `(l,w)=(0,p²),(h,q²),(q,h²)`, `E=0,p,q` and `j=0,1`. This follows by logarithmic differentiation of the variances and multiplication by the three positive denominators in VI.3. On a cone with fixed rate order `r_0<…<r_{m−1}` let `c_i` be the coefficients. To eliminate a rate `r` apply the operator `∂_t+r`. When only rates in the index interval `[L,H]` remain, their coefficients are

`d_j=c_j Π_{i<L}(r_i−r_j) Π_{i>H}(r_i−r_j)`.

The sign at zero is the sign of `Σ d_j`. The eventual sign is the sign of `(−1)^L c_L`. The verifier bounds sign-changing zeros recursively for each possible pair of endpoint signs. A single term has bound zero. For longer lists use the minimum of three valid upper bounds: Descartes with parity, deletion of the lowest rate, and deletion of the highest rate. For a deletion maximize the preceding half-line inequality over the allowed endpoint signs of the child. In a highest-rate deletion the eventual sign is unchanged. The routine `variance_bound` carries out exactly this recursion. On every accepted variance triangle it gives at most two sign changes of `K'`.

On these triangles `D=H_b−KH_{p,q}` satisfies `D'=−K'H_{p,q}` and `D(t)→0`, by the calculation in VI.3 with `b` restored. It is strictly monotone between successive sign changes of `K'`, since the functions are analytic. The last monotone interval with limit zero has no zero, including its finite starting endpoint. Hence `D` has at most two positive zeros. The entropy ratio derivative has the sign of `D`, so the entropy ratio meets any level at most three times. By the formula for `(F/t)'` in II.4 the pressure difference has at most four distinct positive zeros here.

**Direct pressure calculation in the remaining sector.** Work in `0<p<b/20` and `b<q<b+p`. Differentiating `F` gives a positive denominator and numerator `J` with six rates and coefficients. In the enumeration used by the verifier they are

`r=(0,p,q,b,b+p,b+q)`,    `c=(u,u−p,u−q,v,v−p,v−q)`,    `v=u+α b`.

Their increasing order has indices `(0,1,3,2,4,5)`. The eventual signs of `F` and `J` both equal the sign of `u`. The initial sign of `F` is the sign of `log 3−α log 2`. Five or more sign changes require at least six if the endpoint signs of `F` agree. We enumerate these endpoint signs and the six coefficient signs. First discard cases excluded by Descartes for `J` followed by Rolle for `F`. Apply the half-line sign bound to the chain starting with `F,J` and successively deleting the rates of `J`, once in increasing and once in decreasing order. For each whole chain the sign changes of `F` are at most the variations of the initial signs minus the variations of the eventual signs. The last term is a single exponential with zero crossings. Its initial and eventual signs agree. A purported five-crossing example must simultaneously satisfy both chains.

Every prescribed initial sign of a generalized derivative of `J` is a strict linear inequality in `u,v`, since its value is

`Σ_{j∉S} c_j Π_{i∈S}(r_i−r_j)`

for the set `S` of deleted rates. The coefficients are integer polynomials in the three gaps. Include the coefficient signs, `v−u>0`, and a necessary condition on the initial sign of `F`. Positive initial sign requires `8b−5(v−u)>0`, and negative requires `2(v−u)−3b>0`. These follow from `3/2<log_2 3<8/5` by `8<9` and `243<256`. The script tests the inequalities on the entire sector in one cone. For rows `A_i u+B_i v+C_i>0` it exhibits a positive linear combination with zero coefficients at `u,v` and nonpositive constant. For three rows, the weights, up to one common sign, are the three cyclic two-by-two determinants of the normals `(A_i,B_i)`. For two opposite proportional normals, one pair of their opposite-sign coordinates gives the weights. These are polynomial identities and strict sign tests on the cone. The routine `verify_small_sector` eliminates every sign choice, including all 11 pairs of compatible histories reaching the final test.

**Exact coverage and boundary cases.** The routine `rate_chambers` intersects the simplex with every plane where two rates in `G` coincide and triangulates the resulting polygons. Every vertex is an integer ray. A polynomial is evaluated on one cone by substituting the positive linear combination of its three vertices with independent variables `X,Y,Z>0`. Nonzero polynomials whose nonzero coefficients have one sign have that strict sign everywhere inside. A mixed coefficient list allows both signs in the variance recurrence. Unresolved triangles are bisected at an exact normalized midpoint of their longest edge. Triangles lying in the direct pressure sector use that proof. There are 30 initial triangles, 120 variance leaves and two pressure leaves, of maximum subdivision depth 10. Their exact normalized areas sum to one. The clipping and bisection operations give a cover with disjoint interiors. The executable verifier `six_map_upper.py` uses integer polynomial arithmetic and rational geometric predicates. Its standard-library implementation and its FLINT backend replay the same finite certificate.

The generic exclusions are the finitely many cone walls, coefficient and endpoint-polynomial zeros, and the vanishing initial pressure or asymptotic linear coefficient. They have empty interior: the variance verifier rejects identically zero endpoint polynomials, and a pressure history only tests nontrivial moment forms (the sign at the initial pressure is given separately). The verifier checks every pressure endpoint moment as a nonzero polynomial triple. The complement is dense in the open four-parameter domain. Five sign-changing zeros persist under small perturbation: choose disjoint intervals with opposite signs at their endpoints. Thus the generic bound excludes five sign-changing zeros everywhere, including at a repeated ternary energy by approximation from distinct energies.

To obtain the bound for distinct intersections, choose any five isolated positive zeros of a nonidentical difference and disjoint small intervals around them. Perturb `u` by either `+η` or `−η`, equivalently shifting `F(t)/t` by a constant. For sufficiently small `η` an odd-multiplicity zero gives a sign change for either choice. An even-multiplicity zero gives two for one choice and zero for the other. Averaging the counts for the two choices yields at least five, contrary to the established bound. This proves at most four intersections. A homogeneous column has the line-versus-strictly-concave bound in II.4, and identical columns can be represented by one pressure. The six-map reduction of II.4 now gives `f(6)≤10`. The certified six-map example of Theorem 2 attains ten. ∎

**Corollary 24a (upper bounds at larger budgets).** With `m=N−1`, the resulting pair-count upper bound is `m²−3m+2−t_m`. For `m=2,4,5,8` respectively the corrections `t_m` are `−2,0,2,4`. At other `m≥3` the correction is `0,4,8` for residues `0,1,2` modulo three, respectively. In particular `f(8)≤26` and `f(9)≤38`.

*Proof.* After omitting inactive columns and merging identical pressures, write `i,j` for the numbers of two- and three-map active columns and `s` for the remaining column sizes, all at least four. The earlier pair-count proof gives two plus twice the sum of the bounds on pair intersections. Two binary columns contribute at most two, a binary and a ternary column at most four by Theorem 24, and other pairs at most the product of their sizes. At total active mass `m` the expression is `m²−3m+2−T`, with

`T=2i(i−2)+4ij+Σ_{s≥4}s(s−3)`.

One can check the minimum by listing just the cases `T<8`. If `i=0` the remaining large columns are absent or a single four, giving mass `3j` or `4+3j`. If `i=1` then `T=−2+4j+Σs(s−3)`, so all large columns have size four and their number plus `j` is at most two. If `i=2` then `j=0` and there is at most one four. If `i=3` then `j=0` and there are no large columns. Larger `i` cannot occur in this list. These cases give the stated corrections below eight. All remaining masses congruent to two, starting at eleven, admit two fours and otherwise threes, giving eight. The expression is increasing for `m≥2` (directly for `m≤8` and by the formula thereafter), so it bounds all smaller active masses as well. ∎

### VII.4 No finite sums–differences witness attains the numerical optimum

> **Proposition 25.** Every finitely supported law of an integer pair with nonzero input entropy has sums–differences entropy ratio strictly below `λ`. Every finite lattice set with nonzero input denominator likewise has cardinality ratio strictly below `λ`.

*Proof.* For a law of `(X,Y)` write `S=X+Y`, `D=X−Y` and take the ratio `H(D)/max{H(X),H(Y),H(S)}`. This ratio is at most the finite-set supremum `λ`. Indeed take independent copies of the pair and retain joint words where all four projected words are typical. Their mass tends to one. Each input has at most `exp(n(H+η))` typical words, while each typical difference word has probability at most `exp(−n(H(D)−η))`. The retained words thus project to at least `exp(n(H(D)−η))/2` differences for large `n`. A sufficiently large integer positional base embeds all finite vector alphabets into the integers and is injective on their coordinate, sum and difference words. Let `n→∞` and `η↓0`. The same argument applies to finite integer-vector laws. In particular every ratio under consideration is at most `11/6<2` by Corollary 13. A singleton sum has ratio one, below the six-point lower bound in VI.5.

Suppose there are at least two sums. Write `A,B` for the marginal supports. At least one choice of an existing sum `s` and an extreme old marginal symbol permits a new pair `(x_*,y_*)` with sum `s`, one old symbol, one new symbol, and a difference outside the interval `[min A−max B,max A−min B]`. To see this, choose a sum different from `max A+min B`. If it is smaller, take `x_*=max A` and `y_*=s−x_*<min B`. If it is larger, take `y_*=min B` and `x_*=s−y_*>max A`. In both cases the new difference exceeds the old upper endpoint.

Take two independent copies of the original law and form the vector pair `((X_1,Y_2),(Y_1,X_2))`. Its two coordinate entropies both equal `H(X)+H(Y)`, its sum entropy is `2H(S)` and its difference entropy is `2H(D)`. Its ratio is at least the original ratio. Choose any old support point `(x_0,y_0)`. Multiply the vector law by `1−ε` and add two atoms of mass `ε/2` at the vector pairs

`((x_*,y_0),(y_*,x_0))` and `((x_0,y_*),(y_0,x_*))`.

The two new sums belong to the old sum support. Exactly one of the two new symbols in each marginal is fresh. Both new differences are fresh and distinct: the fresh scalar difference occurs in the first position of one and with opposite sign in the second position of the other. Write `M` for the old maximum input entropy and `H` for its difference entropy. The new numerator is `H+ε log(1/ε)+O(ε)`. The new denominator is at most `M+(ε/2) log(1/ε)+O(ε)`. Here old positive atom masses contribute only `O(ε)` by differentiability, and each fresh atom contributes its explicit entropy. Since `H/M<2`, the new ratio exceeds the old one for all sufficiently small `ε>0`. The typical-word argument applies to this vector law, proving the strict bound.

For a finite set choose one pair for each distinct difference and give the pairs equal mass. The difference entropy is the log of its cardinality and each input entropy is at most the log of its original cardinality. The assertion for finite sets follows. ∎

This supplies a strict improvement operation on every finite entropy candidate, including the class of lower witnesses used for B6. It gives neither a uniform size of the improvement nor the numerical value of the limiting supremum.

**Corollary 25a (a certified 15-point lower witness).** One has

`λ > 1.7789888414206935498051938874772894751100085774683103512618163097637`.

*Proof.* For each difference `d=−7,…,7` set `s=1` for odd `d` and `s=2` for even `d`. Use the integer point `((s+d)/2,(s−d)/2)`. Its mass depends only on `|d|`. The seven positive-index numerators in `EXTENDED` in `entropy_witness.py` have denominator `10^85`, and the central numerator makes the sum one. For each of the four projections aggregate these counts to integers `c_i`. For total count `T` the entropy equals `Σ_i(c_i/T)(log T−log c_i)`. The verifier encloses each integer logarithm between the two adjacent decimal values around its correctly rounded 130-digit value, then performs the rest of the computation on rational endpoints. The lower endpoint for the output divided by the largest upper endpoint for an input exceeds the displayed rational number. The typical-word argument of Proposition 25 transfers this lower bound to B6. ∎

The support extends the two-sum construction of Lemm and the [13-point rational witness of Mosaic Intelligence](https://doi.org/10.5281/zenodo.20794135). The verifier compares three specific rational laws. Refining the existing masses accounts for almost all the gain over the published witness, which is between `4·10^(−35)` and `5·10^(−35)`. Extending the reweighted support from 13 to 15 points gains a further amount strictly between `6·10^(−68)` and `7·10^(−68)`. These comparisons measure the three specified laws and leave the numerical optimum open.

### VII.5 A product obstruction for the first open core case

> **Proposition 26.** If `A,B⊂ℝ` are non-singleton self-similar sets, there are uncountably many nonzero finite slopes `t` with `dim_A(A+tB)=1`. In particular no product of two such sets solves B1 for `0<a<1`.

*Proof.* First take homogeneous two-map subsystems with common positive contraction `ρ<1`. Call the positive differences of their translations `d_A,d_B`. For an increasing sequence of positive integers `k_j` with `k_{j+1}−k_j→∞` set

`t=(d_A/d_B) Σ_{j≥1}ρ^{k_j}`.

This is the sparse-series argument of Bandt–Graf as used by Fraser and Orponen (arXiv:1509.01128, §6), with a family of exponent sequences. The projected subsystem has a finite self-similar digit alphabet made of all sums of one digit from each coordinate. Two words of length `n=k_j+1` in this system can differ in their translations by

`d_A Σ_{i≤j}ρ^{k_i}−t d_B=−d_A Σ_{i>j}ρ^{k_i}`.

Use the second-coordinate digit difference at level zero and the first-coordinate difference at the specified later levels. All other digits agree. The translation difference is nonzero and its absolute value divided by `ρ^n` tends to zero. Thus compositions of one inverse cylinder map with the other approach the identity through nonidentity translations. This is failure of the weak separation property. The one-dimensional theorem of Fraser, Henderson, Olson and Robinson (arXiv:1404.1016) gives Assouad dimension one for the projected subsystem. There are continuum many distinct slopes: independently take `k_j=(j+J)^2` or `(j+J)^2+1`, with `J` large enough that the tail after either choice is smaller than the difference made by that choice. This proves injectivity by the first differing index.

Every non-singleton self-similar set on the line contains a positive-ratio, two-map homogeneous subsystem. Choose similarities with distinct fixed points and square them to preserve orientation. Their compositions in the two opposite orders have the same contraction and different translations, by the distinct fixed points. If the two subsystem ratios on the two axes are commensurable, pass to suitable powers of their respective maps to obtain a common ratio and apply the first paragraph. If they are multiplicatively independent, apply Anttila and Fraser, Theorem 2.1 (arXiv:2610.26119), to the first subsystem and the scalar multiple by `t≠0` of the second. Every such sum then has Assouad dimension one. In either case monotonicity transfers the conclusion from the subsystem to the full product. ∎

The same obstruction applies to the circle-driven rectangular construction of VII.2 below dimension one: each coordinate contains the stationary common-ratio subset with digits 0 and 1. B1 requires every non-axis projection to have dimension `a<1`. Arbitrary compact sets, including products without such subsystems, are still outside this obstruction.

**Corollary 26a (obstruction in weak tangents).** A solution of B1 below dimension one cannot have a planar weak tangent containing a noncollinear self-similar set, or a product of two non-singleton self-similar line sets. In particular every planar self-similar set is excluded as a solution of B1.

*Proof.* Fraser and Orponen's Theorem 2.4 (arXiv:1509.01128) already gives a direction of Assouad dimension one for every noncollinear planar self-similar set. For the product case use Proposition 26. A B1 profile is strictly below one in every direction.

To transfer the obstruction, write the tangent as the Hausdorff limit of bounded portions of similarities of the original set `F`. Pass to a subsequence on which the orthogonal parts converge to `O`. Undo the varying orthogonal parts on these bounded portions. They now converge to the fixed rotation or reflection `O^{-1}T` of the tangent and lie in homothetic translates of `F`. In any fixed direction their projections lie in homothetic translates of the single projection of `F` in that direction. Every projection of `O^{-1}T` is therefore a weak pseudo-tangent of the corresponding projection of `F`: every point of the former is approached uniformly by points of the latter translates. The weak pseudo-tangent bound (Fraser–Orponen, Proposition 7.1) transfers the dimension-one lower bound. A collinear planar self-similar set also fails B1, since at most one direction can have projection dimension below its own dimension. ∎
