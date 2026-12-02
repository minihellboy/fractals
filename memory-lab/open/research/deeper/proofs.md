# Deeper results, 15 November 2026: complete written proofs

Status of everything in this file: written proofs of our own, not refereed. Where a Lean file
or an exact certificate covers a step, the step says so.

Contents

- Part I. Which functions are projection profiles: a complete classification.
- Part II. Carpets: ten transitions with six maps, sixteen with eight, and `f(N) ≥ 3N − 9`.
- Part III. What is still open.
- Part IV. Review and extensions: prescribing the dimension of the original set.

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

*A limit of this family.* In the model, the lower envelope of `0` and `k ≥ 2` polynomials
`−s⁴ + a s³ +` (quadratic) has at most `4k` parts; for `k = 1` at most 5. Proof. Let `U` be the
set where all `M_i > 0`; its components are the parts of `0`. Each `{M_i > 0}` has at most two
components, so its complement is a left ray, a right ray and at most one bounded interval;
the union of `k` such complements leaves at most `k + 1` components of `U`. The lower envelope
of the `M_i` alone has at most `2k − 1` pieces, because two of them cross at most twice. A part
of `0` adds a part of a column only if it cuts one piece of some `M_i` in two; then it is a
whole component of `{M_i > 0}`. If two components of `U` cut pieces of the same `M_i`, they are
the two components of `{M_i > 0}`, and `U` has only these two. So either `U` has at most two
components, and there are at most `2 + (2k − 1) + 2 = 2k + 3` parts, or at most `k` components
cut, and there are at most `(k + 1) + (2k − 1) + k = 4k` parts. ∎

So this mechanism gives between `3k + 2` and `4k` parts for `k ≥ 2`. For `k = 2` both numbers
are 8: eight parts is the most that two two-map columns and one three-map column can give near
the touching point. (The second referee found this sharper count.)

<!-- figure:bounds -->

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

The general bound gives `Z ≤ 6`. We could not prove `Z ≤ 4`. What we have:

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

1. `f(6)`: it is 10, 12 or 14. (An odd number of points needs a tangential change of column.
   That is a zero of multiplicity at least 3, and then five or six changes have total
   multiplicity above the bound 6.) Prove that the entropy ratio `R` of II.4 has at most two
   critical points.
2. The growth of `f(N)`. We have `3N − 9 ≤ f(N) ≤ N² − 5N + 8`. Is `f` linear? In the model of
   Lemma M the largest number of parts is between `3k + 2` and `4k` (equal for `k = 2`); which
   is it for `k ≥ 3`? A pair of
   columns with `n_1 + n_2` maps has `n_1 + n_2 − 1` essential parameters, which suggests at most
   `n_1 + n_2 − 1` crossings for a pair; no such bound is proved beyond two two-map columns.
3. Profiles of sets with a given dimension `a = dim_A F > 0`. Three conditions are necessary:
   every upper level set is `G_δ`; `φ(θ) < min(1, a)` for at most countably many directions
   (Wu); `φ(θ) + φ(ψ) ≥ a` for any two different directions (Proposition 5). Are they
   sufficient? Theorem 6 below settles profiles with a zero; Theorems 7 and 8 settle one
   exceptional direction, and two exceptional directions when `a ≥ 1`. The cases with more
   exceptional directions remain open here. The same questions for projections from `ℝ^d`
   to `k`-planes remain to be investigated.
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

### IV.5 Scope of this review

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
