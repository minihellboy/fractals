/-
An explicit set for which the bound of the Hausdorff dimension of the level sets is attained.

The set is the product of the unit interval and the set `{0} ∪ {1/n : n ≥ 1}`. It is a subset
of the plane: horizontal segments at the heights `1/n` and at the height `0`.

This file proves:

* the set is compact;
* its covering numbers are at most `8 * r ^ (-3/2)`;
* at each point `(c, 0)` and for `θ < 1/2` the exponent of the two-scale count has the limit
  `1 + 1 / (2 (1 - θ))`;
* the set of the points at which the pointwise Assouad spectrum at `θ` is at least this number
  has Hausdorff dimension exactly `1`.

The theorem `dimH_setOf_le_assouadSpectrumAt` of `LevelSets.lean` gives the upper bound
`(s₀ - (1 - θ) γ) / θ` for the Hausdorff dimension of such a set. For `s₀ = 3/2` and
`γ = 1 + 1 / (2 (1 - θ))` this bound is equal to `1`. So the bound is attained.
-/
import Fractals.Pointwise.LevelSets
import Fractals.Pointwise.Necessity
import Fractals.Pointwise.Carpet

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-- The set `{0} ∪ {1/n : n ≥ 1}` in the line. -/
def harmonicSet : Set ℝ := {t | t = 0 ∨ ∃ n : ℕ, 0 < n ∧ t = 1 / (n : ℝ)}

/-- The product of the unit interval and `{0} ∪ {1/n}`: horizontal segments at the heights
`1/n` and at the height `0`. -/
def comb : Set (Fin 2 → ℝ) := {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ harmonicSet}

namespace Comb

/-! ### The set `{0} ∪ {1/n}` -/

/-- Each point of the set `{0} ∪ {1/n}` is between `0` and `1`. -/
theorem harmonicSet_subset_Icc : harmonicSet ⊆ Icc (0 : ℝ) 1 := by
  rintro t (rfl | ⟨n, hn, rfl⟩)
  · exact ⟨le_rfl, zero_le_one⟩
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (0 : ℝ) < n := by linarith
    exact ⟨by positivity, (div_le_one h0).mpr h1⟩

/-- The set `{0} ∪ {1/n}` is the range of the sequence `1/(n+1)` together with the limit `0`
of this sequence. -/
theorem harmonicSet_eq :
    harmonicSet = insert (0 : ℝ) (range fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
  ext t
  constructor
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact mem_insert _ _
    · refine mem_insert_of_mem _ ⟨n - 1, ?_⟩
      have e : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        have h := Nat.sub_add_cancel hn
        exact_mod_cast h
      show 1 / (((n - 1 : ℕ) : ℝ) + 1) = 1 / (n : ℝ)
      rw [e]
  · rintro (rfl | ⟨n, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨n + 1, Nat.succ_pos n, ?_⟩
      show 1 / ((n : ℝ) + 1) = 1 / ((n + 1 : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_one]

/-- The set `{0} ∪ {1/n}` is compact. -/
theorem harmonicSet_isCompact : IsCompact harmonicSet := by
  rw [harmonicSet_eq]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range

/-- The set `{0} ∪ {1/n}` is in the union of the interval `[0, 1/N]` and the points `1/(k+1)`
with `k < N`. -/
theorem harmonicSet_subset_union {N : ℕ} (hN : 0 < N) :
    harmonicSet ⊆ Icc (0 : ℝ) (0 + 1 / (N : ℝ)) ∪
      ⋃ k ∈ Finset.range N, ({1 / ((k : ℝ) + 1)} : Set ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rintro t (rfl | ⟨n, hn, rfl⟩)
  · exact Or.inl ⟨le_rfl, by positivity⟩
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rcases le_or_gt N n with h | h
    · refine Or.inl ⟨by positivity, ?_⟩
      rw [zero_add]
      exact one_div_le_one_div_of_le hNR (by exact_mod_cast h)
    · refine Or.inr (mem_iUnion₂.mpr ⟨n - 1, Finset.mem_range.mpr (by omega), ?_⟩)
      have e : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        have h := Nat.sub_add_cancel hn
        exact_mod_cast h
      rw [mem_singleton_iff, e]

/-! ### Covers in the line and their products -/

/-- An interval of the line of length `ℓ` is covered by `⌊ℓ / (2 r)⌋₊ + 1` intervals of radius
`r`. -/
theorem coveredBy_Icc (a ℓ : ℝ) {r : ℝ} (hr : 0 < r) :
    CoveredBy (Icc a (a + ℓ)) r (⌊ℓ / (2 * r)⌋₊ + 1) := by
  classical
  have h2r : 0 < 2 * r := by positivity
  refine ⟨(Finset.range (⌊ℓ / (2 * r)⌋₊ + 1)).image (fun j : ℕ => a + r + 2 * r * (j : ℝ)),
    Finset.card_image_le.trans (by rw [Finset.card_range]), ?_⟩
  intro t ht
  have ht0 : 0 ≤ (t - a) / (2 * r) := div_nonneg (by linarith [ht.1]) h2r.le
  have hle : (t - a) / (2 * r) ≤ ℓ / (2 * r) :=
    div_le_div_of_nonneg_right (by linarith [ht.2]) h2r.le
  have hjle : ⌊(t - a) / (2 * r)⌋₊ ≤ ⌊ℓ / (2 * r)⌋₊ := Nat.floor_le_floor hle
  have h1 : (⌊(t - a) / (2 * r)⌋₊ : ℝ) ≤ (t - a) / (2 * r) := Nat.floor_le ht0
  have h2 : (t - a) / (2 * r) < (⌊(t - a) / (2 * r)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ h2r] at h1
  rw [div_lt_iff₀ h2r] at h2
  refine mem_iUnion₂.mpr ⟨a + r + 2 * r * (⌊(t - a) / (2 * r)⌋₊ : ℝ),
    Finset.mem_image.mpr ⟨⌊(t - a) / (2 * r)⌋₊, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
  rw [mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith

/-- The set `{0} ∪ {1/n}` is covered by at most `4 m` intervals of radius `r`, when `m ≥ 1`
and `m² r ≥ 1`. -/
theorem coveredBy_harmonicSet {r m : ℝ} (hr : 0 < r) (hm : 1 ≤ m) (hmr : 1 ≤ m ^ 2 * r) :
    ∃ n : ℕ, CoveredBy harmonicSet r n ∧ (n : ℝ) ≤ 4 * m := by
  have hm0 : 0 < m := by linarith
  have hNm : m ≤ (⌈m⌉₊ : ℝ) := Nat.le_ceil m
  have hNm1 : (⌈m⌉₊ : ℝ) < m + 1 := Nat.ceil_lt_add_one hm0.le
  have hNpos : 0 < ⌈m⌉₊ := Nat.ceil_pos.mpr hm0
  have hNR : (0 : ℝ) < (⌈m⌉₊ : ℝ) := by exact_mod_cast hNpos
  have hpts : CoveredBy (⋃ k ∈ Finset.range ⌈m⌉₊, ({1 / ((k : ℝ) + 1)} : Set ℝ)) r ⌈m⌉₊ := by
    have h := CoveredBy.biUnion (Finset.range ⌈m⌉₊)
      (A := fun k : ℕ => ({1 / ((k : ℝ) + 1)} : Set ℝ)) (r := r) (n := 1)
      fun k _ => coveredBy_one_of_subset_closedBall
        (singleton_subset_iff.mpr (mem_closedBall_self hr.le))
    rwa [Finset.card_range, mul_one] at h
  refine ⟨⌊1 / (⌈m⌉₊ : ℝ) / (2 * r)⌋₊ + 1 + ⌈m⌉₊,
    ((coveredBy_Icc 0 _ hr).union hpts).subset (harmonicSet_subset_union hNpos),
    ?_⟩
  have h1 : (⌊1 / (⌈m⌉₊ : ℝ) / (2 * r)⌋₊ : ℝ) ≤ 1 / (⌈m⌉₊ : ℝ) / (2 * r) :=
    Nat.floor_le (by positivity)
  have h2 : 1 / (⌈m⌉₊ : ℝ) / (2 * r) ≤ m / 2 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hNm (mul_pos hm0 hr).le]
  push_cast
  linarith

/-- The product of a cover by `a` intervals and a cover by `b` intervals of the same radius is a
cover by `a * b` closed balls of the plane. -/
theorem coveredBy_prod {S T : Set ℝ} {r : ℝ} {a b : ℕ} (hS : CoveredBy S r a)
    (hT : CoveredBy T r b) : CoveredBy {p : Fin 2 → ℝ | p 0 ∈ S ∧ p 1 ∈ T} r (a * b) := by
  classical
  obtain ⟨F, hF, hSF⟩ := hS
  obtain ⟨G, hG, hTG⟩ := hT
  refine ⟨(F ×ˢ G).image (fun q : ℝ × ℝ => (![q.1, q.2] : Fin 2 → ℝ)), ?_, ?_⟩
  · calc ((F ×ˢ G).image (fun q : ℝ × ℝ => (![q.1, q.2] : Fin 2 → ℝ))).card
        ≤ (F ×ˢ G).card := Finset.card_image_le
      _ = F.card * G.card := Finset.card_product F G
      _ ≤ a * b := Nat.mul_le_mul hF hG
  · rintro p ⟨hp0, hp1⟩
    obtain ⟨s, hs, hps⟩ := mem_iUnion₂.mp (hSF hp0)
    obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.mp (hTG hp1)
    refine mem_iUnion₂.mpr ⟨![s, t],
      Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩, ?_⟩
    rw [mem_closedBall, Real.dist_eq] at hps hpt
    rw [mem_closedBall]
    exact Carpet.dist_le_of_abs hps hpt

/-! ### Powers of two -/

/-- The number `m = 2 ^ (u / 2)` and the radius `r = 2 ^ (-u)` satisfy `m² r = 1`. -/
theorem sq_mul_eq_one (u : ℝ) : ((2 : ℝ) ^ (u / 2)) ^ 2 * (2 : ℝ) ^ (-u) = 1 := by
  have e : u / 2 * ((2 : ℕ) : ℝ) + -u = 0 := by
    push_cast
    ring
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), e,
    Real.rpow_zero]

/-- The quotient of the two radii to the power `1 + 1 / (2 (1 - θ))`. -/
theorem div_rpow_exponent {θ : ℝ} (hθ : θ < 1) (u : ℝ) :
    ((2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u)) ^ (1 + 1 / (2 * (1 - θ))) =
      (2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u) * (2 : ℝ) ^ (u / 2) := by
  have h1 : 1 - θ ≠ 0 := by linarith
  rw [Dimensions.div_rpow_eq, Necessity.two_rpow_neg_div, ← Real.rpow_add (by norm_num)]
  congr 1
  field_simp

/-! ### The points of the base segment -/

/-- The points `(c, 0)` with `0 ≤ c ≤ 1` are in the set. -/
theorem base_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : (![c, 0] : Fin 2 → ℝ) ∈ comb :=
  ⟨hc, Or.inl rfl⟩

/-- The map `c ↦ (c, 0)` from the line to the plane keeps the distances. -/
theorem isometry_base : Isometry (fun c : ℝ => (![c, 0] : Fin 2 → ℝ)) := by
  refine Isometry.of_dist_eq fun a b => le_antisymm ?_ ?_
  · refine Carpet.dist_le_of_abs ?_ ?_
    · show |a - b| ≤ dist a b
      rw [Real.dist_eq]
    · show |(0 : ℝ) - 0| ≤ dist a b
      rw [sub_zero, abs_zero]
      exact dist_nonneg
  · have h := Carpet.abs_sub_le_dist (![a, 0] : Fin 2 → ℝ) ![b, 0] 0
    rwa [Carpet.vec_zero, Carpet.vec_zero, ← Real.dist_eq] at h

/-! ### The upper bound for the count near a point of the base segment -/

/-- The part of the set in the ball of radius `R = 2 ^ (-θ u)` about `(c, 0)` is covered by at
most `8 (R / r) 2 ^ (u / 2)` balls of radius `r = 2 ^ (-u)`. -/
theorem covNum_ball_le (c : ℝ) {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) :
    (covNum (comb ∩ closedBall ![c, 0] ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
      8 * ((2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u) * (2 : ℝ) ^ (u / 2)) := by
  have hrR : (2 : ℝ) ^ (-u) ≤ (2 : ℝ) ^ (-(θ * u)) := Dimensions.two_rpow_neg_le hθ hu
  have hm2 := sq_mul_eq_one u
  have hm1 : (1 : ℝ) ≤ (2 : ℝ) ^ (u / 2) := Real.one_le_rpow (by norm_num) (by linarith)
  set R : ℝ := (2 : ℝ) ^ (-(θ * u)) with hR
  set r : ℝ := (2 : ℝ) ^ (-u) with hr
  set m : ℝ := (2 : ℝ) ^ (u / 2) with hm
  have hr0 : 0 < r := by positivity
  have hR0 : 0 < R := by positivity
  obtain ⟨n, hn, hnm⟩ := coveredBy_harmonicSet hr0 hm1 hm2.ge
  have hI := coveredBy_Icc (c - R) (2 * R) hr0
  have hsub : comb ∩ closedBall ![c, 0] R ⊆
      {p : Fin 2 → ℝ | p 0 ∈ Icc (c - R) (c - R + 2 * R) ∧ p 1 ∈ harmonicSet} := by
    rintro p ⟨⟨-, hp1⟩, hpb⟩
    have h := Carpet.abs_sub_le_dist p ![c, 0] 0
    rw [Carpet.vec_zero] at h
    have h' := abs_le.mp (h.trans (mem_closedBall.mp hpb))
    exact ⟨⟨by linarith [h'.1], by linarith [h'.2]⟩, hp1⟩
  have hcov := covNum_le ((coveredBy_prod hI hn).subset hsub)
  have e : 2 * R / (2 * r) = R / r := by
    field_simp
  rw [e] at hcov
  have h1 : (⌊R / r⌋₊ : ℝ) ≤ R / r := Nat.floor_le (by positivity)
  have h2 : 1 ≤ R / r := (one_le_div hr0).mpr hrR
  calc (covNum (comb ∩ closedBall ![c, 0] R) r : ℝ)
      ≤ (((⌊R / r⌋₊ + 1) * n : ℕ) : ℝ) := by exact_mod_cast hcov
    _ = ((⌊R / r⌋₊ : ℝ) + 1) * (n : ℝ) := by
        push_cast
        ring
    _ ≤ 2 * (R / r) * (4 * m) :=
        mul_le_mul (by linarith) hnm (Nat.cast_nonneg n) (by positivity)
    _ = 8 * (R / r * m) := by ring

/-! ### The lower bound for the count near a point of the base segment -/

/-- Two different points `1/n` and `1/n'` with `n, n' < L` have a distance greater than `2 r`,
when `2 r L² ≤ 1`. -/
theorem two_mul_lt_abs_inv_sub {r : ℝ} (hr : 0 < r) {L n n' : ℕ}
    (hL : 2 * r * (L : ℝ) ^ 2 ≤ 1) (hn : 0 < n) (hn' : 0 < n') (hnL : n < L) (hn'L : n' < L)
    (hne : n ≠ n') : 2 * r < |1 / (n : ℝ) - 1 / (n' : ℝ)| := by
  wlog h : n < n' generalizing n n'
  · rw [abs_sub_comm]
    exact this hn' hn hn'L hnL hne.symm (lt_of_le_of_ne (not_lt.mp h) hne.symm)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn'R : (0 : ℝ) < n' := by exact_mod_cast hn'
  have h1 : (n : ℝ) + 1 ≤ n' := by exact_mod_cast h
  have h3 : (n : ℝ) * n' < (L : ℝ) ^ 2 := by
    rw [pow_two]
    exact mul_lt_mul'' (by exact_mod_cast hnL) (by exact_mod_cast hn'L) hnR.le hn'R.le
  have h4 : 2 * r * ((n : ℝ) * n') < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left h3 (by positivity)) hL
  have h5 : 1 / ((n : ℝ) * n') ≤ 1 / (n : ℝ) - 1 / (n' : ℝ) := by
    rw [div_sub_div _ _ hnR.ne' hn'R.ne', div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have h6 : 2 * r < 1 / ((n : ℝ) * n') := by
    rw [lt_div_iff₀ (by positivity)]
    exact h4
  exact lt_of_lt_of_le h6 (h5.trans (le_abs_self _))

/-- A product family of points with mutual distances greater than `2 r` in the part of the set
in the ball of radius `R` about `(c, 0)`. The first coordinates are `c (1 - R) + 3 r j` with
`j ≤ J`. The second coordinates are `1/n` with `n₁ ≤ n < L`. -/
theorem card_le_covNum_ball {c R r : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hR : R ≤ 1)
    {J n₁ L : ℕ} (hJ : 3 * r * (J : ℝ) ≤ R) (hn₁ : 0 < n₁) (hn₁R : 1 ≤ R * (n₁ : ℝ))
    (hL : 2 * r * (L : ℝ) ^ 2 ≤ 1) {n : ℕ}
    (hcov : CoveredBy (comb ∩ closedBall ![c, 0] R) r n) :
    (J + 1) * (L - n₁) ≤ covNum (comb ∩ closedBall ![c, 0] R) r := by
  have hR0 : 0 ≤ R := le_trans (by positivity) hJ
  have hn₁0 : (0 : ℝ) < n₁ := by exact_mod_cast hn₁
  let g : Fin (J + 1) × Fin (L - n₁) → Fin 2 → ℝ := fun i =>
    ![c * (1 - R) + 3 * r * ((i.1 : ℕ) : ℝ), 1 / ((n₁ + (i.2 : ℕ) : ℕ) : ℝ)]
  have hj : ∀ j : Fin (J + 1), 0 ≤ 3 * r * ((j : ℕ) : ℝ) ∧ 3 * r * ((j : ℕ) : ℝ) ≤ R := by
    intro j
    have h1 : ((j : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    exact ⟨by positivity, le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) hJ⟩
  have hk : ∀ k : Fin (L - n₁), 0 < 1 / ((n₁ + (k : ℕ) : ℕ) : ℝ) ∧
      1 / ((n₁ + (k : ℕ) : ℕ) : ℝ) ≤ R := by
    intro k
    have h1 : (n₁ : ℝ) ≤ ((n₁ + (k : ℕ) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n₁ k
    have h0 : (0 : ℝ) < ((n₁ + (k : ℕ) : ℕ) : ℝ) := by linarith
    refine ⟨one_div_pos.mpr h0, ?_⟩
    rw [div_le_iff₀ h0]
    nlinarith [mul_le_mul_of_nonneg_left h1 hR0]
  have hg : ∀ i, g i ∈ comb ∩ closedBall ![c, 0] R := by
    intro i
    obtain ⟨h1, h2⟩ := hj i.1
    obtain ⟨h3, h4⟩ := hk i.2
    have hcR : 0 ≤ c * R := mul_nonneg hc.1 hR0
    have hcR' : c * R ≤ R := mul_le_of_le_one_left hR0 hc.2
    have hcR'' : 0 ≤ (1 - R) * (1 - c) := mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hc.2)
    have hcR''' : 0 ≤ c * (1 - R) := mul_nonneg hc.1 (sub_nonneg.mpr hR)
    have hpos : 0 < n₁ + (i.2 : ℕ) := by omega
    refine ⟨⟨⟨?_, ?_⟩, Or.inr ⟨n₁ + (i.2 : ℕ), hpos, rfl⟩⟩, ?_⟩
    · show 0 ≤ c * (1 - R) + 3 * r * ((i.1 : ℕ) : ℝ)
      linarith
    · show c * (1 - R) + 3 * r * ((i.1 : ℕ) : ℝ) ≤ 1
      nlinarith
    · rw [mem_closedBall]
      refine Carpet.dist_le_of_abs ?_ ?_
      · show |c * (1 - R) + 3 * r * ((i.1 : ℕ) : ℝ) - c| ≤ R
        rw [abs_le]
        constructor <;> nlinarith
      · show |1 / ((n₁ + (i.2 : ℕ) : ℕ) : ℝ) - 0| ≤ R
        rw [sub_zero, abs_of_pos h3]
        exact h4
  have hsep : ∀ i j, i ≠ j → 2 * r < dist (g i) (g j) := by
    intro i j hij
    have hi := i.2.isLt
    have hj' := j.2.isLt
    by_cases h1 : i.1 = j.1
    · have h2 : i.2 ≠ j.2 := fun h => hij (Prod.ext h1 h)
      have h3 : n₁ + (i.2 : ℕ) ≠ n₁ + (j.2 : ℕ) := fun h => h2 (Fin.ext (by omega))
      have h4 := two_mul_lt_abs_inv_sub hr hL (n := n₁ + (i.2 : ℕ)) (n' := n₁ + (j.2 : ℕ))
        (by omega) (by omega) (by omega) (by omega) h3
      exact lt_of_lt_of_le h4 (Carpet.abs_sub_le_dist (g i) (g j) 1)
    · have h2 : (i.1 : ℕ) ≠ (j.1 : ℕ) := fun h => h1 (Fin.ext h)
      have h3 := Carpet.one_le_abs_natCast_sub h2
      have h4 := Carpet.abs_sub_le_dist (g i) (g j) 0
      have e : g i 0 - g j 0 = 3 * r * (((i.1 : ℕ) : ℝ) - ((j.1 : ℕ) : ℝ)) := by
        show c * (1 - R) + 3 * r * ((i.1 : ℕ) : ℝ) - (c * (1 - R) + 3 * r * ((j.1 : ℕ) : ℝ)) =
          3 * r * (((i.1 : ℕ) : ℝ) - ((j.1 : ℕ) : ℝ))
        ring
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * r)] at h4
      nlinarith
  have h := Carpet.card_le_covNum_of_separated hr.le g hg hsep hcov
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h

/-- For `θ < 1/2` and `u` large, each cover of the part of the set in the ball of radius
`R = 2 ^ (-θ u)` about `(c, 0)` by balls of radius `r = 2 ^ (-u)` has at least
`(1/12) (R / r) 2 ^ (u / 2)` balls. -/
theorem le_covNum_ball {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {θ u : ℝ} (hθ0 : 0 < θ)
    (hθ : θ < 1 / 2) (hu : 4 / (1 / 2 - θ) ≤ u) :
    1 / 12 * ((2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u) * (2 : ℝ) ^ (u / 2)) ≤
      (covNum (comb ∩ closedBall ![c, 0] ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) := by
  have hgap : 0 < 1 / 2 - θ := by linarith
  have hu0 : 0 < u := (div_pos (by norm_num) hgap).trans_le hu
  have hu4 : 4 ≤ u * (1 / 2 - θ) := by rwa [div_le_iff₀ hgap] at hu
  have hcov := Necessity.coveredBy_inter comb ![c, 0] (θ * u) u
  have hm2 := sq_mul_eq_one u
  have hR1 : (2 : ℝ) ^ (-(θ * u)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
  -- The number `2 ^ (u / 2)` is at least `16 / R`.
  have hmR : (16 : ℝ) ≤ (2 : ℝ) ^ (u / 2) * (2 : ℝ) ^ (-(θ * u)) := by
    rw [← Real.rpow_add (by norm_num)]
    calc (16 : ℝ) = (2 : ℝ) ^ ((4 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          norm_num
      _ ≤ (2 : ℝ) ^ (u / 2 + -(θ * u)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  set R : ℝ := (2 : ℝ) ^ (-(θ * u)) with hR
  set r : ℝ := (2 : ℝ) ^ (-u) with hr
  set m : ℝ := (2 : ℝ) ^ (u / 2) with hm
  have hr0 : 0 < r := by positivity
  have hR0 : 0 < R := by positivity
  have hm0 : 0 < m := by positivity
  -- The three numbers of the product family.
  have hJ1 : (⌊R / (3 * r)⌋₊ : ℝ) ≤ R / (3 * r) := Nat.floor_le (by positivity)
  have hJ2 : R / (3 * r) < (⌊R / (3 * r)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJ : 3 * r * (⌊R / (3 * r)⌋₊ : ℝ) ≤ R := by
    rw [le_div_iff₀ (by positivity)] at hJ1
    linarith
  have hn₁ : 0 < ⌈1 / R⌉₊ := Nat.ceil_pos.mpr (one_div_pos.mpr hR0)
  have hn1 : 1 / R ≤ (⌈1 / R⌉₊ : ℝ) := Nat.le_ceil _
  have hn2 : (⌈1 / R⌉₊ : ℝ) < 1 / R + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn₁R : 1 ≤ R * (⌈1 / R⌉₊ : ℝ) := by
    rw [div_le_iff₀ hR0] at hn1
    linarith
  have hL1 : (⌊m / 2⌋₊ : ℝ) ≤ m / 2 := Nat.floor_le (by positivity)
  have hL2 : m / 2 < (⌊m / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL : 2 * r * (⌊m / 2⌋₊ : ℝ) ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg ⌊m / 2⌋₊) hL1 2
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * r)]
  have hcard := card_le_covNum_ball hc hr0 hR1 hJ hn₁ hn₁R hL hcov
  -- The number of the second coordinates is at least `m / 4`.
  have hM : m / 4 ≤ ((⌊m / 2⌋₊ - ⌈1 / R⌉₊ : ℕ) : ℝ) := by
    have h1 : ⌊m / 2⌋₊ ≤ (⌊m / 2⌋₊ - ⌈1 / R⌉₊) + ⌈1 / R⌉₊ := by omega
    have h2 : (⌊m / 2⌋₊ : ℝ) ≤ ((⌊m / 2⌋₊ - ⌈1 / R⌉₊ : ℕ) : ℝ) + (⌈1 / R⌉₊ : ℝ) := by
      exact_mod_cast h1
    have h3 : 1 ≤ 1 / R := (one_le_div hR0).mpr hR1
    have h4 : 16 * (1 / R) ≤ m := by
      rw [mul_one_div, div_le_iff₀ hR0]
      exact hmR
    linarith
  calc 1 / 12 * (R / r * m) = R / (3 * r) * (m / 4) := by ring
    _ ≤ ((⌊R / (3 * r)⌋₊ : ℝ) + 1) * ((⌊m / 2⌋₊ - ⌈1 / R⌉₊ : ℕ) : ℝ) :=
        mul_le_mul hJ2.le hM (by positivity) (by positivity)
    _ = (((⌊R / (3 * r)⌋₊ + 1) * (⌊m / 2⌋₊ - ⌈1 / R⌉₊) : ℕ) : ℝ) := by
        push_cast
        ring
    _ ≤ (covNum (comb ∩ closedBall ![c, 0] R) r : ℝ) := by exact_mod_cast hcard

end Comb

open Comb

/-! ### The main statements -/

theorem comb_isCompact : IsCompact comb := by
  have h1 : IsClosed ((fun p : Fin 2 → ℝ => p 0) ⁻¹' Icc (0 : ℝ) 1) :=
    isClosed_Icc.preimage (continuous_apply 0)
  have h2 : IsClosed ((fun p : Fin 2 → ℝ => p 1) ⁻¹' harmonicSet) :=
    harmonicSet_isCompact.isClosed.preimage (continuous_apply 1)
  have hclosed : IsClosed comb := h1.inter h2
  refine (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset hclosed ?_
  rintro p ⟨hp0, hp1⟩
  have hp1' := harmonicSet_subset_Icc hp1
  rw [mem_closedBall]
  refine Carpet.dist_le_of_abs ?_ ?_
  · rw [Pi.zero_apply, sub_zero, abs_le]
    exact ⟨by linarith [hp0.1], hp0.2⟩
  · rw [Pi.zero_apply, sub_zero, abs_le]
    exact ⟨by linarith [hp1'.1], hp1'.2⟩

/-- Box counting: at most `C r^(-3/2)` balls. -/
theorem comb_covNum_le : ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
    (covNum comb r : ℝ) ≤ C * r ^ (-(3 / 2 : ℝ)) := by
  refine ⟨8, fun r hr hr1 => ?_⟩
  have hm1 : 1 ≤ r ^ (-(1 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by norm_num)
  have hm2 : (r ^ (-(1 / 2 : ℝ))) ^ 2 * r = 1 := by
    have e : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by
      push_cast
      ring
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, e, Real.rpow_neg_one,
      inv_mul_cancel₀ hr.ne']
  have h3 : r ^ (-(3 / 2 : ℝ)) = r ^ (-(1 / 2 : ℝ)) * r⁻¹ := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]
    congr 1
    norm_num
  set m : ℝ := r ^ (-(1 / 2 : ℝ)) with hm
  obtain ⟨n, hn, hnm⟩ := coveredBy_harmonicSet hr hm1 hm2.ge
  have hI : CoveredBy (Icc (0 : ℝ) 1) r (⌊1 / (2 * r)⌋₊ + 1) := by
    have h := coveredBy_Icc (0 : ℝ) 1 hr
    rwa [zero_add] at h
  have hcov : covNum comb r ≤ (⌊1 / (2 * r)⌋₊ + 1) * n := covNum_le (coveredBy_prod hI hn)
  have h1 : (⌊1 / (2 * r)⌋₊ : ℝ) ≤ 1 / (2 * r) := Nat.floor_le (by positivity)
  have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
  have e : 1 / (2 * r) = r⁻¹ / 2 := by
    field_simp
  have hmr : 0 ≤ m * r⁻¹ := by positivity
  calc (covNum comb r : ℝ) ≤ (((⌊1 / (2 * r)⌋₊ + 1) * n : ℕ) : ℝ) := by exact_mod_cast hcov
    _ = ((⌊1 / (2 * r)⌋₊ : ℝ) + 1) * (n : ℝ) := by
        push_cast
        ring
    _ ≤ 3 / 2 * r⁻¹ * (4 * m) :=
        mul_le_mul (by linarith) hnm (Nat.cast_nonneg n) (by positivity)
    _ ≤ 8 * r ^ (-(3 / 2 : ℝ)) := by
        rw [h3]
        linarith

/-- At each point `(c, 0)` and for `θ < 1/2` the exponent has the limit `1 + 1/(2(1-θ))`. -/
theorem comb_tendsto_scaleExponent {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (scaleExponent comb ![c, 0] θ) atTop (𝓝 (1 + 1 / (2 * (1 - θ)))) := by
  obtain ⟨hθ0, hθ2⟩ := hθ
  have hθ1 : θ < 1 := by linarith
  have hlim : ∀ C : ℝ, Tendsto
      (fun u : ℝ => 1 + 1 / (2 * (1 - θ)) + Real.logb 2 C / (1 - θ) / u) atTop
      (𝓝 (1 + 1 / (2 * (1 - θ)))) := by
    intro C
    have h := (tendsto_const_nhds (x := 1 + 1 / (2 * (1 - θ))) (f := atTop)).add
      ((tendsto_const_nhds (x := Real.logb 2 C / (1 - θ))).div_atTop tendsto_id)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (1 / 12)) (hlim 8) ?_ ?_
  · filter_upwards [eventually_ge_atTop (4 / (1 / 2 - θ))] with u hu
    have hu0 : 0 < u := (div_pos (by norm_num) (by linarith)).trans_le hu
    refine Dimensions.le_scaleExponent_of_le_count hθ1 hu0 (by norm_num) ?_
    rw [div_rpow_exponent hθ1]
    exact le_covNum_ball hc hθ0 hθ2 hu
  · filter_upwards [eventually_gt_atTop 0] with u hu
    refine Dimensions.scaleExponent_le_of_count_le (base_mem hc) hθ1 hu ?_
    rw [div_rpow_exponent hθ1]
    exact covNum_ball_le c hθ1.le hu.le

/-- The bound of `dimH_setOf_le_assouadSpectrumAt` for `s₀ = 3/2` and
`γ = 1 + 1/(2(1-θ))` is equal to 1. So the bound is attained. -/
theorem comb_bound_eq {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ((3 / 2 : ℝ) - (1 - θ) * (1 + 1 / (2 * (1 - θ)))) / θ = 1 := by
  obtain ⟨hθ0, hθ2⟩ := hθ
  have h1 : 1 - θ ≠ 0 := by linarith
  have h2 : θ ≠ 0 := hθ0.ne'
  field_simp
  ring

/-- The level set has Hausdorff dimension exactly 1. -/
theorem comb_dimH_levelSet {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    dimH {x | x ∈ comb ∧ 1 + 1 / (2 * (1 - θ)) ≤ assouadSpectrumAt comb x θ} = 1 := by
  have hθ' : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ.1, by linarith [hθ.2]⟩
  refine le_antisymm ?_ ?_
  · -- The upper bound is the theorem of `LevelSets.lean`.
    obtain ⟨C, hC⟩ := comb_covNum_le
    have h := dimH_setOf_le_assouadSpectrumAt comb comb_isCompact.isBounded (s₀ := 3 / 2) hC
      (γ := 1 + 1 / (2 * (1 - θ))) hθ'
    rwa [comb_bound_eq hθ, ENNReal.ofReal_one] at h
  · -- The level set contains the base segment, and the base segment has dimension `1`.
    have hsub : (fun c : ℝ => (![c, 0] : Fin 2 → ℝ)) '' Icc (0 : ℝ) 1 ⊆
        {x | x ∈ comb ∧ 1 + 1 / (2 * (1 - θ)) ≤ assouadSpectrumAt comb x θ} := by
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨base_mem hc,
        (assouadSpectrumAt_eq_of_tendsto (comb_tendsto_scaleExponent hc hθ)).ge⟩
    have hdim : dimH (Icc (0 : ℝ) 1) = 1 := by
      have h := Real.dimH_of_nonempty_interior (s := Icc (0 : ℝ) 1)
        (by rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one)
      rwa [Module.finrank_self, Nat.cast_one] at h
    calc (1 : ENNReal) = dimH (Icc (0 : ℝ) 1) := hdim.symm
      _ = dimH ((fun c : ℝ => (![c, 0] : Fin 2 → ℝ)) '' Icc (0 : ℝ) 1) :=
          (isometry_base.dimH_image _).symm
      _ ≤ dimH {x | x ∈ comb ∧ 1 + 1 / (2 * (1 - θ)) ≤ assouadSpectrumAt comb x θ} :=
          dimH_mono hsub

end Fractals.Pointwise
