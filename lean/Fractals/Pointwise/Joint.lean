/-
A lower spectrum and an upper spectrum together.

If `ψ` and `φ` both satisfy the two conditions of `Exact.lean` and `ψ ≤ φ`, then one compact
countable set has the pointwise lower spectrum `ψ` and the pointwise Assouad spectrum `φ` at the
point `0`.

The set is a union `K₁ ∪ K₂`. The exponent of `K₁` has the limit `ψ θ` (the theorem of
`Exact.lean`). The set `K₂` is the set of gadgets of `Exact.lean` for the function `φ`, with
gadgets only at the levels `(j + 2)!`. At the scales that fit these levels the set `K₂` gives the
exponent `φ θ`. Between these levels there are scales at which the part of `K₂` in the large
ball lies in one small ball; there the exponent of the union is the exponent of `K₁`.

The helper lemmas are in the namespace `Joint`.
-/
import Fractals.Pointwise.Exact
import Fractals.Pointwise.Necessity

open Set Filter Topology Metric

namespace Fractals.Pointwise

namespace Joint

/-! ### The exponent of a union -/

section Union

variable {d : ℕ}

/-- The count of a union is at most the sum of the two counts. -/
theorem covNum_union_le (A B : Set (Fin d → ℝ)) (x : Fin d → ℝ) (s u : ℝ) :
    covNum ((A ∪ B) ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u)) ≤
      covNum (A ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u)) +
        covNum (B ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u)) := by
  rw [union_inter_distrib_right]
  exact covNum_le ((coveredBy_covNum (Necessity.coveredBy_inter A x s u)).union
    (coveredBy_covNum (Necessity.coveredBy_inter B x s u)))

/-- The exponent is the logarithm of the count, divided by `u` and then by `1 - θ`. -/
theorem scaleExponent_eq_div (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) (θ u : ℝ) :
    scaleExponent K x θ u =
      Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) / u /
        (1 - θ) := by
  unfold scaleExponent
  rw [div_div]

/-- The exponent does not decrease when the set becomes larger. -/
theorem scaleExponent_mono {A B : Set (Fin d → ℝ)} (hAB : A ⊆ B) {x : Fin d → ℝ} (hx : x ∈ A)
    {θ : ℝ} (hθ : θ < 1) {u : ℝ} (hu : 0 ≤ u) :
    scaleExponent A x θ u ≤ scaleExponent B x θ u := by
  have h1 := covNum_mono (inter_subset_inter_left (closedBall x ((2 : ℝ) ^ (-(θ * u)))) hAB)
    (Necessity.coveredBy_inter B x (θ * u) u)
  have h2 : (covNum (A ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
      covNum (B ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) := Nat.cast_le.mpr h1
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (lt_of_lt_of_le one_pos (Necessity.one_le_covNum hx (θ * u) u)) h2
  unfold scaleExponent
  exact div_le_div_of_nonneg_right h3 (mul_nonneg hu (by linarith))

/-- The pointwise lower spectrum does not decrease when the set becomes larger. -/
theorem lowerSpectrumAt_mono {A K : Set (Fin d → ℝ)} (hAK : A ⊆ K) {x : Fin d → ℝ}
    (hx : x ∈ A) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    lowerSpectrumAt A x θ ≤ lowerSpectrumAt K x θ := by
  unfold lowerSpectrumAt
  exact liminf_le_liminf
    ((eventually_ge_atTop 0).mono fun u hu => scaleExponent_mono hAK hx hθ.2 hu)
    (Necessity.isBoundedUnder_ge_scaleExponent hx hθ.2)
    (Necessity.isBoundedUnder_le_scaleExponent (hAK hx) hθ.2).isCoboundedUnder_ge

/-- If the exponent of a subset is frequently at least `c`, then the pointwise Assouad spectrum
of the set is at least `c`. -/
theorem le_assouadSpectrumAt_of_frequently {A K : Set (Fin d → ℝ)} (hAK : A ⊆ K)
    {x : Fin d → ℝ} (hx : x ∈ A) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {c : ℝ}
    (h : ∃ᶠ u in atTop, c ≤ scaleExponent A x θ u) : c ≤ assouadSpectrumAt K x θ := by
  unfold assouadSpectrumAt
  refine le_limsup_of_frequently_le ?_ (Necessity.isBoundedUnder_le_scaleExponent (hAK hx) hθ.2)
  refine (h.and_eventually (eventually_ge_atTop 0)).mono ?_
  rintro u ⟨hu, hu0⟩
  exact hu.trans (scaleExponent_mono hAK hx hθ.2 hu0)

/-- If the exponents of two sets are eventually at most `c`, then the pointwise Assouad spectrum
of the union is at most `c`. -/
theorem assouadSpectrumAt_union_le {A B : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hxA : x ∈ A)
    (hxB : x ∈ B) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {c : ℝ}
    (hA : ∀ᶠ u in atTop, scaleExponent A x θ u ≤ c)
    (hB : ∀ᶠ u in atTop, scaleExponent B x θ u ≤ c) :
    assouadSpectrumAt (A ∪ B) x θ ≤ c := by
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  have hx : x ∈ A ∪ B := Or.inl hxA
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hlim : Tendsto (fun u : ℝ => 1 / (1 - θ) / u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hev := hlim.eventually_lt_const hδ
  unfold assouadSpectrumAt
  refine limsup_le_of_le
    (Necessity.isBoundedUnder_ge_scaleExponent hx hθ.2).isCoboundedUnder_le ?_
  filter_upwards [hA, hB, hev, eventually_gt_atTop 0] with u huA huB hu1 hu0
  have hpos : 0 < u * (1 - θ) := mul_pos hu0 h1θ
  have hNA := Necessity.one_le_covNum hxA (θ * u) u
  have hNB := Necessity.one_le_covNum hxB (θ * u) u
  have hN := Necessity.one_le_covNum hx (θ * u) u
  have hle := (Nat.cast_le (α := ℝ)).mpr (covNum_union_le A B x (θ * u) u)
  push_cast at hle
  unfold scaleExponent at huA huB ⊢
  have hA' := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (lt_of_lt_of_le one_pos hNA)).mp ((div_le_iff₀ hpos).mp huA)
  have hB' := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (lt_of_lt_of_le one_pos hNB)).mp ((div_le_iff₀ hpos).mp huB)
  rw [div_le_iff₀ hpos, Real.logb_le_iff_le_rpow (by norm_num) (lt_of_lt_of_le one_pos hN)]
  have h5 : (2 : ℝ) ^ (c * (u * (1 - θ)) + 1) ≤ (2 : ℝ) ^ ((c + δ) * (u * (1 - θ))) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h6 : 1 / (1 - θ) / u < δ := hu1
    rw [div_div, div_lt_iff₀ (mul_pos h1θ hu0)] at h6
    nlinarith
  have h6 : (2 : ℝ) ^ (c * (u * (1 - θ)) + 1) = 2 * (2 : ℝ) ^ (c * (u * (1 - θ))) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  linarith

/-- If the exponent of `A` has the limit `L` and, at arbitrarily large scales `u`, the part of
`B` in the ball of radius `2 ^ (-θ u)` lies in one ball of radius `2 ^ (-u)`, then the pointwise
lower spectrum of the union is at most `L`. -/
theorem lowerSpectrumAt_union_le {A B : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hxA : x ∈ A)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {L : ℝ}
    (hA : Tendsto (scaleExponent A x θ) atTop (𝓝 L))
    (hB : ∃ᶠ u : ℝ in atTop,
      B ∩ closedBall x ((2 : ℝ) ^ (-(θ * u))) ⊆ closedBall x ((2 : ℝ) ^ (-u))) :
    lowerSpectrumAt (A ∪ B) x θ ≤ L := by
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  have hx : x ∈ A ∪ B := Or.inl hxA
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hδ2 : 0 < δ / 2 := by linarith
  have hlim : Tendsto (fun u : ℝ => 1 / (1 - θ) / u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hev1 := hlim.eventually_lt_const hδ2
  have hev2 := hA.eventually_lt_const (show L < L + δ / 2 by linarith)
  unfold lowerSpectrumAt
  refine liminf_le_of_frequently_le ?_ (Necessity.isBoundedUnder_ge_scaleExponent hx hθ.2)
  refine (hB.and_eventually (hev1.and (hev2.and (eventually_gt_atTop 0)))).mono ?_
  rintro u ⟨hsub, hu1, hu2, hu0⟩
  have hpos : 0 < u * (1 - θ) := mul_pos hu0 h1θ
  have hNA := Necessity.one_le_covNum hxA (θ * u) u
  have hN := Necessity.one_le_covNum hx (θ * u) u
  have hNB : covNum (B ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) ≤ 1 :=
    covNum_le (coveredBy_one_of_subset_closedBall hsub)
  have hle := (Nat.cast_le (α := ℝ)).mpr
    ((covNum_union_le A B x (θ * u) u).trans (Nat.add_le_add_left hNB _))
  push_cast at hle
  have hle' : (covNum ((A ∪ B) ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
      2 * covNum (A ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) := by linarith
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (lt_of_lt_of_le one_pos hN) hle'
  rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at hlog
  have h4 := div_le_div_of_nonneg_right hlog hpos.le
  unfold scaleExponent at hu2 ⊢
  have h3 : (1 + Real.logb 2 (covNum (A ∩ closedBall x ((2 : ℝ) ^ (-(θ * u))))
      ((2 : ℝ) ^ (-u)))) / (u * (1 - θ)) =
      Real.logb 2 (covNum (A ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) /
        (u * (1 - θ)) + 1 / (1 - θ) / u := by
    field_simp
    ring
  linarith

end Union

/-! ### The sparse levels -/

section Sparse

/-- The sparse levels: `sparseLevel j = (j + 2)!`. -/
def sparseLevel (j : ℕ) : ℕ := (j + 2).factorial

/-- The sparse choice of gadgets: the gadget `(k, m)` is present when `m = sparseLevel j` for a
number `j` whose first component is `k`. -/
def sparseSelector (k m : ℕ) : Prop := ∃ j, m = sparseLevel j ∧ (Nat.unpair j).1 = k

theorem le_sparseLevel (j : ℕ) : j ≤ sparseLevel j :=
  (Nat.le_add_right j 2).trans (Nat.self_le_factorial _)

theorem two_le_sparseLevel (j : ℕ) : 2 ≤ sparseLevel j :=
  (Nat.le_add_left 2 j).trans (Nat.self_le_factorial _)

theorem sparseLevel_mono : Monotone sparseLevel :=
  fun _ _ hij => Nat.factorial_le (Nat.add_le_add_right hij 2)

/-- The next sparse level is much larger: `(j + 3) * sparseLevel j ≤ sparseLevel i` for
`j < i`. -/
theorem mul_sparseLevel_le {i j : ℕ} (hij : j < i) : (j + 3) * sparseLevel j ≤ sparseLevel i := by
  have h1 : sparseLevel (j + 1) ≤ sparseLevel i := sparseLevel_mono hij
  have h2 : sparseLevel (j + 1) = (j + 3) * sparseLevel j := Nat.factorial_succ (j + 2)
  rw [← h2]
  exact h1

/-- Every index has gadgets at arbitrarily large levels. -/
theorem exists_sparseSelector (k M : ℕ) : ∃ m, M ≤ m ∧ sparseSelector k m :=
  ⟨sparseLevel (Nat.pair k M), (Nat.right_le_pair k M).trans (le_sparseLevel _), Nat.pair k M,
    rfl, by rw [Nat.unpair_pair]⟩

variable {d : ℕ} [NeZero d]

/-- A quiet scale. For `j ≥ 2 / θ` and `u = (sparseLevel j + 2) / θ`, the part of the sparse set
in the ball of radius `2 ^ (-θ u)` lies in the ball of radius `2 ^ (-u)`. -/
theorem gadgetSet_sparse_inter_subset (a b : ℕ → ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {j : ℕ}
    (hj : 2 / θ ≤ j) :
    gadgetSet d a b sparseSelector ∩
        closedBall 0 ((2 : ℝ) ^ (-(θ * (((sparseLevel j : ℝ) + 2) / θ)))) ⊆
      closedBall 0 ((2 : ℝ) ^ (-(((sparseLevel j : ℝ) + 2) / θ))) := by
  have hθ0 := hθ.1
  have e : θ * (((sparseLevel j : ℝ) + 2) / θ) = (sparseLevel j : ℝ) + 2 := by
    field_simp
  rw [e]
  rintro y ⟨hy, hyball⟩
  rw [mem_closedBall_zero_iff] at hyball ⊢
  rcases hy with hy0 | ⟨k, m, hk, -, ⟨i, hmi, -⟩, hyG⟩
  · rw [mem_singleton_iff.mp hy0, norm_zero]
    positivity
  · -- The level `m` of the gadget is above `sparseLevel j`.
    have h1 := gadget_le_norm hyG
    have h2 : (sparseLevel j : ℝ) + 1 ≤ m := by
      have h3 : (2 : ℝ) ^ (-(m : ℝ) - 1) ≤ (2 : ℝ) ^ (-((sparseLevel j : ℝ) + 2)) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one]
        linarith
      have h4 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h3
      linarith
    have h5 : sparseLevel j + 1 ≤ m := by exact_mod_cast h2
    have hji : j < i := by
      by_contra hcon
      have h6 := sparseLevel_mono (not_lt.mp hcon)
      omega
    -- So the level is at least `(j + 3) * sparseLevel j`, which is at least `u`.
    have h6 : (j + 3) * sparseLevel j ≤ m := by
      rw [hmi]
      exact mul_sparseLevel_le hji
    have h6' : ((j : ℝ) + 3) * sparseLevel j ≤ m := by exact_mod_cast h6
    have hT2 : (2 : ℝ) ≤ sparseLevel j := by exact_mod_cast two_le_sparseLevel j
    have hjθ : 2 ≤ (j : ℝ) * θ := (div_le_iff₀ hθ0).mp hj
    have h7 : ((sparseLevel j : ℝ) + 2) / θ ≤ m := by
      rw [div_le_iff₀ hθ0]
      nlinarith [mul_le_mul_of_nonneg_right h6' hθ0.le,
        mul_le_mul_of_nonneg_right hjθ (by linarith : (0 : ℝ) ≤ sparseLevel j),
        mul_nonneg (by linarith : (0 : ℝ) ≤ sparseLevel j) hθ0.le]
    have h8 := gadget_norm_lt hk hyG
    have h9 : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(((sparseLevel j : ℝ) + 2) / θ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith

/-- There are quiet scales arbitrarily far out. -/
theorem frequently_gadgetSet_sparse_inter_subset (a b : ℕ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ᶠ u : ℝ in atTop, gadgetSet d a b sparseSelector ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u))) ⊆
      closedBall 0 ((2 : ℝ) ^ (-u)) := by
  rw [frequently_atTop]
  intro U
  obtain ⟨j, hj⟩ := exists_nat_ge (max U (2 / θ))
  refine ⟨((sparseLevel j : ℝ) + 2) / θ, ?_,
    gadgetSet_sparse_inter_subset a b hθ ((le_max_right _ _).trans hj)⟩
  have h1 : (j : ℝ) ≤ sparseLevel j := by exact_mod_cast le_sparseLevel j
  have h2 : (sparseLevel j : ℝ) + 2 ≤ ((sparseLevel j : ℝ) + 2) / θ := by
    rw [le_div_iff₀ hθ.1]
    nlinarith [hθ.2]
  have h3 := (le_max_left U (2 / θ)).trans hj
  show U ≤ ((sparseLevel j : ℝ) + 2) / θ
  linarith

end Sparse

/-! ### The exponent of a set of gadgets -/

section Gadgets

variable {d : ℕ} [NeZero d] {h : ℝ → ℝ} {a : ℕ → ℝ} {S : ℕ → ℕ → Prop}

/-- For every choice of gadgets, the exponent is eventually at most `c` when
`h θ < c * (1 - θ)`. -/
theorem eventually_scaleExponent_gadgetSet_le
    (hh : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ h θ ∧ h θ ≤ d * (1 - θ)) (h1 : AntitoneOn h (Ioo 0 1))
    (h2 : AntitoneOn (fun θ : ℝ => ((d : ℝ) - h θ) / θ) (Ioo 0 1)) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {c : ℝ} (hc : h θ < c * (1 - θ)) :
    ∀ᶠ u : ℝ in atTop, scaleExponent (gadgetSet d a (gadgetB d h a) S) 0 θ u ≤ c := by
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  filter_upwards [eventually_logb_covNum_gadgetSet_div_lt (a := a) (S := S) hh h1 h2 hθ hc]
    with u hu
  rw [scaleExponent_eq_div]
  exact (div_le_iff₀ h1θ).mpr hu.le

/-- If every index has gadgets at arbitrarily large levels, then the logarithm of the two-scale
count divided by `u` is frequently above every number below `h θ`. -/
theorem frequently_lt_logb_covNum_gadgetSet_div (ha : ∀ q : ℚ, ∃ k, a k = (q : ℝ))
    (hh : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ h θ ∧ h θ ≤ d * (1 - θ)) (h1 : AntitoneOn h (Ioo 0 1))
    (hS : ∀ k M, ∃ m, M ≤ m ∧ S k m) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {c : ℝ}
    (hc : c < h θ) :
    ∃ᶠ u : ℝ in atTop,
      c < Real.logb 2 (covNum (gadgetSet d a (gadgetB d h a) S ∩
        closedBall 0 ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) / u := by
  by_cases hc0 : c < 0
  · -- The count is at least 1, so the quotient is not negative.
    refine ((eventually_gt_atTop (0 : ℝ)).mono fun u hu => ?_).frequently
    have h3 := Necessity.logb_covNum_nonneg (zero_mem_gadgetSet d a (gadgetB d h a) S) (θ * u) u
    have h5 := div_nonneg h3 hu.le
    linarith
  · have hpos : 0 < h θ := lt_of_le_of_lt (not_lt.mp hc0) hc
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (h θ - c) / 2 := ⟨_, rfl⟩
    have hεpos : 0 < ε := by
      rw [hε]
      linarith
    obtain ⟨k, hk, hkθ, hprof⟩ := exists_gadgetProfile_ge ha hh h1 hθ hpos hεpos
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (d : ℝ) * (1 / gadgetB d h a k + 4) := ⟨_, rfl⟩
    rw [frequently_atTop]
    intro U
    -- A level `m` of the index `k` that is large enough; the scale is `u = m / θ`.
    obtain ⟨m, hmM, hSm⟩ :=
      hS k (max (gadgetLevel a (gadgetB d h a) k) (⌈max U (C / ε)⌉₊ + 1))
    have hm1 : gadgetLevel a (gadgetB d h a) k ≤ m := (le_max_left _ _).trans hmM
    have hm2 : ⌈max U (C / ε)⌉₊ + 1 ≤ m := (le_max_right _ _).trans hmM
    have hm3 : max U (C / ε) + 1 ≤ m := by
      have h3 : max U (C / ε) ≤ ⌈max U (C / ε)⌉₊ := Nat.le_ceil _
      have h4 : ((⌈max U (C / ε)⌉₊ + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hm2
      push_cast at h4
      linarith
    have hmpos : (0 : ℝ) < m := by
      have h3 : 1 ≤ m := (Nat.le_add_left 1 _).trans hm2
      exact_mod_cast h3
    have hθ0 := hθ.1
    have hu0 : 0 < (m : ℝ) / θ := div_pos hmpos hθ0
    have hum : (m : ℝ) ≤ (m : ℝ) / θ := by
      rw [le_div_iff₀ hθ0]
      nlinarith [hθ.2]
    refine ⟨(m : ℝ) / θ, by linarith [le_max_left U (C / ε)], ?_⟩
    have hmax : max (a k) θ = θ := max_eq_right hkθ.le
    have e : ⌈max (a k) θ * ((m : ℝ) / θ)⌉₊ = m := by
      have e1 : max (a k) θ * ((m : ℝ) / θ) = m := by
        rw [hmax]
        field_simp
      rw [e1]
      exact Nat.ceil_natCast m
    have hlb := le_logb_covNum_gadgetSet (d := d) (S := S) (θ := θ) (u := (m : ℝ) / θ) hk hu0
      (by rw [e]; exact hm1) (by rw [e]; exact hSm)
    rw [hmax] at hlb
    rw [lt_div_iff₀ hu0]
    have h7 : (m : ℝ) / θ * (h θ - ε) ≤
        (m : ℝ) / θ * ((d : ℝ) * (1 - θ / gadgetB d h a k)) :=
      mul_le_mul_of_nonneg_left hprof hu0.le
    have h8 : C < (m : ℝ) / θ * ε := by
      have h9 : C / ε < (m : ℝ) / θ := by linarith [le_max_right U (C / ε)]
      rwa [div_lt_iff₀ hεpos] at h9
    have h10 : (m : ℝ) / θ * (h θ - ε) - c * ((m : ℝ) / θ) = (m : ℝ) / θ * ε := by
      rw [hε]
      ring
    have h11 : (d : ℝ) * ((m : ℝ) / θ * (1 - θ / gadgetB d h a k) - 1 / gadgetB d h a k - 4) =
        (m : ℝ) / θ * ((d : ℝ) * (1 - θ / gadgetB d h a k)) - C := by
      rw [hC]
      ring
    linarith

/-- If every index has gadgets at arbitrarily large levels, then the exponent is frequently
above `c` when `c * (1 - θ) < h θ`. -/
theorem frequently_lt_scaleExponent_gadgetSet (ha : ∀ q : ℚ, ∃ k, a k = (q : ℝ))
    (hh : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ h θ ∧ h θ ≤ d * (1 - θ)) (h1 : AntitoneOn h (Ioo 0 1))
    (hS : ∀ k M, ∃ m, M ≤ m ∧ S k m) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {c : ℝ}
    (hc : c * (1 - θ) < h θ) :
    ∃ᶠ u : ℝ in atTop, c < scaleExponent (gadgetSet d a (gadgetB d h a) S) 0 θ u := by
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  refine (frequently_lt_logb_covNum_gadgetSet_div ha hh h1 hS hθ hc).mono fun u hu => ?_
  rw [scaleExponent_eq_div]
  exact (lt_div_iff₀ h1θ).mpr hu

/-- The second part of the set. For a function `φ` with the two conditions there is a compact
countable set `K₂` that contains `0`, whose exponent is eventually at most every number above
`φ θ` and frequently above every number below `φ θ`, and that has quiet scales: at arbitrarily
large scales `u` the part of `K₂` in the ball of radius `2 ^ (-θ u)` lies in the ball of radius
`2 ^ (-u)`. -/
theorem exists_sparse_part (d : ℕ) [NeZero d] (φ : ℝ → ℝ)
    (hφ : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ φ θ ∧ φ θ ≤ d)
    (hφ1 : AntitoneOn (fun θ : ℝ => (1 - θ) * φ θ) (Ioo 0 1))
    (hφ2 : AntitoneOn (fun θ : ℝ => ((d : ℝ) - (1 - θ) * φ θ) / θ) (Ioo 0 1)) :
    ∃ K₂ : Set (Fin d → ℝ), IsCompact K₂ ∧ K₂.Countable ∧ (0 : Fin d → ℝ) ∈ K₂ ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1,
        (∀ c, φ θ < c → ∀ᶠ u in atTop, scaleExponent K₂ 0 θ u ≤ c) ∧
        (∀ c, c < φ θ → ∃ᶠ u in atTop, c < scaleExponent K₂ 0 θ u) ∧
        ∃ᶠ u : ℝ in atTop,
          K₂ ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u))) ⊆ closedBall 0 ((2 : ℝ) ^ (-u)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have ha : ∀ q : ℚ, ∃ k, (fun k : ℕ => ((e k : ℚ) : ℝ)) k = (q : ℝ) := by
    intro q
    obtain ⟨k, hk⟩ := he q
    exact ⟨k, by simp [hk]⟩
  have hh : ∀ θ ∈ Ioo (0 : ℝ) 1,
      0 ≤ (fun θ : ℝ => (1 - θ) * φ θ) θ ∧ (fun θ : ℝ => (1 - θ) * φ θ) θ ≤ d * (1 - θ) := by
    intro θ hθ
    have h3 := hφ θ hθ
    have h4 : 0 < 1 - θ := by linarith [hθ.2]
    exact ⟨mul_nonneg h4.le h3.1, by nlinarith [h3.2]⟩
  refine ⟨gadgetSet d (fun k : ℕ => ((e k : ℚ) : ℝ))
      (gadgetB d (fun θ : ℝ => (1 - θ) * φ θ) (fun k : ℕ => ((e k : ℚ) : ℝ))) sparseSelector,
    gadgetSet_isCompact _ _ _ _, gadgetSet_countable _ _ _ _, zero_mem_gadgetSet _ _ _ _, ?_⟩
  intro θ hθ
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  refine ⟨fun c hc => ?_, fun c hc => ?_, frequently_gadgetSet_sparse_inter_subset _ _ hθ⟩
  · have h3 : (1 - θ) * φ θ < c * (1 - θ) := by
      rw [mul_comm c]
      exact mul_lt_mul_of_pos_left hc h1θ
    exact eventually_scaleExponent_gadgetSet_le hh hφ1 hφ2 hθ h3
  · have h3 : c * (1 - θ) < (1 - θ) * φ θ := by
      rw [mul_comm c]
      exact mul_lt_mul_of_pos_left hc h1θ
    exact frequently_lt_scaleExponent_gadgetSet ha hh hφ1 exists_sparseSelector hθ h3

end Gadgets

end Joint

/-! ### The theorem -/

/-- If `ψ` and `φ` both satisfy the two conditions and `ψ ≤ φ`, then one compact countable set
has the pointwise lower spectrum `ψ` and the pointwise Assouad spectrum `φ` at the point `0`. -/
theorem exists_compact_countable_joint_spectrum (d : ℕ) [NeZero d] (ψ φ : ℝ → ℝ)
    (hψ : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ ψ θ ∧ ψ θ ≤ d)
    (hψ1 : AntitoneOn (fun θ : ℝ => (1 - θ) * ψ θ) (Ioo 0 1))
    (hψ2 : AntitoneOn (fun θ : ℝ => ((d : ℝ) - (1 - θ) * ψ θ) / θ) (Ioo 0 1))
    (hφ : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ φ θ ∧ φ θ ≤ d)
    (hφ1 : AntitoneOn (fun θ : ℝ => (1 - θ) * φ θ) (Ioo 0 1))
    (hφ2 : AntitoneOn (fun θ : ℝ => ((d : ℝ) - (1 - θ) * φ θ) / θ) (Ioo 0 1))
    (hle : ∀ θ ∈ Ioo (0 : ℝ) 1, ψ θ ≤ φ θ) :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K.Countable ∧ (0 : Fin d → ℝ) ∈ K ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, lowerSpectrumAt K 0 θ = ψ θ ∧ assouadSpectrumAt K 0 θ = φ θ := by
  obtain ⟨K₁, hK₁c, hK₁n, hK₁0, -, hK₁⟩ :=
    exists_compact_countable_exact_spectrum d ψ hψ hψ1 hψ2
  obtain ⟨K₂, hK₂c, hK₂n, hK₂0, hK₂⟩ := Joint.exists_sparse_part d φ hφ hφ1 hφ2
  refine ⟨K₁ ∪ K₂, hK₁c.union hK₂c, hK₁n.union hK₂n, Or.inl hK₁0, ?_⟩
  intro θ hθ
  obtain ⟨hup, hlow, hquiet⟩ := hK₂ θ hθ
  have hlim := hK₁ θ hθ
  constructor
  · -- The lower spectrum.
    apply le_antisymm
    · exact Joint.lowerSpectrumAt_union_le hK₁0 hθ hlim hquiet
    · have e := lowerSpectrumAt_eq_of_tendsto hlim
      rw [← e]
      exact Joint.lowerSpectrumAt_mono subset_union_left hK₁0 hθ
  · -- The Assouad spectrum.
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro δ hδ
      refine Joint.assouadSpectrumAt_union_le hK₁0 hK₂0 hθ ?_ (hup (φ θ + δ) (by linarith))
      exact (hlim.eventually_lt_const (show ψ θ < φ θ + δ by linarith [hle θ hθ])).mono
        fun u hu => hu.le
    · apply le_of_forall_pos_le_add
      intro δ hδ
      have h3 := Joint.le_assouadSpectrumAt_of_frequently (subset_union_right : K₂ ⊆ K₁ ∪ K₂)
        hK₂0 hθ ((hlow (φ θ - δ) (by linarith)).mono fun u hu => hu.le)
      linarith

end Fractals.Pointwise
