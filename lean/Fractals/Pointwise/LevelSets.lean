/-
The Hausdorff dimension of the set of the points with a large pointwise Assouad spectrum.

Let `K` be a bounded set in `Fin d → ℝ` with covering numbers at most `C * r ^ (-s₀)`. The main
theorem `dimH_setOf_le_assouadSpectrumAt` states: the set of the points `x` of `K` with
`γ ≤ assouadSpectrumAt K x θ` has Hausdorff dimension at most `(s₀ - (1 - θ) * γ) / θ`.

The proof has these steps.
1. At a point of this set, and for `g < γ`, the two-scale count is larger than
   `2 ^ (g * (u * (1 - θ)))` for arbitrarily large `u`.
2. We replace `u` by the integer `k = ⌊θ * u⌋₊`. The point is then in the set
   `largeCountSet K θ g k`.
3. A set of points of `largeCountSet K θ g k` with mutual distances greater than
   `3 * 2 ^ (-k)` has a bounded number of points. The bound comes from the covering number of
   `K` at the radius `fineRadius θ k`.
4. So `largeCountSet K θ g k` is covered by a bounded number of balls of radius `3 * 2 ^ (-k)`.
5. These covers, for all `k ≥ n`, show that the Hausdorff measure is zero.
-/
import Fractals.Pointwise.Basic

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

namespace Fractals.Pointwise

section General

variable {X : Type*} [PseudoMetricSpace X]

/-- Let the sets `E i`, `i ∈ I`, be subsets of `K` such that no closed ball of radius `ρ` meets
two of them. Then the sum of their covering numbers is at most the covering number of `K`. -/
theorem sum_covNum_le_covNum {ι : Type*} (I : Finset ι) (E : ι → Set X) {K : Set X} {ρ : ℝ}
    {n : ℕ} (hK : CoveredBy K ρ n) (hsub : ∀ i ∈ I, E i ⊆ K)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ c : X,
      (closedBall c ρ ∩ E i).Nonempty → (closedBall c ρ ∩ E j).Nonempty → False) :
    ∑ i ∈ I, covNum (E i) ρ ≤ covNum K ρ := by
  classical
  obtain ⟨F, hF, hKF⟩ := coveredBy_covNum hK
  -- The balls of the cover that meet `E i`.
  set G : ι → Finset X := fun i => F.filter fun c => (closedBall c ρ ∩ E i).Nonempty with hG
  have hcov : ∀ i ∈ I, covNum (E i) ρ ≤ (G i).card := by
    intro i hi
    refine covNum_le ⟨G i, le_rfl, ?_⟩
    intro y hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (hKF (hsub i hi hy))
    exact mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, ⟨y, hyc, hy⟩⟩, hyc⟩
  have hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (G i) (G j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro c hci hcj
    exact hdisj i hi j hj hij c (Finset.mem_filter.mp hci).2 (Finset.mem_filter.mp hcj).2
  calc ∑ i ∈ I, covNum (E i) ρ ≤ ∑ i ∈ I, (G i).card := Finset.sum_le_sum hcov
    _ = (I.biUnion G).card := (Finset.card_biUnion hdis).symm
    _ ≤ F.card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _)
    _ ≤ covNum K ρ := hF

/-- Let every finite subset of `A` with mutual distances greater than `δ` have at most `B`
points. Then there is such a subset `S` such that the closed balls of radius `δ` about the
points of `S` cover `A`. -/
theorem exists_separated_net {A : Set X} {δ : ℝ} (hδ : 0 ≤ δ) {B : ℕ}
    (hB : ∀ S : Finset X, (S : Set X) ⊆ A → (∀ p ∈ S, ∀ q ∈ S, p ≠ q → δ < dist p q) →
      S.card ≤ B) :
    ∃ S : Finset X, (S : Set X) ⊆ A ∧ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → δ < dist p q) ∧
      A ⊆ ⋃ p ∈ S, closedBall p δ := by
  classical
  by_contra hcon
  push Not at hcon
  -- If no such set covers `A`, there are such sets with any number of points.
  have key : ∀ n : ℕ, ∃ S : Finset X, (S : Set X) ⊆ A ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → δ < dist p q) ∧ S.card = n := by
    intro n
    induction n with
    | zero => exact ⟨∅, by simp, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨S, hSA, hsep, hcard⟩ := ih
      obtain ⟨y, hyA, hy⟩ := Set.not_subset.mp (hcon S hSA hsep)
      have hy' : ∀ p ∈ S, δ < dist y p := by
        intro p hp
        by_contra h
        exact hy (mem_iUnion₂.mpr ⟨p, hp, mem_closedBall.mpr (not_lt.mp h)⟩)
      have hyS : y ∉ S := fun h => by
        have := hy' y h
        rw [dist_self] at this
        linarith
      refine ⟨insert y S, ?_, ?_, ?_⟩
      · intro z hz
        rw [Finset.coe_insert] at hz
        rcases hz with hz | hz
        · rw [hz]; exact hyA
        · exact hSA hz
      · intro p hp q hq hpq
        rw [Finset.mem_insert] at hp hq
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · exact absurd (hp.trans hq.symm) hpq
        · rw [hp]; exact hy' q hq
        · rw [hq, dist_comm]; exact hy' p hp
        · exact hsep p hp q hq hpq
      · rw [Finset.card_insert_of_notMem hyS, hcard]
  obtain ⟨S, hSA, hsep, hcard⟩ := key (B + 1)
  have := hB S hSA hsep
  omega

end General

section Measure

/-- Let `S k` be finite sets with at most `D * 2 ^ (k * σ)` points. Let every point of `E` be,
for every `n`, in a closed ball of radius `3 * 2 ^ (-k)` about a point of `S k` for some
`k ≥ n`. Then the Hausdorff measure of `E` in every dimension `τ > max σ 0` is zero. -/
theorem hausdorffMeasure_eq_zero_of_nets {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} {S : ℕ → Finset X} {D σ τ : ℝ} (hD : 0 ≤ D) (hτ0 : 0 < τ)
    (hστ : σ < τ) (hcard : ∀ k, ((S k).card : ℝ) ≤ D * (2 : ℝ) ^ ((k : ℝ) * σ))
    (hcov : ∀ n : ℕ, ∀ x ∈ E, ∃ k, n ≤ k ∧ ∃ p ∈ S k,
      x ∈ closedBall p (3 * (2 : ℝ) ^ (-(k : ℝ)))) :
    μH[τ] E = 0 := by
  set q : ℝ := (2 : ℝ) ^ (-(τ - σ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  -- The sum of the powers of the diameters at one scale, in real numbers.
  have hterm : ∀ m : ℕ,
      ((S m).card : ℝ) * (6 * (2 : ℝ) ^ (-(m : ℝ))) ^ τ ≤ D * (6 : ℝ) ^ τ * q ^ m := by
    intro m
    have e1 : ((6 : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ τ = (6 : ℝ) ^ τ * (2 : ℝ) ^ (-(m : ℝ) * τ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos two_pos _).le,
        ← Real.rpow_mul two_pos.le]
    have e2 : q ^ m = (2 : ℝ) ^ ((m : ℝ) * σ) * (2 : ℝ) ^ (-(m : ℝ) * τ) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1
      ring
    rw [e1, e2]
    have h6 : (0 : ℝ) ≤ (6 : ℝ) ^ τ * (2 : ℝ) ^ (-(m : ℝ) * τ) := by positivity
    calc ((S m).card : ℝ) * ((6 : ℝ) ^ τ * (2 : ℝ) ^ (-(m : ℝ) * τ))
        ≤ (D * (2 : ℝ) ^ ((m : ℝ) * σ)) * ((6 : ℝ) ^ τ * (2 : ℝ) ^ (-(m : ℝ) * τ)) :=
          mul_le_mul_of_nonneg_right (hcard m) h6
      _ = D * (6 : ℝ) ^ τ * ((2 : ℝ) ^ ((m : ℝ) * σ) * (2 : ℝ) ^ (-(m : ℝ) * τ)) := by ring
  -- The diameter of a ball of radius `3 * 2 ^ (-m)` is at most `6 * 2 ^ (-m)`.
  have hdiam : ∀ (m : ℕ) (p : X), ediam (closedBall p (3 * (2 : ℝ) ^ (-(m : ℝ)))) ≤
      ENNReal.ofReal (6 * (2 : ℝ) ^ (-(m : ℝ))) := by
    intro m p
    apply ediam_le_of_forall_dist_le
    intro y hy z hz
    rw [mem_closedBall] at hy hz
    have := dist_triangle_right y z p
    linarith
  -- The sum of the powers of the diameters at one scale.
  have hinner : ∀ m : ℕ,
      ∑' p : ↥(S m), ediam (closedBall (p : X) (3 * (2 : ℝ) ^ (-(m : ℝ)))) ^ τ ≤
        ENNReal.ofReal (D * (6 : ℝ) ^ τ * q ^ m) := by
    intro m
    calc ∑' p : ↥(S m), ediam (closedBall (p : X) (3 * (2 : ℝ) ^ (-(m : ℝ)))) ^ τ
        ≤ ∑' _p : ↥(S m), ENNReal.ofReal ((6 * (2 : ℝ) ^ (-(m : ℝ))) ^ τ) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hτ0.le]
          exact ENNReal.rpow_le_rpow (hdiam m p) hτ0.le
      _ = (S m).card * ENNReal.ofReal ((6 * (2 : ℝ) ^ (-(m : ℝ))) ^ τ) := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S m).card * (6 * (2 : ℝ) ^ (-(m : ℝ))) ^ τ) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (D * (6 : ℝ) ^ τ * q ^ m) := ENNReal.ofReal_le_ofReal (hterm m)
  -- The sum over all scales from `n` on is a tail of a geometric series.
  have hsum : ∀ n : ℕ,
      ∑' i : (Σ j : ℕ, ↥(S (n + j))),
        ediam (closedBall (i.2 : X) (3 * (2 : ℝ) ^ (-((n + i.1 : ℕ) : ℝ)))) ^ τ ≤
      ENNReal.ofReal (D * (6 : ℝ) ^ τ * q ^ n * (1 - q)⁻¹) := by
    intro n
    have e : (fun j : ℕ => D * (6 : ℝ) ^ τ * q ^ (n + j)) =
        fun j : ℕ => D * (6 : ℝ) ^ τ * q ^ n * q ^ j := by
      funext j
      rw [pow_add]
      ring
    have hsummable : Summable fun j : ℕ => D * (6 : ℝ) ^ τ * q ^ (n + j) := by
      rw [e]
      exact (summable_geometric_of_lt_one hq0.le hq1).mul_left _
    rw [ENNReal.tsum_sigma']
    calc ∑' j : ℕ, ∑' p : ↥(S (n + j)),
          ediam (closedBall (p : X) (3 * (2 : ℝ) ^ (-((n + j : ℕ) : ℝ)))) ^ τ
        ≤ ∑' j : ℕ, ENNReal.ofReal (D * (6 : ℝ) ^ τ * q ^ (n + j)) :=
          ENNReal.tsum_le_tsum fun j => hinner (n + j)
      _ = ENNReal.ofReal (∑' j : ℕ, D * (6 : ℝ) ^ τ * q ^ (n + j)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsummable).symm
      _ = ENNReal.ofReal (D * (6 : ℝ) ^ τ * q ^ n * (1 - q)⁻¹) := by
          rw [e, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
  -- The radii of the covers tend to zero.
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (6 * (2 : ℝ) ^ (-(n : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (6 : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) atTop (𝓝 (6 * 0)) := by
      refine Tendsto.const_mul 6 ?_
      have h2 : (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ))) = fun n : ℕ => ((1 : ℝ) / 2) ^ n := by
        funext n
        rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
      rw [h2]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [mul_zero] at h1
    simpa using ENNReal.tendsto_ofReal h1
  -- The bound for the sums tends to zero.
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (D * (6 : ℝ) ^ τ * q ^ n * (1 - q)⁻¹)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => D * (6 : ℝ) ^ τ * q ^ n * (1 - q)⁻¹) atTop
        (𝓝 (D * (6 : ℝ) ^ τ * 0 * (1 - q)⁻¹)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul _).mul_const _
    rw [mul_zero, zero_mul] at h1
    simpa using ENNReal.tendsto_ofReal h1
  have ht : ∀ (n : ℕ) (i : Σ j : ℕ, ↥(S (n + j))),
      ediam (closedBall (i.2 : X) (3 * (2 : ℝ) ^ (-((n + i.1 : ℕ) : ℝ)))) ≤
        ENNReal.ofReal (6 * (2 : ℝ) ^ (-(n : ℝ))) := by
    intro n i
    refine (hdiam (n + i.1) i.2).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (2 : ℝ) ^ (-((n + i.1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i.1]
    linarith
  have hst : ∀ n : ℕ, E ⊆ ⋃ i : (Σ j : ℕ, ↥(S (n + j))),
      closedBall (i.2 : X) (3 * (2 : ℝ) ^ (-((n + i.1 : ℕ) : ℝ))) := by
    intro n x hx
    obtain ⟨k, hnk, p, hp, hxp⟩ := hcov n x hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
    exact mem_iUnion.mpr ⟨⟨j, ⟨p, hp⟩⟩, hxp⟩
  have hle := Measure.hausdorffMeasure_le_liminf_tsum τ E
    (fun n : ℕ => ENNReal.ofReal (6 * (2 : ℝ) ^ (-(n : ℝ)))) hr
    (fun (n : ℕ) (i : Σ j : ℕ, ↥(S (n + j))) =>
      closedBall (i.2 : X) (3 * (2 : ℝ) ^ (-((n + i.1 : ℕ) : ℝ))))
    (Eventually.of_forall ht) (Eventually.of_forall hst)
  have h0 : μH[τ] E ≤ 0 := by
    calc μH[τ] E ≤ liminf (fun n : ℕ => ∑' i : (Σ j : ℕ, ↥(S (n + j))),
          ediam (closedBall (i.2 : X) (3 * (2 : ℝ) ^ (-((n + i.1 : ℕ) : ℝ)))) ^ τ) atTop := hle
      _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (D * (6 : ℝ) ^ τ * q ^ n * (1 - q)⁻¹)) atTop :=
          liminf_le_liminf (Eventually.of_forall hsum)
      _ = 0 := hlim.liminf_eq
  exact le_antisymm h0 zero_le

end Measure

section LevelSets

variable {d : ℕ}

/-- The small radius at the integer scale `k`. It is `2 ^ (-((k + 1) / θ))`. -/
noncomputable def fineRadius (θ : ℝ) (k : ℕ) : ℝ := (2 : ℝ) ^ (-(((k : ℝ) + 1) / θ))

/-- The exponent of the threshold for the count at the integer scale `k`. -/
noncomputable def thresholdExponent (θ g : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / θ * (1 - θ) * g - (1 - θ) / θ * |g|

/-- The set of the points `x` of `K` such that the part of `K` in the ball of radius `2 ^ (-k)`
about `x` needs at least `2 ^ thresholdExponent θ g k` balls of radius `fineRadius θ k`. -/
def largeCountSet (K : Set (Fin d → ℝ)) (θ g : ℝ) (k : ℕ) : Set (Fin d → ℝ) :=
  {x | x ∈ K ∧ (2 : ℝ) ^ thresholdExponent θ g k ≤
    (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(k : ℝ)))) (fineRadius θ k) : ℝ)}

theorem fineRadius_pos (θ : ℝ) (k : ℕ) : 0 < fineRadius θ k :=
  Real.rpow_pos_of_pos two_pos _

theorem fineRadius_le_one {θ : ℝ} (hθ : 0 < θ) (k : ℕ) : fineRadius θ k ≤ 1 := by
  have h : 0 ≤ ((k : ℝ) + 1) / θ := div_nonneg (by positivity) hθ.le
  exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)

/-- Two times the small radius is at most `2 ^ (-k)`. -/
theorem two_mul_fineRadius_le {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    2 * fineRadius θ k ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) / θ := by
    rw [le_div_iff₀ hθ0]
    nlinarith
  have h2 : fineRadius θ k ≤ (2 : ℝ) ^ (-((k : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h3 : (2 : ℝ) ^ (-(k : ℝ)) = 2 * (2 : ℝ) ^ (-((k : ℝ) + 1)) := by
    have h4 : -(k : ℝ) = 1 + -((k : ℝ) + 1) := by ring
    conv_lhs => rw [h4, Real.rpow_add two_pos, Real.rpow_one]
  rw [h3]
  linarith

/-- The two-scale count at a point `x` of `K` is at least one. -/
theorem covNum_inter_closedBall_pos (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K)
    (θ u : ℝ) : 0 < covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) := by
  have h2 : (0 : ℝ) < 2 ^ (-u) := Real.rpow_pos_of_pos two_pos _
  have h3 : (0 : ℝ) ≤ 2 ^ (-(θ * u)) := (Real.rpow_pos_of_pos two_pos _).le
  exact covNum_pos ⟨x, hx, mem_closedBall_self h3⟩ (inter_closedBall_coveredBy K x h2 h3)

/-- The exponent of the two-scale count at a point of `K` is not negative for `u > 0`. -/
theorem eventually_scaleExponent_nonneg (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ < 1) : ∀ᶠ u : ℝ in atTop, 0 ≤ scaleExponent K x θ u := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  unfold scaleExponent
  apply div_nonneg
  · apply Real.logb_nonneg one_lt_two
    exact_mod_cast covNum_inter_closedBall_pos K hx θ u
  · exact mul_nonneg hu.le (by linarith)

/-- Step 1. At a point `x` of `K` with `γ ≤ assouadSpectrumAt K x θ`, and for `g < γ`, the count
at the scale `u` is larger than `2 ^ (g * (u * (1 - θ)))` for arbitrarily large `u`. -/
theorem frequently_lt_covNum (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) {θ γ g : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hγ : γ ≤ assouadSpectrumAt K x θ) (hg : g < γ) :
    ∃ᶠ u : ℝ in atTop, (2 : ℝ) ^ (g * (u * (1 - θ))) <
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) := by
  have hpos : ∀ u : ℝ,
      (0 : ℝ) < (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) :=
    fun u => Nat.cast_pos.mpr (covNum_inter_closedBall_pos K hx θ u)
  -- The exponent is bounded below. So a value below the upper limit is passed again and again.
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (scaleExponent K x θ) :=
    isCoboundedUnder_le_of_eventually_le atTop (eventually_scaleExponent_nonneg K hx hθ.2)
  have hfreq : ∃ᶠ u in atTop, g < scaleExponent K x θ u :=
    frequently_lt_of_lt_limsup hcob (lt_of_lt_of_le hg hγ)
  refine (hfreq.and_eventually (eventually_gt_atTop (0 : ℝ))).mono ?_
  rintro u ⟨h, hu⟩
  unfold scaleExponent at h
  have hden : 0 < u * (1 - θ) := mul_pos hu (by linarith [hθ.2])
  rw [lt_div_iff₀ hden] at h
  exact (Real.lt_logb_iff_rpow_lt one_lt_two (hpos u)).mp h

/-- Step 2. A large count at the scale `u` puts `x` in the set `largeCountSet K θ g k` for
`k = ⌊θ * u⌋₊`. -/
theorem mem_largeCountSet_of_lt (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) {θ g u : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hu : 0 < u)
    (h : (2 : ℝ) ^ (g * (u * (1 - θ))) <
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ)) :
    x ∈ largeCountSet K θ g ⌊θ * u⌋₊ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  set k : ℕ := ⌊θ * u⌋₊ with hk
  have hk1 : (k : ℝ) ≤ θ * u := Nat.floor_le (mul_nonneg hθ0.le hu.le)
  have hk2 : θ * u < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hku : (k : ℝ) / θ ≤ u := by rw [div_le_iff₀ hθ0]; linarith
  have huk : u < ((k : ℝ) + 1) / θ := by rw [lt_div_iff₀ hθ0]; linarith
  have hR : (2 : ℝ) ^ (-(θ * u)) ≤ 2 ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hρ : fineRadius θ k ≤ (2 : ℝ) ^ (-u) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hρ0 : 0 < fineRadius θ k := fineRadius_pos θ k
  have c1 := inter_closedBall_coveredBy K x hρ0 (Real.rpow_pos_of_pos two_pos (-(θ * u))).le
  have c2 := inter_closedBall_coveredBy K x hρ0 (Real.rpow_pos_of_pos two_pos (-(k : ℝ))).le
  -- A smaller radius of the covering balls gives a larger count.
  have n1 : covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) ≤
      covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) (fineRadius θ k) :=
    covNum_anti_radius c1 hρ
  -- A larger set gives a larger count.
  have n2 : covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) (fineRadius θ k) ≤
      covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(k : ℝ)))) (fineRadius θ k) :=
    covNum_mono (inter_subset_inter_right K (closedBall_subset_closedBall hR)) c2
  -- The exponent of the threshold is at most the exponent at the scale `u`.
  have hexp : thresholdExponent θ g k ≤ g * (u * (1 - θ)) := by
    unfold thresholdExponent
    have hδ0 : 0 ≤ u - (k : ℝ) / θ := by linarith
    have hδ1 : u - (k : ℝ) / θ ≤ 1 / θ := by
      have h0 : ((k : ℝ) + 1) / θ = (k : ℝ) / θ + 1 / θ := by ring
      linarith
    have h1 : -|g| * (u - (k : ℝ) / θ) ≤ g * (u - (k : ℝ) / θ) :=
      mul_le_mul_of_nonneg_right (neg_abs_le g) hδ0
    have h2 : |g| * (u - (k : ℝ) / θ) ≤ |g| * (1 / θ) :=
      mul_le_mul_of_nonneg_left hδ1 (abs_nonneg g)
    have h3 : 0 ≤ (1 - θ) * (g * (u - (k : ℝ) / θ) + |g| * (1 / θ)) :=
      mul_nonneg (by linarith) (by linarith)
    have h4 : g * (u * (1 - θ)) - ((k : ℝ) / θ * (1 - θ) * g - (1 - θ) / θ * |g|) =
        (1 - θ) * (g * (u - (k : ℝ) / θ) + |g| * (1 / θ)) := by ring
    linarith
  refine ⟨hx, ?_⟩
  calc (2 : ℝ) ^ thresholdExponent θ g k ≤ 2 ^ (g * (u * (1 - θ))) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    _ ≤ (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) := h.le
    _ ≤ (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(k : ℝ)))) (fineRadius θ k) : ℝ) := by
        exact_mod_cast n1.trans n2

/-- Steps 1 and 2 together. A point of `K` with `γ ≤ assouadSpectrumAt K x θ` is in
`largeCountSet K θ g k` for arbitrarily large `k`, for every `g < γ`. -/
theorem exists_ge_mem_largeCountSet (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K)
    {θ γ g : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hγ : γ ≤ assouadSpectrumAt K x θ) (hg : g < γ)
    (N : ℕ) : ∃ k, N ≤ k ∧ x ∈ largeCountSet K θ g k := by
  have hfreq := frequently_lt_covNum K hx hθ hγ hg
  obtain ⟨u, hu, hN, hu0⟩ := (hfreq.and_eventually
    ((eventually_ge_atTop (((N : ℝ) + 1) / θ)).and (eventually_gt_atTop (0 : ℝ)))).exists
  refine ⟨⌊θ * u⌋₊, ?_, mem_largeCountSet_of_lt K hx hθ hu0 hu⟩
  apply Nat.le_floor
  have h1 := (div_le_iff₀ hθ.1).mp hN
  linarith

/-- Step 3. A finite subset of `largeCountSet K θ g k` with mutual distances greater than
`3 * 2 ^ (-k)` has at most `covNum K (fineRadius θ k) / 2 ^ thresholdExponent θ g k` points. -/
theorem card_mul_le_covNum (K : Set (Fin d → ℝ)) (hK : Bornology.IsBounded K) {θ g : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (k : ℕ) {S : Finset (Fin d → ℝ)}
    (hS : (S : Set (Fin d → ℝ)) ⊆ largeCountSet K θ g k)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 3 * (2 : ℝ) ^ (-(k : ℝ)) < dist p q) :
    (S.card : ℝ) * (2 : ℝ) ^ thresholdExponent θ g k ≤ (covNum K (fineRadius θ k) : ℝ) := by
  have hρ0 := fineRadius_pos θ k
  obtain ⟨n, hn⟩ := exists_coveredBy_of_isBounded hK hρ0
  -- No ball of radius `fineRadius θ k` meets the parts of `K` near two points of `S`.
  have hdisj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ c : Fin d → ℝ,
      (closedBall c (fineRadius θ k) ∩ (K ∩ closedBall p ((2 : ℝ) ^ (-(k : ℝ))))).Nonempty →
      (closedBall c (fineRadius θ k) ∩ (K ∩ closedBall q ((2 : ℝ) ^ (-(k : ℝ))))).Nonempty →
      False := by
    rintro p hp q hq hpq c ⟨y, hyc, -, hyp⟩ ⟨z, hzc, -, hzq⟩
    have h2 := two_mul_fineRadius_le hθ k
    rw [mem_closedBall] at hyc hyp hzc hzq
    have h3 := hsep p hp q hq hpq
    have t1 : dist p q ≤ dist p y + dist y c + dist c q := dist_triangle4 p y c q
    have t2 : dist c q ≤ dist c z + dist z q := dist_triangle c z q
    rw [dist_comm p y] at t1
    rw [dist_comm c z] at t2
    linarith
  have hsum := sum_covNum_le_covNum S (fun p => K ∩ closedBall p ((2 : ℝ) ^ (-(k : ℝ)))) hn
    (fun p _ => inter_subset_left) hdisj
  calc (S.card : ℝ) * (2 : ℝ) ^ thresholdExponent θ g k
      = ∑ _p ∈ S, (2 : ℝ) ^ thresholdExponent θ g k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, (covNum (K ∩ closedBall p ((2 : ℝ) ^ (-(k : ℝ)))) (fineRadius θ k) : ℝ) :=
        Finset.sum_le_sum fun p hp => (hS hp).2
    _ ≤ (covNum K (fineRadius θ k) : ℝ) := by exact_mod_cast hsum

/-- Step 3 with the bound for the covering numbers of `K`. -/
theorem card_le_of_separated_largeCountSet (K : Set (Fin d → ℝ)) (hK : Bornology.IsBounded K)
    {s₀ C : ℝ} (hbox : ∀ r : ℝ, 0 < r → r ≤ 1 → (covNum K r : ℝ) ≤ C * r ^ (-s₀))
    {θ g : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (k : ℕ) {S : Finset (Fin d → ℝ)}
    (hS : (S : Set (Fin d → ℝ)) ⊆ largeCountSet K θ g k)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 3 * (2 : ℝ) ^ (-(k : ℝ)) < dist p q) :
    (S.card : ℝ) ≤ C * (2 : ℝ) ^ (s₀ / θ + (1 - θ) / θ * |g|) *
      (2 : ℝ) ^ ((k : ℝ) * ((s₀ - (1 - θ) * g) / θ)) := by
  have hθ0 : 0 < θ := hθ.1
  have h1 := card_mul_le_covNum K hK hθ k hS hsep
  have h2 := hbox (fineRadius θ k) (fineRadius_pos θ k) (fineRadius_le_one hθ0 k)
  have h3 : fineRadius θ k ^ (-s₀) = (2 : ℝ) ^ (((k : ℝ) + 1) / θ * s₀) := by
    unfold fineRadius
    rw [← Real.rpow_mul two_pos.le]
    congr 1
    ring
  have hT : 0 < (2 : ℝ) ^ thresholdExponent θ g k := Real.rpow_pos_of_pos two_pos _
  have h4 : (S.card : ℝ) ≤
      C * (2 : ℝ) ^ (((k : ℝ) + 1) / θ * s₀) / (2 : ℝ) ^ thresholdExponent θ g k := by
    rw [le_div_iff₀ hT, ← h3]
    exact h1.trans h2
  have h5 : C * (2 : ℝ) ^ (((k : ℝ) + 1) / θ * s₀) / (2 : ℝ) ^ thresholdExponent θ g k =
      C * (2 : ℝ) ^ (s₀ / θ + (1 - θ) / θ * |g|) *
        (2 : ℝ) ^ ((k : ℝ) * ((s₀ - (1 - θ) * g) / θ)) := by
    rw [mul_div_assoc, ← Real.rpow_sub two_pos, mul_assoc, ← Real.rpow_add two_pos]
    congr 2
    unfold thresholdExponent
    field_simp
    ring
  rw [← h5]
  exact h4

/-- Step 4. The set `largeCountSet K θ g k` is covered by a bounded number of closed balls of
radius `3 * 2 ^ (-k)`. -/
theorem exists_net_largeCountSet (K : Set (Fin d → ℝ)) (hK : Bornology.IsBounded K)
    {s₀ C : ℝ} (hbox : ∀ r : ℝ, 0 < r → r ≤ 1 → (covNum K r : ℝ) ≤ C * r ^ (-s₀))
    {θ : ℝ} (g : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    ∃ S : Finset (Fin d → ℝ),
      (S.card : ℝ) ≤ C * (2 : ℝ) ^ (s₀ / θ + (1 - θ) / θ * |g|) *
        (2 : ℝ) ^ ((k : ℝ) * ((s₀ - (1 - θ) * g) / θ)) ∧
      largeCountSet K θ g k ⊆ ⋃ p ∈ S, closedBall p (3 * (2 : ℝ) ^ (-(k : ℝ))) := by
  have hδ : (0 : ℝ) ≤ 3 * (2 : ℝ) ^ (-(k : ℝ)) :=
    mul_nonneg (by norm_num) (Real.rpow_pos_of_pos two_pos _).le
  obtain ⟨S, hSA, hsep, hcov⟩ := exists_separated_net (A := largeCountSet K θ g k) hδ
    (B := ⌊C * (2 : ℝ) ^ (s₀ / θ + (1 - θ) / θ * |g|) *
      (2 : ℝ) ^ ((k : ℝ) * ((s₀ - (1 - θ) * g) / θ))⌋₊)
    (fun S hS hsep => Nat.le_floor (card_le_of_separated_largeCountSet K hK hbox hθ k hS hsep))
  exact ⟨S, card_le_of_separated_largeCountSet K hK hbox hθ k hSA hsep, hcov⟩

/-- Step 5. The Hausdorff measure in the dimension `τ` of the set of the points with pointwise
Assouad spectrum at least `γ` is zero, if `τ > 0` and `τ > (s₀ - (1 - θ) * g) / θ` for some
`g < γ`. -/
theorem hausdorffMeasure_setOf_le_assouadSpectrumAt_eq_zero (K : Set (Fin d → ℝ))
    (hK : Bornology.IsBounded K) {s₀ C : ℝ}
    (hbox : ∀ r : ℝ, 0 < r → r ≤ 1 → (covNum K r : ℝ) ≤ C * r ^ (-s₀))
    {θ γ g τ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hg : g < γ) (hτ0 : 0 < τ)
    (hτ : (s₀ - (1 - θ) * g) / θ < τ) :
    μH[τ] {x | x ∈ K ∧ γ ≤ assouadSpectrumAt K x θ} = 0 := by
  -- The constant `C` is not negative.
  have hC : 0 ≤ C := by
    have h := hbox 1 one_pos le_rfl
    rw [Real.one_rpow, mul_one] at h
    exact (Nat.cast_nonneg _).trans h
  choose S hcard hcov using fun k : ℕ => exists_net_largeCountSet K hK hbox g hθ k
  refine hausdorffMeasure_eq_zero_of_nets (S := S)
    (D := C * (2 : ℝ) ^ (s₀ / θ + (1 - θ) / θ * |g|)) (σ := (s₀ - (1 - θ) * g) / θ)
    (mul_nonneg hC (Real.rpow_pos_of_pos two_pos _).le) hτ0 hτ hcard ?_
  rintro n x ⟨hxK, hxγ⟩
  obtain ⟨k, hnk, hxk⟩ := exists_ge_mem_largeCountSet K hxK hθ hxγ hg n
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hcov k hxk)
  exact ⟨k, hnk, p, hp, hxp⟩

/-- Let `K` be a bounded set in `Fin d → ℝ` whose covering numbers are at most `C * r ^ (-s₀)`
(so its upper box dimension is at most `s₀`). Then the set of the points of `K` at which the
pointwise Assouad spectrum at `θ` is at least `γ` has Hausdorff dimension at most
`(s₀ - (1 - θ) * γ) / θ` (and at most `0` if this number is negative). -/
theorem dimH_setOf_le_assouadSpectrumAt {d : ℕ} (K : Set (Fin d → ℝ))
    (hK : Bornology.IsBounded K) {s₀ C : ℝ}
    (hbox : ∀ r : ℝ, 0 < r → r ≤ 1 → (covNum K r : ℝ) ≤ C * r ^ (-s₀))
    {θ γ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    dimH {x | x ∈ K ∧ γ ≤ assouadSpectrumAt K x θ} ≤ ENNReal.ofReal ((s₀ - (1 - θ) * γ) / θ) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ : 0 < 1 - θ := by linarith
  have h1θ' : 1 - θ ≠ 0 := h1θ.ne'
  have hθ' : θ ≠ 0 := hθ0.ne'
  -- It is enough to prove the bound with `ε` added, for every `ε > 0`.
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  -- The dimension `τ` of the Hausdorff measure, and the number `g < γ`.
  have hτ0 : 0 < max ((s₀ - (1 - θ) * γ) / θ) 0 + (ε : ℝ) := by
    have := le_max_right ((s₀ - (1 - θ) * γ) / θ) 0
    linarith
  have hg : γ - θ * ε / (2 * (1 - θ)) < γ := by
    have : 0 < θ * ε / (2 * (1 - θ)) := div_pos (mul_pos hθ0 hεr) (by linarith)
    linarith
  have hσ : (s₀ - (1 - θ) * (γ - θ * ε / (2 * (1 - θ)))) / θ <
      max ((s₀ - (1 - θ) * γ) / θ) 0 + (ε : ℝ) := by
    have e : (s₀ - (1 - θ) * (γ - θ * ε / (2 * (1 - θ)))) / θ =
        (s₀ - (1 - θ) * γ) / θ + ε / 2 := by
      field_simp
      ring
    rw [e]
    have := le_max_left ((s₀ - (1 - θ) * γ) / θ) 0
    linarith
  have hμ := hausdorffMeasure_setOf_le_assouadSpectrumAt_eq_zero K hK hbox ⟨hθ0, hθ1⟩ hg hτ0 hσ
  have hdim : dimH {x | x ∈ K ∧ γ ≤ assouadSpectrumAt K x θ} ≤
      ((max ((s₀ - (1 - θ) * γ) / θ) 0 + (ε : ℝ)).toNNReal : ℝ≥0∞) := by
    apply dimH_le_of_hausdorffMeasure_ne_top
    rw [Real.coe_toNNReal _ hτ0.le, hμ]
    exact ENNReal.zero_ne_top
  refine hdim.trans ?_
  have e1 : ((max ((s₀ - (1 - θ) * γ) / θ) 0 + (ε : ℝ)).toNNReal : ℝ≥0∞) =
      ENNReal.ofReal (max ((s₀ - (1 - θ) * γ) / θ) 0 + (ε : ℝ)) := rfl
  rw [e1, ENNReal.ofReal_add (le_max_right _ _) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine add_le_add ?_ le_rfl
  rcases le_total ((s₀ - (1 - θ) * γ) / θ) 0 with h | h
  · rw [max_eq_right h]
    simp
  · rw [max_eq_left h]

/-- With the same covering bound, the pointwise Assouad spectrum is at most `s₀ / (1 - θ)`. -/
theorem assouadSpectrumAt_le_box {d : ℕ} (K : Set (Fin d → ℝ)) (hK : Bornology.IsBounded K)
    {s₀ C : ℝ} (hbox : ∀ r : ℝ, 0 < r → r ≤ 1 → (covNum K r : ℝ) ≤ C * r ^ (-s₀))
    {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrumAt K x θ ≤ s₀ / (1 - θ) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ : 0 < 1 - θ := by linarith
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (scaleExponent K x θ) :=
    isCoboundedUnder_le_of_eventually_le atTop (eventually_scaleExponent_nonneg K hx hθ1)
  -- The constant `C` is at least one, because `K` has a point.
  have hC : 1 ≤ C := by
    obtain ⟨n, hn⟩ := exists_coveredBy_of_isBounded hK one_pos
    have h1 : 0 < covNum K 1 := covNum_pos ⟨x, hx⟩ hn
    have h := hbox 1 one_pos le_rfl
    rw [Real.one_rpow, mul_one] at h
    have h2 : (1 : ℝ) ≤ covNum K 1 := by exact_mod_cast h1
    linarith
  have hL : 0 ≤ Real.logb 2 C := Real.logb_nonneg one_lt_two hC
  -- The bound for the exponent at one scale `u > 0`.
  have hbound : ∀ u : ℝ, 0 < u →
      scaleExponent K x θ u ≤ s₀ / (1 - θ) + Real.logb 2 C / (u * (1 - θ)) := by
    intro u hu
    have hr0 : (0 : ℝ) < 2 ^ (-u) := Real.rpow_pos_of_pos two_pos _
    have hr1 : (2 : ℝ) ^ (-u) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    obtain ⟨n, hn⟩ := exists_coveredBy_of_isBounded hK hr0
    have h1 : covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) ≤
        covNum K ((2 : ℝ) ^ (-u)) := covNum_mono inter_subset_left hn
    have h2 := hbox _ hr0 hr1
    have h3 : ((2 : ℝ) ^ (-u)) ^ (-s₀) = (2 : ℝ) ^ (u * s₀) := by
      rw [← Real.rpow_mul two_pos.le]
      congr 1
      ring
    rw [h3] at h2
    have hpos := covNum_inter_closedBall_pos K hx θ u
    have h4 : (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
        C * (2 : ℝ) ^ (u * s₀) := le_trans (by exact_mod_cast h1) h2
    have h5 : Real.logb 2
        (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
        Real.logb 2 C + u * s₀ := by
      have h6 := Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hpos) h4
      rwa [Real.logb_mul (by linarith) (Real.rpow_pos_of_pos two_pos _).ne',
        Real.logb_rpow two_pos (by norm_num)] at h6
    unfold scaleExponent
    have hden : 0 < u * (1 - θ) := mul_pos hu h1θ
    rw [div_le_iff₀ hden]
    have h7 : (s₀ / (1 - θ) + Real.logb 2 C / (u * (1 - θ))) * (u * (1 - θ)) =
        Real.logb 2 C + u * s₀ := by
      field_simp
      ring
    rw [h7]
    exact h5
  -- The second term of the bound tends to zero.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply limsup_le_of_le hcob
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (Real.logb 2 C / (ε * (1 - θ)))] with u hu hu2
  refine (hbound u hu).trans ?_
  have h8 : Real.logb 2 C / (u * (1 - θ)) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hu h1θ)]
    rw [div_le_iff₀ (mul_pos hε h1θ)] at hu2
    linarith [show u * (ε * (1 - θ)) = ε * (u * (1 - θ)) by ring]
  linarith

end LevelSets

end Fractals.Pointwise
