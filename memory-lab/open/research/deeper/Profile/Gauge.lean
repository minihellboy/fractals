/-
Gauges: covering bounds with a power of a logarithm.

This file is the first part of the formal proof of the implication "3 ⇒ 2" of Theorem 1 in
`research/2026-11-15-deeper/proofs.md` (which functions are projection profiles). It holds the
facts (G1)–(G5) and the gluing Lemma G of that proof, in a form for arbitrary metric spaces.

A set `E` has gauge `(σ, K, d)` if every ball of radius `R`, with any centre, meets `E` in a set
that is covered by at most `K (R / r) ^ σ (1 + log (R / r)) ^ d` balls of radius `r`. The written
proof uses `d = 1` for the blocks and `d = 2` for the glued set; here `d` is a parameter.
-/
import Mathlib
import Fractals.Assouad

open Set Metric

namespace Fractals.Profile

/-- `E` has gauge `(σ, K, d)`: for every centre `x` and all `0 < r ≤ R`, the part of `E` in the
closed ball `B(x, R)` is covered by at most `K (R / r) ^ σ (1 + log (R / r)) ^ d` closed balls of
radius `r`. -/
def HasGauge {X : Type*} [PseudoMetricSpace X] (E : Set X) (σ K : ℝ) (d : ℕ) : Prop :=
  0 ≤ K ∧ ∀ x : X, ∀ r R : ℝ, 0 < r → r ≤ R →
    ∃ F : Finset X, (F.card : ℝ) ≤ K * (R / r) ^ σ * (1 + Real.log (R / r)) ^ d ∧
      E ∩ closedBall x R ⊆ ⋃ q ∈ F, closedBall q r

section Basic

variable {X : Type*} [PseudoMetricSpace X] {E E' E₁ E₂ : Set X} {σ σ' K K' K₁ K₂ : ℝ} {d d' : ℕ}

/-- The ratio of the radii is at least one. -/
theorem one_le_ratio {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) : 1 ≤ R / r :=
  (one_le_div hr).mpr hrR

/-- The logarithmic factor of a gauge is at least one. -/
theorem one_le_one_add_log {u : ℝ} (hu : 1 ≤ u) : 1 ≤ 1 + Real.log u := by
  have := Real.log_nonneg hu
  linarith

/-- (G1) A subset has the same gauge. -/
theorem HasGauge.subset (h : HasGauge E σ K d) (hsub : E' ⊆ E) : HasGauge E' σ K d := by
  refine ⟨h.1, fun x r R hr hrR => ?_⟩
  obtain ⟨F, hF, hcov⟩ := h.2 x r R hr hrR
  exact ⟨F, hF, (inter_subset_inter_left _ hsub).trans hcov⟩

/-- (G2, second half) A gauge stays a gauge when the exponent, the constant or the power of the
logarithm grows. -/
theorem HasGauge.mono (h : HasGauge E σ K d) (hσ : σ ≤ σ') (hK : K ≤ K') (hd : d ≤ d') :
    HasGauge E σ' K' d' := by
  refine ⟨h.1.trans hK, fun x r R hr hrR => ?_⟩
  obtain ⟨F, hF, hcov⟩ := h.2 x r R hr hrR
  refine ⟨F, hF.trans ?_, hcov⟩
  have hu : 1 ≤ R / r := one_le_ratio hr hrR
  have hL : 1 ≤ 1 + Real.log (R / r) := one_le_one_add_log hu
  have h1 : (R / r) ^ σ ≤ (R / r) ^ σ' := Real.rpow_le_rpow_of_exponent_le hu hσ
  have h2 : (1 + Real.log (R / r)) ^ d ≤ (1 + Real.log (R / r)) ^ d' := pow_le_pow_right₀ hL hd
  have h3 : 0 ≤ (R / r) ^ σ := Real.rpow_nonneg (by linarith) _
  have h4 : 0 ≤ (1 + Real.log (R / r)) ^ d := pow_nonneg (by linarith) _
  have h5 : 0 ≤ (R / r) ^ σ' := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul (mul_le_mul hK h1 h3 (h.1.trans hK)) h2 h4 (mul_nonneg (h.1.trans hK) h5)

/-- (G2, first half) The union of two sets with gauges. -/
theorem HasGauge.union (h₁ : HasGauge E₁ σ K₁ d) (h₂ : HasGauge E₂ σ K₂ d) :
    HasGauge (E₁ ∪ E₂) σ (K₁ + K₂) d := by
  classical
  refine ⟨add_nonneg h₁.1 h₂.1, fun x r R hr hrR => ?_⟩
  obtain ⟨F₁, hF₁, hcov₁⟩ := h₁.2 x r R hr hrR
  obtain ⟨F₂, hF₂, hcov₂⟩ := h₂.2 x r R hr hrR
  refine ⟨F₁ ∪ F₂, ?_, ?_⟩
  · have hc : ((F₁ ∪ F₂).card : ℝ) ≤ F₁.card + F₂.card := by
      exact_mod_cast Finset.card_union_le F₁ F₂
    calc ((F₁ ∪ F₂).card : ℝ) ≤ F₁.card + F₂.card := hc
      _ ≤ K₁ * (R / r) ^ σ * (1 + Real.log (R / r)) ^ d
          + K₂ * (R / r) ^ σ * (1 + Real.log (R / r)) ^ d := add_le_add hF₁ hF₂
      _ = (K₁ + K₂) * (R / r) ^ σ * (1 + Real.log (R / r)) ^ d := by ring
  · rintro p ⟨hp | hp, hpx⟩
    · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hcov₁ ⟨hp, hpx⟩)
      exact mem_iUnion₂.mpr ⟨q, Finset.mem_union_left _ hq, hpq⟩
    · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hcov₂ ⟨hp, hpx⟩)
      exact mem_iUnion₂.mpr ⟨q, Finset.mem_union_right _ hq, hpq⟩

/-- The union of the first `N` sets of a sequence with a common gauge. -/
theorem hasGauge_iUnion_lt {E : ℕ → Set X} (N : ℕ)
    (h : ∀ m < N, HasGauge (E m) σ K d) :
    HasGauge (⋃ m, ⋃ (_ : m < N), E m) σ (N * K) d := by
  induction N with
  | zero =>
    refine ⟨by simp, fun x r R hr hrR => ⟨∅, by simp, by simp⟩⟩
  | succ N ih =>
    have h1 := (ih fun m hm => h m (hm.trans (Nat.lt_succ_self N))).union
      (h N (Nat.lt_succ_self N))
    rw [Set.biUnion_lt_succ]
    have h3 : ((N + 1 : ℕ) : ℝ) * K = N * K + K := by push_cast; ring
    rw [h3]
    exact h1

/-- (G4) A subset of a finite set with `M` points has gauge `(0, M, 0)`. -/
theorem hasGauge_of_subset_finset (F : Finset X) (hE : E ⊆ ↑F) : HasGauge E 0 F.card 0 := by
  refine ⟨Nat.cast_nonneg _, fun x r R hr hrR => ⟨F, by simp, ?_⟩⟩
  rintro p ⟨hp, -⟩
  exact mem_iUnion₂.mpr ⟨p, Finset.mem_coe.mp (hE hp), mem_closedBall_self hr.le⟩

/-- (G4) The image of `{0, …, M - 1}` has gauge `(0, M, 0)`. -/
theorem hasGauge_image_lt (g : ℕ → X) (M : ℕ) : HasGauge (g '' {j | j < M}) 0 M 0 := by
  classical
  have hsub : g '' {j | j < M} ⊆ ↑((Finset.range M).image g) := by
    rintro _ ⟨j, hj, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_range.mpr hj))
  refine (hasGauge_of_subset_finset _ hsub).mono le_rfl ?_ le_rfl
  have hc : ((Finset.range M).image g).card ≤ M := by
    simpa using Finset.card_image_le (s := Finset.range M) (f := g)
  exact_mod_cast hc

/-- (G4) A set with at most one point has gauge `(0, 1, 0)`. -/
theorem hasGauge_of_subsingleton (hE : E.Subsingleton) : HasGauge E 0 1 0 := by
  rcases hE.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  · have h0 := hasGauge_of_subset_finset (E := (∅ : Set X)) (∅ : Finset X) (by simp)
    exact h0.mono le_rfl (by simp) le_rfl
  · have h1 := hasGauge_of_subset_finset (E := ({p} : Set X)) ({p} : Finset X) (by simp)
    simpa using h1

end Basic

/-- (G3) Two families of points with the same index set, whose mutual distances agree up to the
factors `α ≤ β` with `β ≤ Λ α`. If the first family has gauge `(σ, K, d)`, the second has gauge
`(σ, (4Λ) ^ (d + 1) K, d)`. -/
theorem HasGauge.image_bilip {X Y ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : Set ι} {f : ι → X} {g : ι → Y} {σ K α β Λ : ℝ} {d : ℕ}
    (h : HasGauge (f '' S) σ K d) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hα : 0 < α) (hαβ : α ≤ β)
    (hΛ : β ≤ Λ * α)
    (hlip : ∀ i ∈ S, ∀ j ∈ S, α * dist (f i) (f j) ≤ dist (g i) (g j) ∧
      dist (g i) (g j) ≤ β * dist (f i) (f j)) :
    HasGauge (g '' S) σ ((4 * Λ) ^ (d + 1) * K) d := by
  classical
  obtain ⟨hK, hgauge⟩ := h
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hΛ1 : 1 ≤ Λ := by
    by_contra hcon
    have hcon' : Λ < 1 := not_le.mp hcon
    nlinarith
  have h4Λ : 1 ≤ 4 * Λ := by linarith
  have h4Λ0 : 0 < 4 * Λ := by linarith
  refine ⟨mul_nonneg (pow_nonneg h4Λ0.le _) hK, fun y r R hr hrR => ?_⟩
  have hu : 1 ≤ R / r := one_le_ratio hr hrR
  have hu0 : 0 < R / r := by linarith
  have hL : 1 ≤ 1 + Real.log (R / r) := one_le_one_add_log hu
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  by_cases hex : ∃ i ∈ S, g i ∈ closedBall y R
  swap
  · refine ⟨∅, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h4Λ0.le _) hK)
        (Real.rpow_nonneg hu0.le σ)) (pow_nonneg (by linarith) d)
    · rintro _ ⟨⟨i, hi, rfl⟩, hy⟩
      exact absurd ⟨i, hi, hy⟩ hex
  obtain ⟨i₀, hi₀, hy₀⟩ := hex
  -- the radii for the first family
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = r / (2 * β) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = 2 * R / α := ⟨_, rfl⟩
  have hr'0 : 0 < r' := by rw [hr']; positivity
  have hr'R' : r' ≤ R' := by
    rw [hr', hR', div_le_div_iff₀ (by positivity) hα]
    nlinarith
  obtain ⟨𝓕, hcard, hcov⟩ := hgauge (f i₀) r' R' hr'0 hr'R'
  -- for each centre, an index whose point of the first family is near that centre
  let pick : X → ι := fun q =>
    if hq : ∃ i ∈ S, f i ∈ closedBall q r' then hq.choose else i₀
  have hpick : ∀ q, (∃ i ∈ S, f i ∈ closedBall q r') →
      pick q ∈ S ∧ f (pick q) ∈ closedBall q r' := by
    intro q hq
    have hpq : pick q = hq.choose := dite_eq_left hq
    rw [hpq]
    exact hq.choose_spec
  refine ⟨𝓕.image (fun q => g (pick q)), ?_, ?_⟩
  · have hc1 : ((𝓕.image (fun q => g (pick q))).card : ℝ) ≤ 𝓕.card := by
      exact_mod_cast Finset.card_image_le
    have hratio : R' / r' = (4 * β / α) * (R / r) := by
      rw [hR', hr']
      field_simp
      ring
    have hc : 4 * β / α ≤ 4 * Λ := by
      rw [div_le_iff₀ hα]
      linarith
    have hc4 : 1 ≤ 4 * β / α := by
      rw [le_div_iff₀ hα]
      linarith
    have hv1 : 1 ≤ R' / r' := by
      rw [hratio]
      exact one_le_mul_of_one_le_of_one_le hc4 hu
    have hvle : R' / r' ≤ 4 * Λ * (R / r) := by
      rw [hratio]
      exact mul_le_mul_of_nonneg_right hc hu0.le
    have hpow : (R' / r') ^ σ ≤ 4 * Λ * (R / r) ^ σ := by
      calc (R' / r') ^ σ ≤ (4 * Λ * (R / r)) ^ σ := Real.rpow_le_rpow (by linarith) hvle hσ0
        _ = (4 * Λ) ^ σ * (R / r) ^ σ := Real.mul_rpow h4Λ0.le hu0.le
        _ ≤ (4 * Λ) * (R / r) ^ σ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu0.le σ)
          calc (4 * Λ) ^ σ ≤ (4 * Λ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h4Λ hσ1
            _ = 4 * Λ := Real.rpow_one _
    have hlogv : 0 ≤ Real.log (R' / r') := Real.log_nonneg hv1
    have hlog : 1 + Real.log (R' / r') ≤ 4 * Λ * (1 + Real.log (R / r)) := by
      have h1 : Real.log (R' / r') ≤ Real.log (4 * Λ * (R / r)) :=
        Real.log_le_log (by linarith) hvle
      have h2 : Real.log (4 * Λ * (R / r)) = Real.log (4 * Λ) + Real.log (R / r) :=
        Real.log_mul h4Λ0.ne' hu0.ne'
      have h3 : Real.log (4 * Λ) ≤ 4 * Λ - 1 := Real.log_le_sub_one_of_pos h4Λ0
      have h4 : 0 ≤ Real.log (R / r) := Real.log_nonneg hu
      nlinarith [mul_nonneg (sub_nonneg.mpr h4Λ) h4]
    have hlogpow : (1 + Real.log (R' / r')) ^ d ≤ (4 * Λ) ^ d * (1 + Real.log (R / r)) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) hlog d
    calc ((𝓕.image (fun q => g (pick q))).card : ℝ) ≤ 𝓕.card := hc1
      _ ≤ K * (R' / r') ^ σ * (1 + Real.log (R' / r')) ^ d := hcard
      _ ≤ K * (4 * Λ * (R / r) ^ σ) * ((4 * Λ) ^ d * (1 + Real.log (R / r)) ^ d) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hK) hlogpow
          · exact pow_nonneg (by linarith) d
          · exact mul_nonneg hK (mul_nonneg h4Λ0.le (Real.rpow_nonneg hu0.le σ))
      _ = (4 * Λ) ^ (d + 1) * K * (R / r) ^ σ * (1 + Real.log (R / r)) ^ d := by ring
  · rintro _ ⟨⟨i, hi, rfl⟩, hy⟩
    rw [mem_closedBall] at hy hy₀
    have hd1 : dist (g i) (g i₀) ≤ 2 * R := by
      have := dist_triangle_right (g i) (g i₀) y
      linarith
    have hd2 : dist (f i) (f i₀) ≤ R' := by
      rw [hR', le_div_iff₀ hα]
      have := (hlip i hi i₀ hi₀).1
      linarith
    have hmem : f i ∈ f '' S ∩ closedBall (f i₀) R' :=
      ⟨mem_image_of_mem f hi, mem_closedBall.mpr hd2⟩
    obtain ⟨q, hq, hfq⟩ := mem_iUnion₂.mp (hcov hmem)
    obtain ⟨hpS, hpq⟩ := hpick q ⟨i, hi, hfq⟩
    rw [mem_closedBall] at hfq hpq
    have hd3 : dist (f i) (f (pick q)) ≤ 2 * r' := by
      have := dist_triangle_right (f i) (f (pick q)) q
      linarith
    have hd4 : dist (g i) (g (pick q)) ≤ r := by
      have h1 := (hlip i hi (pick q) hpS).2
      have h2 : β * (2 * r') = r := by
        rw [hr']
        field_simp
      have h3 : β * dist (f i) (f (pick q)) ≤ β * (2 * r') :=
        mul_le_mul_of_nonneg_left hd3 hβ.le
      linarith
    exact mem_iUnion₂.mpr ⟨g (pick q), Finset.mem_image_of_mem _ hq, mem_closedBall.mpr hd4⟩

/-- A sequence that falls by the factor 16 at each step falls by `16 ^ k` in `k` steps. -/
theorem lacunary_le_div_pow {a : ℕ → ℝ} (hlac : ∀ m, a (m + 1) ≤ a m / 16) (m k : ℕ) :
    a (m + k) ≤ a m / 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a (m + (k + 1)) = a (m + k + 1) := by rw [add_assoc]
      _ ≤ a (m + k) / 16 := hlac _
      _ ≤ a m / 16 ^ k / 16 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = a m / 16 ^ (k + 1) := by rw [pow_succ, div_div]

/-- A positive sequence that falls by the factor 16 at each step is antitone. -/
theorem lacunary_antitone {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (hlac : ∀ m, a (m + 1) ≤ a m / 16) :
    Antitone a := by
  refine antitone_nat_of_succ_le fun m => ?_
  have h1 := hlac m
  have h2 := ha m
  linarith

/-- A finite set of indices of a sequence that falls by the factor 16 at each step, with all
values in `(lo, hi]`, has at most `1 + log (hi / lo)` elements. -/
theorem card_le_of_lacunary {a : ℕ → ℝ} (hlac : ∀ m, a (m + 1) ≤ a m / 16)
    (I : Finset ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi)
    (hI : ∀ m ∈ I, lo < a m ∧ a m ≤ hi) :
    (I.card : ℝ) ≤ 1 + Real.log (hi / lo) := by
  have hratio : 1 ≤ hi / lo := (one_le_div hlo).mpr hlohi
  rcases I.eq_empty_or_nonempty with rfl | hne
  · have := Real.log_nonneg hratio
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = I.min' hne := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂, m₂ = I.max' hne := ⟨_, rfl⟩
  have hle : m₁ ≤ m₂ := by
    rw [hm₁, hm₂]
    exact Finset.min'_le_max' I hne
  have hsub : I ⊆ Finset.Icc m₁ m₂ := fun m hm =>
    Finset.mem_Icc.mpr ⟨hm₁ ▸ Finset.min'_le I m hm, hm₂ ▸ Finset.le_max' I m hm⟩
  have hcard : I.card ≤ m₂ + 1 - m₁ := by
    have h := Finset.card_le_card hsub
    rwa [Nat.card_Icc] at h
  obtain ⟨k, hk⟩ : ∃ k, m₂ = m₁ + k := ⟨m₂ - m₁, by omega⟩
  have h1 : lo < a m₂ := (hI m₂ (hm₂ ▸ Finset.max'_mem I hne)).1
  have h2 : a m₁ ≤ hi := (hI m₁ (hm₁ ▸ Finset.min'_mem I hne)).2
  have h3 : a m₂ ≤ a m₁ / 16 ^ k := by
    rw [hk]
    exact lacunary_le_div_pow hlac m₁ k
  have h16 : (0 : ℝ) < 16 ^ k := by positivity
  have h4 : (16 : ℝ) ^ k < hi / lo := by
    rw [lt_div_iff₀ hlo]
    have h5 : a m₁ / 16 ^ k ≤ hi / 16 ^ k := div_le_div_of_nonneg_right h2 h16.le
    have h6 : lo < hi / 16 ^ k := by linarith
    rw [lt_div_iff₀ h16] at h6
    linarith
  have h5 : (k : ℝ) * Real.log 16 < Real.log (hi / lo) := by
    rw [← Real.log_pow]
    exact Real.log_lt_log h16 h4
  have h6 : (1 : ℝ) ≤ Real.log 16 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h7 : (I.card : ℝ) ≤ k + 1 := by
    have h8 : I.card ≤ k + 1 := by omega
    exact_mod_cast h8
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr h6)]

/-- **Lemma G (gluing).** Sets `E m` with a common gauge `(σ, K, d)` that lie in the rings
`a m / 2 ≤ dist p o ≤ 2 a m` about a point `o`, where `a (m + 1) ≤ a m / 16`. Their union with
the point `o` has gauge `(σ, 12 K + 1, d + 1)`. -/
theorem HasGauge.glue {X : Type*} [PseudoMetricSpace X] (o : X) {a : ℕ → ℝ} {E : ℕ → Set X}
    {σ K : ℝ} {d : ℕ} (hσ : 0 ≤ σ) (ha : ∀ m, 0 < a m) (hlac : ∀ m, a (m + 1) ≤ a m / 16)
    (hE : ∀ m, ∀ p ∈ E m, a m / 2 ≤ dist p o ∧ dist p o ≤ 2 * a m)
    (hg : ∀ m, HasGauge (E m) σ K d) :
    HasGauge ({o} ∪ ⋃ m, E m) σ (12 * K + 1) (d + 1) := by
  classical
  have hK : 0 ≤ K := (hg 0).1
  have hanti : Antitone a := lacunary_antitone ha hlac
  refine ⟨by linarith, fun x r R hr hrR => ?_⟩
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hu : 1 ≤ R / r := one_le_ratio hr hrR
  have hu0 : 0 < R / r := by linarith
  have hlogu : 0 ≤ Real.log (R / r) := Real.log_nonneg hu
  have hL : 1 ≤ 1 + Real.log (R / r) := by linarith
  -- from the index `N₀` on, the whole ring lies in the ball of radius `r` about `o`
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ m, N₀ ≤ m → 2 * a m ≤ r := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * a 0 / r) (by norm_num : (1 : ℝ) < 16)
    refine ⟨n, fun m hm => ?_⟩
    have h1 : a m ≤ a n := hanti hm
    have h2 : a n ≤ a 0 / 16 ^ n := by simpa using lacunary_le_div_pow hlac 0 n
    have h16 : (0 : ℝ) < 16 ^ n := by positivity
    have h3 : 2 * a 0 < 16 ^ n * r := by rwa [div_lt_iff₀ hr] at hn
    have h4 : a 0 / 16 ^ n ≤ r / 2 := by
      rw [div_le_iff₀ h16]
      nlinarith
    linarith
  choose F hFcard hFcov using fun m => (hg m).2 x r R hr hrR
  -- the indices whose ring is too large for one ball and meets the ball about `x`
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = (Finset.range N₀).filter
      (fun m => r < 2 * a m ∧ (E m ∩ closedBall x R).Nonempty) := ⟨_, rfl⟩
  have hImem : ∀ m, m ∈ I ↔ m < N₀ ∧ r < 2 * a m ∧ (E m ∩ closedBall x R).Nonempty := by
    intro m
    rw [hI, Finset.mem_filter, Finset.mem_range]
  refine ⟨insert o (I.biUnion F), ?_, ?_⟩
  · -- the count
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = K * (R / r) ^ σ * (1 + Real.log (R / r)) ^ d := ⟨_, rfl⟩
    have hB0 : 0 ≤ B := by
      rw [hB]
      exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hu0.le σ)) (pow_nonneg (by linarith) d)
    have hc1 : ((insert o (I.biUnion F)).card : ℝ) ≤ 1 + I.card * B := by
      have h1 : (insert o (I.biUnion F)).card ≤ (I.biUnion F).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : (I.biUnion F).card ≤ ∑ m ∈ I, (F m).card := Finset.card_biUnion_le
      have h3 : ((∑ m ∈ I, (F m).card : ℕ) : ℝ) ≤ I.card * B := by
        rw [Nat.cast_sum]
        calc ∑ m ∈ I, ((F m).card : ℝ) ≤ ∑ _m ∈ I, B :=
              Finset.sum_le_sum fun m _ => hB ▸ hFcard m
          _ = I.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
      have h4 : ((insert o (I.biUnion F)).card : ℝ) ≤ (∑ m ∈ I, (F m).card : ℕ) + 1 := by
        exact_mod_cast h1.trans (Nat.add_le_add_right h2 1)
      linarith
    have hcardI : (I.card : ℝ) ≤ 12 * (1 + Real.log (R / r)) := by
      -- of two indices of `I`, the smaller one has a value at most `16 R / 3`
      have hbig : ∀ m ∈ I, ∀ m' ∈ I, m < m' → a m ≤ 16 * R / 3 := by
        intro m hm m' hm' hlt
        obtain ⟨-, -, p, hpE, hpx⟩ := (hImem m).mp hm
        obtain ⟨-, -, p', hpE', hpx'⟩ := (hImem m').mp hm'
        rw [mem_closedBall] at hpx hpx'
        have h1 : dist p p' ≤ 2 * R := by
          have := dist_triangle_right p p' x
          linarith
        have h2 : dist p o ≤ dist p p' + dist p' o := dist_triangle p p' o
        have h3 := (hE m p hpE).1
        have h4 := (hE m' p' hpE').2
        have h5 : a m' ≤ a (m + 1) := hanti (Nat.succ_le_of_lt hlt)
        have h6 := hlac m
        linarith
      have hsplit : (I.filter (fun m => 16 * R / 3 < a m)).card
          + (I.filter (fun m => ¬ 16 * R / 3 < a m)).card = I.card :=
        Finset.card_filter_add_card_filter_not _
      have h₁ : (I.filter (fun m => 16 * R / 3 < a m)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro m hm m' hm'
        rw [Finset.mem_filter] at hm hm'
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hbig m hm.1 m' hm'.1 hlt
          linarith [hm.2]
        · have := hbig m' hm'.1 m hm.1 hlt
          linarith [hm'.2]
      have h₂ : ((I.filter (fun m => ¬ 16 * R / 3 < a m)).card : ℝ)
          ≤ 1 + Real.log (16 * R / 3 / (r / 2)) := by
        apply card_le_of_lacunary hlac _ (by positivity) (by linarith)
        intro m hm
        rw [Finset.mem_filter] at hm
        obtain ⟨hmI, hm2⟩ := hm
        have h1 := ((hImem m).mp hmI).2.1
        exact ⟨by linarith, not_lt.mp hm2⟩
      have h₃ : Real.log (16 * R / 3 / (r / 2)) ≤ 10 + Real.log (R / r) := by
        have e : 16 * R / 3 / (r / 2) = 32 / 3 * (R / r) := by
          field_simp
          ring
        rw [e, Real.log_mul (by norm_num) hu0.ne']
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32 / 3)
        linarith
      have h₄ : (I.card : ℝ) = ((I.filter (fun m => 16 * R / 3 < a m)).card : ℝ)
          + ((I.filter (fun m => ¬ 16 * R / 3 < a m)).card : ℝ) := by
        exact_mod_cast hsplit.symm
      have h₅ : ((I.filter (fun m => 16 * R / 3 < a m)).card : ℝ) ≤ 1 := by
        exact_mod_cast h₁
      linarith
    have hone : 1 ≤ (R / r) ^ σ * ((1 + Real.log (R / r)) ^ d * (1 + Real.log (R / r))) := by
      rw [← pow_succ]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hu hσ) (one_le_pow₀ hL)
    calc ((insert o (I.biUnion F)).card : ℝ) ≤ 1 + I.card * B := hc1
      _ ≤ 1 + 12 * (1 + Real.log (R / r)) * B := by
          have := mul_le_mul_of_nonneg_right hcardI hB0
          linarith
      _ ≤ (12 * K + 1) * (R / r) ^ σ * (1 + Real.log (R / r)) ^ (d + 1) := by
          rw [hB, pow_succ]
          linarith
  · -- the cover
    rintro p ⟨hp | hp, hpx⟩
    · rw [mem_singleton_iff] at hp
      rw [hp]
      exact mem_iUnion₂.mpr ⟨o, Finset.mem_insert_self _ _, mem_closedBall_self hr.le⟩
    · obtain ⟨m, hpm⟩ := mem_iUnion.mp hp
      by_cases hm : 2 * a m ≤ r
      · refine mem_iUnion₂.mpr ⟨o, Finset.mem_insert_self _ _, mem_closedBall.mpr ?_⟩
        have := (hE m p hpm).2
        linarith
      · have hm' : r < 2 * a m := not_le.mp hm
        have hmN : m < N₀ := by
          by_contra hcon
          exact hm (hN₀ m (not_lt.mp hcon))
        have hmI : m ∈ I := (hImem m).mpr ⟨hmN, hm', ⟨p, hpm, hpx⟩⟩
        obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hFcov m ⟨hpm, hpx⟩)
        exact mem_iUnion₂.mpr
          ⟨q, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨m, hmI, hq⟩), hpq⟩

/-- (G5) A set with gauge `(σ, K, d)` has Assouad dimension at most `t`, for every `t > σ`. -/
theorem HasGauge.assouadDimLE {X : Type*} [PseudoMetricSpace X] {E : Set X} {σ K t : ℝ} {d : ℕ}
    (h : HasGauge E σ K d) (ht : σ < t) : AssouadDimLE E t := by
  obtain ⟨hK, hgauge⟩ := h
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (t - σ) / (d + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact div_pos (by linarith) hd1
  have h1δ : 0 < 1 + 1 / δ := by positivity
  refine ⟨K * (1 + 1 / δ) ^ d, fun p _ r R hr hrR => ?_⟩
  obtain ⟨F, hF, hcov⟩ := hgauge p r R hr hrR
  refine ⟨F, hF.trans ?_, hcov⟩
  have hu : 1 ≤ R / r := one_le_ratio hr hrR
  have hu0 : 0 < R / r := by linarith
  have hlog0 : 0 ≤ Real.log (R / r) := Real.log_nonneg hu
  have h1 : Real.log (R / r) ≤ (R / r) ^ δ / δ := Real.log_le_rpow_div hu0.le hδ0
  have h2 : 1 ≤ (R / r) ^ δ := Real.one_le_rpow hu hδ0.le
  have h3 : 1 + Real.log (R / r) ≤ (1 + 1 / δ) * (R / r) ^ δ := by
    have e : (1 + 1 / δ) * (R / r) ^ δ = (R / r) ^ δ + (R / r) ^ δ / δ := by ring
    linarith
  have hexp : δ * (d : ℝ) ≤ t - σ := by
    have e : δ * ((d : ℝ) + 1) = t - σ := by
      rw [hδ]
      field_simp
    nlinarith
  have h4 : (1 + Real.log (R / r)) ^ d ≤ (1 + 1 / δ) ^ d * (R / r) ^ (t - σ) := by
    calc (1 + Real.log (R / r)) ^ d ≤ ((1 + 1 / δ) * (R / r) ^ δ) ^ d :=
          pow_le_pow_left₀ (by linarith) h3 d
      _ = (1 + 1 / δ) ^ d * ((R / r) ^ δ) ^ d := mul_pow _ _ _
      _ = (1 + 1 / δ) ^ d * (R / r) ^ (δ * (d : ℝ)) := by
          rw [Real.rpow_mul hu0.le, Real.rpow_natCast]
      _ ≤ (1 + 1 / δ) ^ d * (R / r) ^ (t - σ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu hexp)
            (pow_nonneg h1δ.le d)
  calc K * (R / r) ^ σ * (1 + Real.log (R / r)) ^ d
      ≤ K * (R / r) ^ σ * ((1 + 1 / δ) ^ d * (R / r) ^ (t - σ)) :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg hK (Real.rpow_nonneg hu0.le σ))
    _ = K * (1 + 1 / δ) ^ d * ((R / r) ^ σ * (R / r) ^ (t - σ)) := by ring
    _ = K * (1 + 1 / δ) ^ d * (R / r) ^ t := by
        rw [← Real.rpow_add hu0]
        congr 2
        ring

/-- No negative number bounds the Assouad dimension of a non-empty set. -/
theorem not_assouadDimLE_of_neg {X : Type*} [PseudoMetricSpace X] {E : Set X} {t : ℝ}
    (hE : E.Nonempty) (ht : t < 0) : ¬ AssouadDimLE E t := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hp⟩ := hE
  have hC1 : (1 : ℝ) ≤ |C| + 1 := by
    have := abs_nonneg C
    linarith
  have hC0 : (0 : ℝ) < |C| + 1 := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (|C| + 1) ^ (-1 / t) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact Real.one_le_rpow hC1 (div_nonneg_of_nonpos (by norm_num) ht.le)
  have hRt : R ^ t = (|C| + 1)⁻¹ := by
    have ht0 : t ≠ 0 := ht.ne
    have e : -1 / t * t = -1 := by
      field_simp
    rw [hR, ← Real.rpow_mul hC0.le, e, Real.rpow_neg_one]
  obtain ⟨F, hF, hcov⟩ := hC p hp 1 R one_pos hR1
  have hlt : (F.card : ℝ) < 1 := by
    calc (F.card : ℝ) ≤ C * (R / 1) ^ t := hF
      _ = C * (|C| + 1)⁻¹ := by rw [div_one, hRt]
      _ ≤ |C| * (|C| + 1)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr hC0.le)
      _ < 1 := by
          rw [← div_eq_mul_inv, div_lt_one hC0]
          linarith
  have hF0 : F = ∅ := by
    have h1 : F.card < 1 := by exact_mod_cast hlt
    exact Finset.card_eq_zero.mp (by omega)
  have hmem := hcov ⟨hp, mem_closedBall_self (by linarith)⟩
  rw [hF0] at hmem
  simp at hmem

end Fractals.Profile
