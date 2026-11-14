/-
Level sets of Hölder and count-Hölder functions are porous. Question 6.2 of Yu, Selmi, Liu and
Liang (arXiv:2610.37477) asks whether a count-Hölder function can have a level set of full upper
box dimension 1. If the function is also Hölder of the same order, the answer is no: every level
set has Assouad dimension at most one number `s < 1`.
-/
import Mathlib
import Fractals.Assouad

open Set

namespace Fractals

/-- `f` is Hölder of order `α` on `[0, 1]`, with constant `C`. -/
def HolderOn01 (f : ℝ → ℝ) (C α : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, |f x - f x'| ≤ C * |x - x'| ^ α

/-- `f` is count-Hölder of order `α` on `[0, 1]` in the sense of arXiv:2610.37477
(Definition 2.4): its oscillation on `[t - δ, t + δ] ∩ [0, 1]` is at least `c * δ ^ α`, for every
`t` in `[0, 1]` and every `0 < δ ≤ δ₀`. -/
def CountHolderOn01 (f : ℝ → ℝ) (c α δ₀ : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ x' ∈ Icc (0 : ℝ) 1, |x - t| ≤ δ ∧ |x' - t| ≤ δ ∧
      c * δ ^ α ≤ f x' - f x

/-! The helper lemmas are in the namespace `Fractals.Porous`. -/

namespace Porous

/-- Near every point of a level set, at every small scale, there is a hole: an interval of length
proportional to the scale on which the function does not take that value. -/
theorem exists_hole {f : ℝ → ℝ} {C c α δ₀ : ℝ} (hα0 : 0 < α) (hc : 0 < c)
    (hH : HolderOn01 f C α) (hCH : CountHolderOn01 f c α δ₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ x ∈ Icc (0 : ℝ) 1, |x - t| ≤ δ ∧
        ∀ x' ∈ Icc (0 : ℝ) 1, |x' - x| < η * δ → f x' ≠ f t := by
  set C' := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hH' : ∀ x ∈ Icc (0:ℝ) 1, ∀ x' ∈ Icc (0:ℝ) 1, |f x - f x'| ≤ C' * |x - x'| ^ α := by
    intro x hx x' hx'
    have h1 := hH x hx x' hx'
    have h2 : 0 ≤ |x - x'| ^ α := Real.rpow_nonneg (abs_nonneg _) _
    have h3 : C ≤ C' := le_max_left _ _
    have h4 : C * |x - x'| ^ α ≤ C' * |x - x'| ^ α := mul_le_mul_of_nonneg_right h3 h2
    linarith
  set a := c / (4 * C') with ha
  have ha0 : 0 < a := by positivity
  have hη0 : 0 < min 1 (a ^ (1 / α)) := lt_min one_pos (Real.rpow_pos_of_pos ha0 _)
  refine ⟨min 1 (a ^ (1 / α)), hη0, min_le_left _ _, ?_⟩
  intro t ht δ hδ hδδ₀
  set η := min 1 (a ^ (1 / α)) with hη
  have hηα : η ^ α ≤ a := by
    calc η ^ α ≤ (a ^ (1 / α)) ^ α := Real.rpow_le_rpow hη0.le (min_le_right _ _) hα0.le
      _ = a := by rw [← Real.rpow_mul ha0.le, one_div, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have key : ∀ z ∈ Icc (0:ℝ) 1, |z - t| ≤ δ → c * δ ^ α / 2 ≤ |f z - f t| →
      ∃ x ∈ Icc (0 : ℝ) 1, |x - t| ≤ δ ∧
        ∀ x' ∈ Icc (0 : ℝ) 1, |x' - x| < η * δ → f x' ≠ f t := by
    intro z hz hzt hfz
    refine ⟨z, hz, hzt, ?_⟩
    intro x' hx' hx'z heq
    have h1 := hH' x' hx' z hz
    have h2 : |x' - z| ^ α ≤ (η * δ) ^ α := Real.rpow_le_rpow (abs_nonneg _) hx'z.le hα0.le
    rw [Real.mul_rpow hη0.le hδ.le] at h2
    have h3 : C' * (η ^ α * δ ^ α) ≤ C' * (a * δ ^ α) := by
      apply mul_le_mul_of_nonneg_left _ hC'pos.le
      exact mul_le_mul_of_nonneg_right hηα hδα.le
    have h4 : C' * (a * δ ^ α) = c * δ ^ α / 4 := by
      rw [ha]; field_simp
    rw [heq] at h1
    have h5 : |f t - f z| = |f z - f t| := abs_sub_comm _ _
    have h6 : 0 < c * δ ^ α := mul_pos hc hδα
    have h7 : C' * |x' - z| ^ α ≤ C' * (η ^ α * δ ^ α) := mul_le_mul_of_nonneg_left h2 hC'pos.le
    linarith
  obtain ⟨x, hx, x', hx', hxt, hx't, hosc⟩ := hCH t ht δ hδ hδδ₀
  by_cases hcase : c * δ ^ α / 2 ≤ |f x - f t|
  · exact key x hx hxt hcase
  · apply key x' hx' hx't
    push Not at hcase
    rw [abs_lt] at hcase
    exact le_trans (by linarith) (le_abs_self _)

/-- A point of `[u, u + K h]` lies in one of the `K` pieces `[u + i h, u + i h + h]`. -/
theorem exists_piece {u h x : ℝ} {K : ℕ} (hK : 0 < K) (hh : 0 < h) (hx : u ≤ x)
    (hx' : x ≤ u + K * h) : ∃ i < K, u + i * h ≤ x ∧ x ≤ u + i * h + h := by
  have hq : 0 ≤ (x - u) / h := div_nonneg (by linarith) hh.le
  by_cases hi : ⌊(x - u) / h⌋₊ < K
  · refine ⟨⌊(x - u) / h⌋₊, hi, ?_, ?_⟩
    · have h1 := Nat.floor_le hq
      rw [le_div_iff₀ hh] at h1
      linarith
    · have h1 := Nat.lt_floor_add_one ((x - u) / h)
      rw [div_lt_iff₀ hh, add_one_mul] at h1
      linarith
  · push Not at hi
    have h1 : (K : ℝ) ≤ ⌊(x - u) / h⌋₊ := by exact_mod_cast hi
    have h2 := Nat.floor_le hq
    have h3 : (K : ℝ) ≤ (x - u) / h := h1.trans h2
    rw [le_div_iff₀ hh] at h3
    have h4 : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub hK]; simp
    refine ⟨K - 1, Nat.sub_lt hK one_pos, ?_, ?_⟩
    · rw [h4]
      have e : ((K : ℝ) - 1) * h = K * h - h := by ring
      rw [e]; linarith
    · rw [h4]
      have e : ((K : ℝ) - 1) * h = K * h - h := by ring
      rw [e]; linarith

/-- A point `m` of `[u, u + K h)` has a piece `[u + i h, u + i h + h]` with `i < K` that starts
in `(m - h, m]`. -/
theorem exists_piece_near {u h m : ℝ} {K : ℕ} (hh : 0 < h) (hm : u ≤ m) (hm' : m < u + K * h) :
    ∃ i < K, m - h < u + i * h ∧ u + i * h ≤ m := by
  have hq : 0 ≤ (m - u) / h := div_nonneg (by linarith) hh.le
  refine ⟨⌊(m - u) / h⌋₊, ?_, ?_, ?_⟩
  · apply (Nat.floor_lt hq).mpr
    rw [div_lt_iff₀ hh]; linarith
  · have h1 := Nat.lt_floor_add_one ((m - u) / h)
    rw [div_lt_iff₀ hh, add_one_mul] at h1
    linarith
  · have h1 := Nat.floor_le hq
    rw [le_div_iff₀ hh] at h1
    linarith

/-- One step: the level set meets at most `K - 1` of the `K` pieces of an interval of length
`ℓ ≤ 6 δ₀`. -/
theorem one_step {f : ℝ → ℝ} {η δ₀ y : ℝ} {K : ℕ} (_hη : 0 < η) (hη1 : η ≤ 1)
    (hK : 12 ≤ (K : ℝ) * η)
    (hole : ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ x ∈ Icc (0 : ℝ) 1, |x - t| ≤ δ ∧ ∀ x' ∈ Icc (0 : ℝ) 1, |x' - x| < η * δ → f x' ≠ f t)
    {u ℓ : ℝ} (hℓ : 0 < ℓ) (hℓδ : ℓ ≤ 6 * δ₀) :
    ∃ G : Finset ℝ, G.card ≤ K - 1 ∧
      {x ∈ Icc (0 : ℝ) 1 | f x = y} ∩ Icc u (u + ℓ) ⊆ ⋃ v ∈ G, Icc v (v + ℓ / K) := by
  have hKη : (K : ℝ) * η ≤ K := mul_le_of_le_one_right (Nat.cast_nonneg _) hη1
  have hKpos : (0 : ℝ) < K := by linarith
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hK0 : 0 < K := by exact_mod_cast hKpos
  set h := ℓ / K with hh_def
  have hh : 0 < h := div_pos hℓ hKpos
  have hKh : (K : ℝ) * h = ℓ := by rw [hh_def]; field_simp
  have h12 : 12 * h ≤ η * ℓ := by
    have := mul_le_mul_of_nonneg_right hK hh.le
    rw [← hKh]; linarith
  have hηℓ : η * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hη1
  have hmiss : ∃ i₀ < K, ∀ z ∈ Icc (u + i₀ * h) (u + i₀ * h + h),
      ¬ (z ∈ Icc (0 : ℝ) 1 ∧ f z = y) := by
    by_cases hmid : ∃ t ∈ Icc (0 : ℝ) 1, f t = y ∧ u + ℓ / 3 ≤ t ∧ t ≤ u + 2 * ℓ / 3
    · obtain ⟨t, ht, hty, ht1, ht2⟩ := hmid
      obtain ⟨x, hx, hxt, hfree⟩ := hole t ht (ℓ / 6) (by positivity) (by linarith)
      rw [abs_le] at hxt
      obtain ⟨i, hi, hi1, hi2⟩ := exists_piece_near (u := u) (m := x) (K := K) hh
        (by linarith) (by rw [hKh]; linarith)
      refine ⟨i, hi, ?_⟩
      rintro z ⟨hz1, hz2⟩ ⟨hz, hzy⟩
      apply hfree z hz _ (hzy.trans hty.symm)
      rw [abs_lt]; constructor <;> linarith
    · obtain ⟨i, hi, hi1, hi2⟩ := exists_piece_near (u := u) (m := u + ℓ / 2) (K := K) hh
        (by linarith) (by rw [hKh]; linarith)
      refine ⟨i, hi, ?_⟩
      rintro z ⟨hz1, hz2⟩ ⟨hz, hzy⟩
      exact hmid ⟨z, hz, hzy, by linarith, by linarith⟩
  obtain ⟨i₀, hi₀, hmiss⟩ := hmiss
  refine ⟨((Finset.range K).erase i₀).image (fun i : ℕ => u + i * h), ?_, ?_⟩
  · calc _ ≤ ((Finset.range K).erase i₀).card := Finset.card_image_le
      _ = K - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi₀), Finset.card_range]
  · rintro z ⟨⟨hz, hzy⟩, hz1, hz2⟩
    obtain ⟨i, hi, hzi1, hzi2⟩ := exists_piece hK0 hh hz1 (by rw [hKh]; exact hz2)
    have hne : i ≠ i₀ := by
      rintro rfl
      exact hmiss z ⟨hzi1, hzi2⟩ ⟨hz, hzy⟩
    simp only [Set.mem_iUnion]
    refine ⟨u + i * h, ?_, hzi1, hzi2⟩
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range]
    exact ⟨i, ⟨hne, hi⟩, rfl⟩

/-- `n` steps: the level set meets at most `(K - 1) ^ n` of the `K ^ n` pieces of an interval
of length `ℓ ≤ 6 δ₀`. -/
theorem iterate_cover {f : ℝ → ℝ} {η δ₀ y : ℝ} {K : ℕ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hK : 12 ≤ (K : ℝ) * η)
    (hole : ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ x ∈ Icc (0 : ℝ) 1, |x - t| ≤ δ ∧ ∀ x' ∈ Icc (0 : ℝ) 1, |x' - x| < η * δ → f x' ≠ f t)
    (n : ℕ) : ∀ u ℓ : ℝ, 0 < ℓ → ℓ ≤ 6 * δ₀ → ∃ G : Finset ℝ, G.card ≤ (K - 1) ^ n ∧
      {x ∈ Icc (0 : ℝ) 1 | f x = y} ∩ Icc u (u + ℓ) ⊆
        ⋃ v ∈ G, Icc v (v + ℓ / (K : ℝ) ^ n) := by
  have hKη : (K : ℝ) * η ≤ K := mul_le_of_le_one_right (Nat.cast_nonneg _) hη1
  have hK1 : (1 : ℝ) ≤ K := by linarith
  induction n with
  | zero =>
    intro u ℓ _ _
    refine ⟨{u}, by simp, ?_⟩
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_singleton]
    exact ⟨u, rfl, by simpa using hz.2⟩
  | succ n ih =>
    intro u ℓ hℓ hℓδ
    obtain ⟨G, hGcard, hGcov⟩ := ih u ℓ hℓ hℓδ
    have hKn : (1 : ℝ) ≤ (K : ℝ) ^ n := one_le_pow₀ hK1
    have hpos : 0 < ℓ / (K : ℝ) ^ n := div_pos hℓ (by positivity)
    have hle : ℓ / (K : ℝ) ^ n ≤ 6 * δ₀ := le_trans (div_le_self hℓ.le hKn) hℓδ
    have step := fun v : ℝ => one_step (f := f) (y := y) hη hη1 hK hole (u := v) hpos hle
    choose H hHcard hHcov using step
    refine ⟨G.biUnion H, ?_, ?_⟩
    · calc (G.biUnion H).card ≤ ∑ v ∈ G, (H v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ G, (K - 1) := Finset.sum_le_sum (fun v _ => hHcard v)
        _ = G.card * (K - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (K - 1) ^ n * (K - 1) := Nat.mul_le_mul_right _ hGcard
        _ = (K - 1) ^ (n + 1) := (pow_succ _ _).symm
    · intro z hz
      have hz' := hGcov hz
      simp only [Set.mem_iUnion] at hz' ⊢
      obtain ⟨v, hv, hzv⟩ := hz'
      have hw := hHcov v ⟨hz.1, hzv⟩
      simp only [Set.mem_iUnion] at hw
      obtain ⟨w, hw, hzw⟩ := hw
      refine ⟨w, Finset.mem_biUnion.mpr ⟨v, hv, hw⟩, ?_⟩
      rwa [pow_succ, ← div_div]

/-- The cover at small scales, about any centre `p`. -/
theorem small_cover {f : ℝ → ℝ} {η δ₀ y : ℝ} {K : ℕ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hK : 12 ≤ (K : ℝ) * η)
    (hole : ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ x ∈ Icc (0 : ℝ) 1, |x - t| ≤ δ ∧ ∀ x' ∈ Icc (0 : ℝ) 1, |x' - x| < η * δ → f x' ≠ f t)
    {s : ℝ} (hs : s = Real.log ((K : ℝ) - 1) / Real.log K)
    (p r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 3 * δ₀) :
    ∃ F : Finset ℝ, (F.card : ℝ) ≤ ((K : ℝ) - 1) * (R / r) ^ s ∧
      {x ∈ Icc (0 : ℝ) 1 | f x = y} ∩ Metric.closedBall p R ⊆
        ⋃ q ∈ F, Metric.closedBall q r := by
  have hKη : (K : ℝ) * η ≤ K := mul_le_of_le_one_right (Nat.cast_nonneg _) hη1
  have hKgt : (1 : ℝ) < K := by linarith
  have ha0 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have ha1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by linarith
  have hK1n : 1 ≤ K := by exact_mod_cast hKgt.le
  have hR0 : 0 < R := lt_of_lt_of_le hr hrR
  have hx0 : 0 < R / r := div_pos hR0 hr
  have hx1 : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈Real.logb K (R / r)⌉₊ := ⟨_, rfl⟩
  have hlogb0 : 0 ≤ Real.logb K (R / r) := Real.logb_nonneg hKgt hx1
  have hKn : R / r ≤ (K : ℝ) ^ n := by
    calc R / r = (K : ℝ) ^ (Real.logb K (R / r)) :=
          (Real.rpow_logb (by linarith) hKgt.ne' hx0).symm
      _ ≤ (K : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hKgt.le (hn ▸ Nat.le_ceil _)
      _ = (K : ℝ) ^ n := Real.rpow_natCast _ _
  have hKnpos : 0 < (K : ℝ) ^ n := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = R / (K : ℝ) ^ n := ⟨_, rfl⟩
  have hρr : ρ ≤ r := by
    rw [hρ, div_le_iff₀ hKnpos]; rw [div_le_iff₀ hr] at hKn; linarith
  obtain ⟨G, hGcard, hGcov⟩ := iterate_cover (y := y) hη hη1 hK hole n (p - R) (2 * R)
    (by linarith) (by linarith)
  refine ⟨G.image (fun v => v + ρ), ?_, ?_⟩
  · have h1 : ((G.image (fun v => v + ρ)).card : ℝ) ≤ ((K : ℝ) - 1) ^ n := by
      have h2 : (G.image (fun v => v + ρ)).card ≤ (K - 1) ^ n :=
        Finset.card_image_le.trans hGcard
      have h3 : (((K - 1) ^ n : ℕ) : ℝ) = ((K : ℝ) - 1) ^ n := by
        rw [Nat.cast_pow, Nat.cast_sub hK1n, Nat.cast_one]
      rw [← h3]; exact_mod_cast h2
    have hloga : 0 ≤ Real.log ((K : ℝ) - 1) := Real.log_nonneg ha1
    have hn1 : (n : ℝ) ≤ Real.logb K (R / r) + 1 := hn ▸ (Nat.ceil_lt_add_one hlogb0).le
    have h3 : ((K : ℝ) - 1) ^ n ≤ ((K : ℝ) - 1) * (R / r) ^ s := by
      rw [← Real.log_le_log_iff (pow_pos ha0 n) (mul_pos ha0 (Real.rpow_pos_of_pos hx0 s)),
        Real.log_mul ha0.ne' (Real.rpow_pos_of_pos hx0 s).ne', Real.log_pow,
        Real.log_rpow hx0, hs]
      calc (n : ℝ) * Real.log ((K : ℝ) - 1)
          ≤ (Real.logb K (R / r) + 1) * Real.log ((K : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hn1 hloga
        _ = _ := by rw [← Real.log_div_log]; ring
    linarith
  · intro z hz
    have hzb := Metric.mem_closedBall.mp hz.2
    rw [Real.dist_eq, abs_le] at hzb
    have hz' : z ∈ {x ∈ Icc (0 : ℝ) 1 | f x = y} ∩ Icc (p - R) (p - R + 2 * R) :=
      ⟨hz.1, by linarith, by linarith⟩
    have hc := hGcov hz'
    simp only [Set.mem_iUnion] at hc ⊢
    obtain ⟨v, hv, hzv1, hzv2⟩ := hc
    refine ⟨v + ρ, Finset.mem_image_of_mem _ hv, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have e : 2 * R / (K : ℝ) ^ n = 2 * ρ := by rw [hρ]; ring
    rw [e] at hzv2
    constructor <;> linarith

end Porous

/-- Every level set of a function that is Hölder and count-Hölder of the same order on `[0, 1]`
has Assouad dimension at most one number `s < 1`. In particular no level set has upper box
dimension 1. -/
theorem assouadDimLE_levelSet_of_holder_countHolder {f : ℝ → ℝ} {C c α δ₀ : ℝ}
    (hα0 : 0 < α) (hc : 0 < c) (hδ₀ : 0 < δ₀)
    (hH : HolderOn01 f C α) (hCH : CountHolderOn01 f c α δ₀) :
    ∃ s : ℝ, s < 1 ∧ ∀ y : ℝ, AssouadDimLE {x ∈ Icc (0 : ℝ) 1 | f x = y} s := by
  obtain ⟨η, hη, hη1, hole⟩ := Porous.exists_hole hα0 hc hH hCH
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 12 / η ≤ K := ⟨⌈12 / η⌉₊, Nat.le_ceil _⟩
  have hKη : 12 ≤ (K : ℝ) * η := by rwa [div_le_iff₀ hη] at hK
  have hKη' : (K : ℝ) * η ≤ K := mul_le_of_le_one_right (Nat.cast_nonneg _) hη1
  have hKgt : (1 : ℝ) < K := by linarith
  have hlogK : 0 < Real.log K := Real.log_pos hKgt
  have ha1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by linarith
  refine ⟨Real.log ((K : ℝ) - 1) / Real.log K, ?_, fun y => ?_⟩
  · rw [div_lt_one hlogK]
    exact Real.log_lt_log (by linarith) (by linarith)
  set s := Real.log ((K : ℝ) - 1) / Real.log K with hs
  have hs0 : 0 ≤ s := div_nonneg (Real.log_nonneg ha1) hlogK.le
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / δ₀) 1)
  have hMδ : 1 / δ₀ < M := (le_max_left _ _).trans_lt hM
  have hM1 : (1 : ℝ) ≤ M := ((le_max_right _ _).trans_lt hM).le
  have base : ∀ z ∈ Icc (0 : ℝ) 1, ∃ j < M, z ∈ Metric.closedBall ((j : ℝ) * δ₀) δ₀ := by
    intro z hz
    have hq : 0 ≤ z / δ₀ := div_nonneg hz.1 hδ₀.le
    refine ⟨⌊z / δ₀⌋₊, ?_, ?_⟩
    · have h1 : (⌊z / δ₀⌋₊ : ℝ) < M := by
        calc (⌊z / δ₀⌋₊ : ℝ) ≤ z / δ₀ := Nat.floor_le hq
          _ ≤ 1 / δ₀ := div_le_div_of_nonneg_right hz.2 hδ₀.le
          _ < M := hMδ
      exact_mod_cast h1
    · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      have h1 := Nat.floor_le hq
      have h2 := Nat.lt_floor_add_one (z / δ₀)
      rw [le_div_iff₀ hδ₀] at h1
      rw [div_lt_iff₀ hδ₀, add_one_mul] at h2
      constructor <;> linarith
  refine ⟨(M : ℝ) * ((K : ℝ) - 1), ?_⟩
  intro p _ r R hr hrR
  have hR0 : 0 < R := lt_of_lt_of_le hr hrR
  have hx1 : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
  have hxs : 1 ≤ (R / r) ^ s := Real.one_le_rpow hx1 hs0
  have hAx : 1 ≤ ((K : ℝ) - 1) * (R / r) ^ s := one_le_mul_of_one_le_of_one_le ha1 hxs
  have hMA : ((K : ℝ) - 1) * (R / r) ^ s ≤ (M : ℝ) * ((K : ℝ) - 1) * (R / r) ^ s := by
    have := mul_le_mul_of_nonneg_right hM1 (by linarith : (0 : ℝ) ≤ ((K : ℝ) - 1) * (R / r) ^ s)
    linarith
  by_cases hRδ : R ≤ δ₀
  · obtain ⟨F, hFcard, hFcov⟩ :=
      Porous.small_cover (y := y) hη hη1 hKη hole hs p r R hr hrR (by linarith)
    exact ⟨F, hFcard.trans hMA, hFcov⟩
  · push Not at hRδ
    by_cases hrδ : r ≤ δ₀
    · have step := fun j : ℕ =>
        Porous.small_cover (y := y) hη hη1 hKη hole hs ((j : ℝ) * δ₀) r δ₀ hr hrδ (by linarith)
      choose H hHcard hHcov using step
      refine ⟨(Finset.range M).biUnion H, ?_, ?_⟩
      · have hb : ∀ j, ((H j).card : ℝ) ≤ ((K : ℝ) - 1) * (R / r) ^ s := by
          intro j
          refine (hHcard j).trans ?_
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply Real.rpow_le_rpow (by positivity) _ hs0
          exact div_le_div_of_nonneg_right hRδ.le hr.le
        calc (((Finset.range M).biUnion H).card : ℝ)
            ≤ ∑ j ∈ Finset.range M, ((H j).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ Finset.range M, ((K : ℝ) - 1) * (R / r) ^ s :=
              Finset.sum_le_sum (fun j _ => hb j)
          _ = (M : ℝ) * ((K : ℝ) - 1) * (R / r) ^ s := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      · intro z hz
        obtain ⟨j, hj, hzj⟩ := base z hz.1.1
        have hc := hHcov j ⟨hz.1, hzj⟩
        simp only [Set.mem_iUnion] at hc ⊢
        obtain ⟨q, hq, hzq⟩ := hc
        exact ⟨q, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hq⟩, hzq⟩
    · push Not at hrδ
      refine ⟨(Finset.range M).image (fun j : ℕ => (j : ℝ) * δ₀), ?_, ?_⟩
      · have h1 : (((Finset.range M).image (fun j : ℕ => (j : ℝ) * δ₀)).card : ℝ) ≤ M := by
          exact_mod_cast (Finset.card_image_le.trans (Finset.card_range M).le)
        have h2 := mul_le_mul_of_nonneg_left hAx (by linarith : (0 : ℝ) ≤ M)
        calc _ ≤ (M : ℝ) := h1
          _ ≤ (M : ℝ) * ((K : ℝ) - 1) * (R / r) ^ s := by rw [mul_assoc]; linarith
      · intro z hz
        obtain ⟨j, hj, hzj⟩ := base z hz.1.1
        simp only [Set.mem_iUnion]
        refine ⟨(j : ℝ) * δ₀, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj), ?_⟩
        exact Metric.closedBall_subset_closedBall hrδ.le hzj

end Fractals
