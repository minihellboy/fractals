/-
The shape of the functions that satisfy the conditions of the classification
(`Admissible`, in `Classification.lean`), and what this says about the pointwise spectra.

* The conditions at two parameters `η ≤ θ` are two inequalities without division
  (`Admissible.first_le`, `Admissible.second_le`).
* Such a function is Lipschitz on each interval `[a, b]` with `0 < a`, `b < 1`
  (`Admissible.abs_sub_le_of_mem_Icc`), so it is continuous on `(0, 1)`, and it has a limit
  at `0` (`Admissible.exists_tendsto_zero`).
* The values `0` and `d` persist to the right (`Admissible.eq_zero_of_eq_zero`,
  `Admissible.eq_dim_of_eq_dim`).
* The class is closed under maximum, minimum, convex combinations and suprema of families.
* Interpolation: values given on any subset of `(0, 1)` extend to a function with the conditions
  if and only if they satisfy the two inequalities at each pair of points
  (`exists_admissible_interpolation`). With the classification this gives the exact set of the
  pairs `(spectrum at θ₁, spectrum at θ₂)` (`exists_assouadSpectrumAt_pair_iff`).
* An example that falls from `d` to `0` before any given parameter `θ₀` (`admissible_drop`).
-/
import Fractals.Pointwise.Classification

open Set Filter Topology Metric

namespace Fractals.Pointwise

variable {d : ℕ} {φ ψ : ℝ → ℝ}

section TwoPoints

/-- The first condition at two parameters `η ≤ θ`. -/
theorem Admissible.first_le (h : Admissible d φ) {η θ : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hηθ : η ≤ θ) : (1 - θ) * φ θ ≤ (1 - η) * φ η :=
  h.2.1 hη hθ hηθ

/-- The second condition at two parameters `η ≤ θ`, written without division. -/
theorem Admissible.second_le (h : Admissible d φ) {η θ : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hηθ : η ≤ θ) :
    θ * ((1 - η) * φ η) ≤ η * ((1 - θ) * φ θ) + d * (θ - η) := by
  have h2 : ((d : ℝ) - (1 - θ) * φ θ) / θ ≤ ((d : ℝ) - (1 - η) * φ η) / η := h.2.2 hη hθ hηθ
  rw [div_le_div_iff₀ hθ.1 hη.1] at h2
  linarith

/-- The conditions follow from the two inequalities at each pair of parameters. -/
theorem admissible_of_forall (h0 : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ φ θ ∧ φ θ ≤ d)
    (h1 : ∀ η ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioo (0 : ℝ) 1, η ≤ θ →
      (1 - θ) * φ θ ≤ (1 - η) * φ η)
    (h2 : ∀ η ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioo (0 : ℝ) 1, η ≤ θ →
      θ * ((1 - η) * φ η) ≤ η * ((1 - θ) * φ θ) + d * (θ - η)) : Admissible d φ := by
  refine ⟨h0, fun η hη θ hθ hηθ => h1 η hη θ hθ hηθ, fun η hη θ hθ hηθ => ?_⟩
  have h := h2 η hη θ hθ hηθ
  show ((d : ℝ) - (1 - θ) * φ θ) / θ ≤ ((d : ℝ) - (1 - η) * φ η) / η
  rw [div_le_div_iff₀ hθ.1 hη.1]
  linarith

end TwoPoints

section Regularity

/-- The increase from `η` to `θ ≥ η` is at most `d (θ - η) / (1 - η)`. -/
theorem Admissible.sub_le (h : Admissible d φ) {η θ : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hηθ : η ≤ θ) : φ θ - φ η ≤ d * (θ - η) / (1 - η) := by
  have h1 := h.first_le hη hθ hηθ
  have h2 := (h.1 θ hθ).2
  have h3 : 0 < 1 - η := by linarith [hη.2]
  rw [le_div_iff₀ h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hηθ)]

/-- The decrease from `η` to `θ ≥ η` is at most `d (θ - η) / (θ (1 - η))`. -/
theorem Admissible.sub_le' (h : Admissible d φ) {η θ : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hηθ : η ≤ θ) :
    φ η - φ θ ≤ d * (θ - η) / (θ * (1 - η)) := by
  have h1 := h.second_le hη hθ hηθ
  have h2 := (h.1 θ hθ).1
  have h3 : 0 < 1 - η := by linarith [hη.2]
  rw [le_div_iff₀ (mul_pos hθ.1 h3)]
  nlinarith [mul_nonneg h2 (sub_nonneg.2 hηθ)]

/-- The change between two parameters `η ≤ θ` is at most `d (θ - η) / (θ (1 - η))`. -/
theorem Admissible.abs_sub_le (h : Admissible d φ) {η θ : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hηθ : η ≤ θ) :
    |φ θ - φ η| ≤ d * (θ - η) / (θ * (1 - η)) := by
  have h3 : 0 < 1 - η := by linarith [hη.2]
  have hnum : 0 ≤ (d : ℝ) * (θ - η) := mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.2 hηθ)
  rw [abs_le]
  constructor
  · linarith [h.sub_le' hη hθ hηθ]
  · refine (h.sub_le hη hθ hηθ).trans ?_
    rw [div_le_div_iff₀ h3 (mul_pos hθ.1 h3)]
    nlinarith [mul_nonneg hnum h3.le, mul_le_mul_of_nonneg_left hθ.2.le (mul_nonneg hnum h3.le)]

/-- A function with the conditions is Lipschitz on `[a, b]` when `0 < a` and `b < 1`, with the
constant `d / (a (1 - b))`. -/
theorem Admissible.abs_sub_le_of_mem_Icc (h : Admissible d φ) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |φ t - φ s| ≤ d / (a * (1 - b)) * |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · have h1 := this ht hs (le_of_not_ge hst)
    rwa [abs_sub_comm (φ s), abs_sub_comm s] at h1
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have h1 := h.abs_sub_le hs' ht' hst
  have hb' : 0 < 1 - b := by linarith
  have hnum : 0 ≤ (d : ℝ) * (t - s) := mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.2 hst)
  have hden : a * (1 - b) ≤ t * (1 - s) :=
    mul_le_mul ht.1 (by linarith [hs.2]) hb'.le (ha.le.trans ht.1)
  rw [abs_of_nonneg (sub_nonneg.2 hst)]
  calc |φ t - φ s| ≤ d * (t - s) / (t * (1 - s)) := h1
    _ ≤ d * (t - s) / (a * (1 - b)) := div_le_div_of_nonneg_left hnum (mul_pos ha hb') hden
    _ = d / (a * (1 - b)) * (t - s) := by ring

/-- A function with the conditions is continuous on `(0, 1)`. -/
theorem Admissible.continuousOn (h : Admissible d φ) : ContinuousOn φ (Ioo 0 1) := by
  intro θ hθ
  have ha : 0 < θ / 2 := by linarith [hθ.1]
  have hb : (1 + θ) / 2 < 1 := by linarith [hθ.2]
  have hL : 0 ≤ (d : ℝ) / (θ / 2 * (1 - (1 + θ) / 2)) :=
    div_nonneg (Nat.cast_nonneg d) (mul_pos ha (by linarith)).le
  have hlip : LipschitzOnWith ⟨_, hL⟩ φ (Icc (θ / 2) ((1 + θ) / 2)) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      rw [Real.dist_eq, Real.dist_eq]
      exact h.abs_sub_le_of_mem_Icc ha hb ht hs
  have hnhds : Icc (θ / 2) ((1 + θ) / 2) ∈ 𝓝 θ :=
    Icc_mem_nhds (by linarith [hθ.1]) (by linarith [hθ.2])
  exact (hlip.continuousOn.continuousAt hnhds).continuousWithinAt

/-- A function with the conditions has a limit at `0`. -/
theorem Admissible.exists_tendsto_zero (h : Admissible d φ) :
    ∃ L : ℝ, Tendsto φ (𝓝[>] 0) (𝓝 L) := by
  set g : ℝ → ℝ := fun θ => (1 - θ) * φ θ with hg
  have hbdd : BddAbove (g '' Ioo (0 : ℝ) 1) := by
    refine ⟨d, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    have h1 := (h.1 θ hθ).2
    have h2 := (h.1 θ hθ).1
    show (1 - θ) * φ θ ≤ d
    nlinarith [hθ.1, hθ.2, mul_nonneg hθ.1.le h2]
  have hne : (g '' Ioo (0 : ℝ) 1).Nonempty := ⟨g (1 / 2), ⟨1 / 2, by norm_num, rfl⟩⟩
  set L := sSup (g '' Ioo (0 : ℝ) 1) with hL
  have hgL : Tendsto g (𝓝[>] 0) (𝓝 L) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨_, ⟨θ₁, hθ₁, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne ha
      filter_upwards [Ioo_mem_nhdsGT hθ₁.1] with θ hθ
      exact h1.trans_le (h.first_le ⟨hθ.1, hθ.2.trans hθ₁.2⟩ hθ₁ hθ.2.le)
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
      exact (le_csSup hbdd ⟨θ, hθ, rfl⟩).trans_lt hb
  have h1 : Tendsto (fun θ : ℝ => 1 - θ) (𝓝[>] 0) (𝓝 1) := by
    have h2 : Tendsto (fun θ : ℝ => 1 - θ) (𝓝 0) (𝓝 (1 - 0)) :=
      (continuous_const.sub continuous_id).tendsto 0
    rw [sub_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ⟨L / 1, (hgL.div h1 one_ne_zero).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
  have h3 : (1 - θ) ≠ 0 := by linarith [hθ.2]
  show (1 - θ) * φ θ / (1 - θ) = φ θ
  field_simp

end Regularity

section Persist

/-- If the function is `0` at `θ₁`, it is `0` on `[θ₁, 1)`. -/
theorem Admissible.eq_zero_of_eq_zero (h : Admissible d φ) {θ₁ θ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (h0 : φ θ₁ = 0) (hθ : θ ∈ Ico θ₁ 1) : φ θ = 0 := by
  have hθ' : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ₁.1.trans_le hθ.1, hθ.2⟩
  have h1 := h.first_le hθ₁ hθ' hθ.1
  rw [h0, mul_zero] at h1
  have h2 := (h.1 θ hθ').1
  have h3 : 0 < 1 - θ := by linarith [hθ.2]
  refine le_antisymm ?_ h2
  by_contra hc
  push Not at hc
  nlinarith [mul_pos h3 hc]

/-- If the function is `d` at `θ₁`, it is `d` on `[θ₁, 1)`. -/
theorem Admissible.eq_dim_of_eq_dim (h : Admissible d φ) {θ₁ θ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (hd : φ θ₁ = d) (hθ : θ ∈ Ico θ₁ 1) : φ θ = d := by
  have hθ' : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ₁.1.trans_le hθ.1, hθ.2⟩
  have h1 := h.second_le hθ₁ hθ' hθ.1
  rw [hd] at h1
  have h3 : 0 < θ₁ * (1 - θ) := mul_pos hθ₁.1 (by linarith [hθ.2])
  have h4 : θ₁ * (1 - θ) * d ≤ θ₁ * (1 - θ) * φ θ := by linarith
  exact le_antisymm (h.1 θ hθ').2 (le_of_mul_le_mul_left h4 h3)

end Persist

section Lattice

/-- The maximum of two functions with the conditions has the conditions. -/
theorem Admissible.sup (h : Admissible d φ) (h' : Admissible d ψ) :
    Admissible d (fun θ => max (φ θ) (ψ θ)) := by
  refine admissible_of_forall (fun θ hθ => ⟨le_max_of_le_left (h.1 θ hθ).1,
    max_le (h.1 θ hθ).2 (h'.1 θ hθ).2⟩) (fun η hη θ hθ hηθ => ?_) (fun η hη θ hθ hηθ => ?_)
  · rw [mul_max_of_nonneg _ _ (by linarith [hθ.2] : (0 : ℝ) ≤ 1 - θ),
      mul_max_of_nonneg _ _ (by linarith [hη.2] : (0 : ℝ) ≤ 1 - η)]
    exact max_le_max (h.first_le hη hθ hηθ) (h'.first_le hη hθ hηθ)
  · have hc : 0 ≤ η * (1 - θ) := mul_nonneg hη.1.le (by linarith [hθ.2])
    rcases le_total (φ η) (ψ η) with hm | hm
    · rw [max_eq_right hm]
      have h1 := h'.second_le hη hθ hηθ
      nlinarith [mul_le_mul_of_nonneg_left (le_max_right (φ θ) (ψ θ)) hc]
    · rw [max_eq_left hm]
      have h1 := h.second_le hη hθ hηθ
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left (φ θ) (ψ θ)) hc]

/-- The minimum of two functions with the conditions has the conditions. -/
theorem Admissible.inf (h : Admissible d φ) (h' : Admissible d ψ) :
    Admissible d (fun θ => min (φ θ) (ψ θ)) := by
  refine admissible_of_forall (fun θ hθ => ⟨le_min (h.1 θ hθ).1 (h'.1 θ hθ).1,
    min_le_of_left_le (h.1 θ hθ).2⟩) (fun η hη θ hθ hηθ => ?_) (fun η hη θ hθ hηθ => ?_)
  · have hc : 0 ≤ 1 - θ := by linarith [hθ.2]
    rcases le_total (φ η) (ψ η) with hm | hm
    · rw [min_eq_left hm]
      have h1 := h.first_le hη hθ hηθ
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left (φ θ) (ψ θ)) hc]
    · rw [min_eq_right hm]
      have h1 := h'.first_le hη hθ hηθ
      nlinarith [mul_le_mul_of_nonneg_left (min_le_right (φ θ) (ψ θ)) hc]
  · have hc : 0 ≤ θ * (1 - η) := mul_nonneg hθ.1.le (by linarith [hη.2])
    rcases le_total (φ θ) (ψ θ) with hm | hm
    · rw [min_eq_left hm]
      have h1 := h.second_le hη hθ hηθ
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left (φ η) (ψ η)) hc]
    · rw [min_eq_right hm]
      have h1 := h'.second_le hη hθ hηθ
      nlinarith [mul_le_mul_of_nonneg_left (min_le_right (φ η) (ψ η)) hc]

/-- A convex combination of two functions with the conditions has the conditions. -/
theorem Admissible.convex (h : Admissible d φ) (h' : Admissible d ψ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Admissible d (fun θ => t * φ θ + (1 - t) * ψ θ) := by
  have ht' : 0 ≤ 1 - t := by linarith [ht.2]
  refine admissible_of_forall (fun θ hθ => ⟨?_, ?_⟩) (fun η hη θ hθ hηθ => ?_)
    (fun η hη θ hθ hηθ => ?_)
  · exact add_nonneg (mul_nonneg ht.1 (h.1 θ hθ).1) (mul_nonneg ht' (h'.1 θ hθ).1)
  · nlinarith [mul_le_mul_of_nonneg_left (h.1 θ hθ).2 ht.1,
      mul_le_mul_of_nonneg_left (h'.1 θ hθ).2 ht']
  · nlinarith [mul_le_mul_of_nonneg_left (h.first_le hη hθ hηθ) ht.1,
      mul_le_mul_of_nonneg_left (h'.first_le hη hθ hηθ) ht']
  · nlinarith [mul_le_mul_of_nonneg_left (h.second_le hη hθ hηθ) ht.1,
      mul_le_mul_of_nonneg_left (h'.second_le hη hθ hηθ) ht']

/-- The supremum of a nonempty family of functions with the conditions has the conditions. -/
theorem admissible_sSup {ι : Type*} {S : Set ι} (hS : S.Nonempty) {F : ι → ℝ → ℝ}
    (hF : ∀ i ∈ S, Admissible d (F i)) :
    Admissible d (fun θ => sSup ((fun i => F i θ) '' S)) := by
  have hne : ∀ θ : ℝ, ((fun i => F i θ) '' S).Nonempty := fun θ => hS.image _
  have hbdd : ∀ θ ∈ Ioo (0 : ℝ) 1, BddAbove ((fun i => F i θ) '' S) := by
    intro θ hθ
    refine ⟨d, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact ((hF i hi).1 θ hθ).2
  have hle : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ i ∈ S, F i θ ≤ sSup ((fun i => F i θ) '' S) :=
    fun θ hθ i hi => le_csSup (hbdd θ hθ) ⟨i, hi, rfl⟩
  refine admissible_of_forall (fun θ hθ => ⟨?_, ?_⟩) (fun η hη θ hθ hηθ => ?_)
    (fun η hη θ hθ hηθ => ?_)
  · obtain ⟨i, hi⟩ := hS
    exact ((hF i hi).1 θ hθ).1.trans (hle θ hθ i hi)
  · refine csSup_le (hne θ) ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ((hF i hi).1 θ hθ).2
  · have h3 : 0 < 1 - θ := by linarith [hθ.2]
    have h4 : 0 ≤ 1 - η := by linarith [hη.2]
    have h5 : sSup ((fun i => F i θ) '' S) ≤
        (1 - η) * sSup ((fun i => F i η) '' S) / (1 - θ) := by
      refine csSup_le (hne θ) ?_
      rintro _ ⟨i, hi, rfl⟩
      rw [le_div_iff₀ h3]
      have h6 := (hF i hi).first_le hη hθ hηθ
      nlinarith [mul_le_mul_of_nonneg_left (hle η hη i hi) h4]
    rw [le_div_iff₀ h3] at h5
    linarith
  · have h3 : 0 < θ * (1 - η) := mul_pos hθ.1 (by linarith [hη.2])
    have h4 : 0 ≤ η * (1 - θ) := mul_nonneg hη.1.le (by linarith [hθ.2])
    have h5 : sSup ((fun i => F i η) '' S) ≤
        (η * ((1 - θ) * sSup ((fun i => F i θ) '' S)) + d * (θ - η)) / (θ * (1 - η)) := by
      refine csSup_le (hne η) ?_
      rintro _ ⟨i, hi, rfl⟩
      rw [le_div_iff₀ h3]
      have h6 := (hF i hi).second_le hη hθ hηθ
      nlinarith [mul_le_mul_of_nonneg_left (hle θ hθ i hi) h4]
    rw [le_div_iff₀ h3] at h5
    linarith

end Lattice

section Envelope

/-- The least function with the conditions that has the value `v` at `θ₀`. Left of `θ₀` the
product `(1 - θ) φ(θ)` is constant. Right of `θ₀` the quotient `(d - (1 - θ) φ(θ)) / θ` is
constant, until the function is `0`. -/
noncomputable def lowerEnvelope (d : ℕ) (θ₀ v θ : ℝ) : ℝ :=
  (if θ ≤ θ₀ then (1 - θ₀) * v
    else max 0 ((d : ℝ) - θ * (((d : ℝ) - (1 - θ₀) * v) / θ₀))) / (1 - θ)

theorem lowerEnvelope_self (d : ℕ) {θ₀ : ℝ} (hθ₀ : θ₀ < 1) (v : ℝ) :
    lowerEnvelope d θ₀ v θ₀ = v := by
  have h : (1 - θ₀) ≠ 0 := by linarith
  unfold lowerEnvelope
  rw [ite_eq_left le_rfl]
  field_simp

/-- The product `(1 - θ) * lowerEnvelope` for `θ < 1`. -/
theorem one_sub_mul_lowerEnvelope (d : ℕ) (θ₀ v : ℝ) {θ : ℝ} (hθ : θ < 1) :
    (1 - θ) * lowerEnvelope d θ₀ v θ =
      if θ ≤ θ₀ then (1 - θ₀) * v
        else max 0 ((d : ℝ) - θ * (((d : ℝ) - (1 - θ₀) * v) / θ₀)) := by
  have h : (1 - θ) ≠ 0 := by linarith
  unfold lowerEnvelope
  field_simp

/-- The function `lowerEnvelope d θ₀ v` has the conditions when `0 ≤ v ≤ d`. -/
theorem admissible_lowerEnvelope (d : ℕ) {θ₀ v : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hv0 : 0 ≤ v)
    (hvd : v ≤ d) : Admissible d (lowerEnvelope d θ₀ v) := by
  -- `c` is the constant value of the quotient right of `θ₀`.
  set h₀ : ℝ := (1 - θ₀) * v with hh₀
  set c : ℝ := ((d : ℝ) - h₀) / θ₀ with hc
  have h1θ₀ : 0 < 1 - θ₀ := by linarith [hθ₀.2]
  have hh₀0 : 0 ≤ h₀ := mul_nonneg h1θ₀.le hv0
  have hh₀d : h₀ ≤ (1 - θ₀) * d := mul_le_mul_of_nonneg_left hvd h1θ₀.le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hh₀d' : h₀ ≤ d := by nlinarith [mul_nonneg hθ₀.1.le hd0]
  have hcθ : c * θ₀ = d - h₀ := div_mul_cancel₀ _ hθ₀.1.ne'
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hθ₀.1.le
  have hcd : (d : ℝ) ≤ c := by
    rw [hc, le_div_iff₀ hθ₀.1]
    linarith
  have key : ∀ θ : ℝ, θ < 1 → (1 - θ) * lowerEnvelope d θ₀ v θ =
      if θ ≤ θ₀ then h₀ else max 0 ((d : ℝ) - θ * c) :=
    fun θ hθ => one_sub_mul_lowerEnvelope d θ₀ v hθ
  refine admissible_of_forall (fun θ hθ => ?_) (fun η hη θ hθ hηθ => ?_)
    (fun η hη θ hθ hηθ => ?_)
  · have h1θ : 0 < 1 - θ := by linarith [hθ.2]
    have hk := key θ hθ.2
    constructor
    · have h2 : 0 ≤ (1 - θ) * lowerEnvelope d θ₀ v θ := by
        rw [hk]
        split_ifs
        · exact hh₀0
        · exact le_max_left _ _
      by_contra hneg
      push Not at hneg
      nlinarith [mul_pos_of_neg_of_neg (by linarith : -(1 - θ) < 0) hneg]
    · have h2 : (1 - θ) * lowerEnvelope d θ₀ v θ ≤ (1 - θ) * d := by
        rw [hk]
        split_ifs with hle
        · nlinarith
        · push Not at hle
          refine max_le (by nlinarith) ?_
          nlinarith [mul_le_mul_of_nonneg_left hcd hθ.1.le]
      exact le_of_mul_le_mul_left h2 h1θ
  · rw [key θ hθ.2, key η hη.2]
    by_cases h1 : θ ≤ θ₀
    · rw [ite_eq_left h1, ite_eq_left (hηθ.trans h1)]
    · push Not at h1
      rw [ite_eq_right (not_le.2 h1)]
      by_cases h2 : η ≤ θ₀
      · rw [ite_eq_left h2]
        refine max_le hh₀0 ?_
        nlinarith [mul_le_mul_of_nonneg_left h1.le hc0]
      · push Not at h2
        rw [ite_eq_right (not_le.2 h2)]
        exact max_le_max le_rfl (by nlinarith [mul_le_mul_of_nonneg_right hηθ hc0])
  · rw [key θ hθ.2, key η hη.2]
    by_cases h1 : θ ≤ θ₀
    · rw [ite_eq_left h1, ite_eq_left (hηθ.trans h1)]
      nlinarith [mul_le_mul_of_nonneg_left hh₀d' (sub_nonneg.2 hηθ)]
    · push Not at h1
      rw [ite_eq_right (not_le.2 h1)]
      have hmax : (d : ℝ) - θ * c ≤ max 0 ((d : ℝ) - θ * c) := le_max_right _ _
      have hmax0 : 0 ≤ max 0 ((d : ℝ) - θ * c) := le_max_left _ _
      by_cases h2 : η ≤ θ₀
      · rw [ite_eq_left h2]
        nlinarith [mul_le_mul_of_nonneg_left hmax hη.1.le,
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hθ.1.le hc0)]
      · push Not at h2
        rw [ite_eq_right (not_le.2 h2)]
        rcases le_total ((d : ℝ) - η * c) 0 with h4 | h4
        · rw [max_eq_left h4]
          nlinarith [mul_nonneg hη.1.le hmax0, mul_nonneg hd0 (sub_nonneg.2 hηθ)]
        · rw [max_eq_right h4]
          nlinarith [mul_le_mul_of_nonneg_left hmax hη.1.le]

/-- The function `lowerEnvelope d s v` at `t` is at most `w`, when the values `v` at `s` and
`w` at `t` satisfy the two inequalities of the conditions. -/
theorem lowerEnvelope_le_of_forall {s t v w : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hw : 0 ≤ w)
    (h1 : t ≤ s → (1 - s) * v ≤ (1 - t) * w)
    (h2 : s ≤ t → t * ((1 - s) * v) ≤ s * ((1 - t) * w) + d * (t - s)) :
    lowerEnvelope d s v t ≤ w := by
  have h1t : 0 < 1 - t := by linarith [ht.2]
  unfold lowerEnvelope
  rw [div_le_iff₀ h1t]
  split_ifs with hts
  · linarith [h1 hts]
  · push Not at hts
    refine max_le (mul_nonneg hw h1t.le) ?_
    have h3 := h2 hts.le
    have h4 : t * (((d : ℝ) - (1 - s) * v) / s) = (t * d - t * ((1 - s) * v)) / s := by ring
    rw [h4, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hs.1]
    nlinarith

/-- Each function with the conditions is at least the function `lowerEnvelope` through each of
its points. -/
theorem Admissible.lowerEnvelope_le (h : Admissible d φ) {θ₀ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : lowerEnvelope d θ₀ (φ θ₀) θ ≤ φ θ :=
  lowerEnvelope_le_of_forall hθ₀ hθ (h.1 θ hθ).1 (fun hle => h.first_le hθ hθ₀ hle)
    (fun hle => h.second_le hθ₀ hθ hle)

/-- **Interpolation.** Let values `f s` be given at the points `s` of a set `S ⊆ (0, 1)`. They
are the values of a function with the conditions if they lie in `[0, d]` and satisfy the two
inequalities at each pair of points of `S`. (The converse holds by `Admissible.first_le` and
`Admissible.second_le`.) -/
theorem exists_admissible_interpolation (d : ℕ) {S : Set ℝ} {f : ℝ → ℝ}
    (hS : S ⊆ Ioo (0 : ℝ) 1) (hf0 : ∀ s ∈ S, 0 ≤ f s ∧ f s ≤ d)
    (hf1 : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → (1 - t) * f t ≤ (1 - s) * f s)
    (hf2 : ∀ s ∈ S, ∀ t ∈ S, s ≤ t →
      t * ((1 - s) * f s) ≤ s * ((1 - t) * f t) + d * (t - s)) :
    ∃ φ : ℝ → ℝ, Admissible d φ ∧ ∀ s ∈ S, φ s = f s := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 0, admissible_of_forall (fun θ _ => ⟨le_rfl, Nat.cast_nonneg d⟩)
      (fun η _ θ _ _ => by simp) (fun η _ θ _ hηθ => ?_), fun s hs => absurd hs (notMem_empty s)⟩
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [mul_nonneg hd0 (sub_nonneg.2 hηθ)]
  have hadm : ∀ s ∈ S, Admissible d (lowerEnvelope d s (f s)) := fun s hs =>
    admissible_lowerEnvelope d (hS hs) (hf0 s hs).1 (hf0 s hs).2
  refine ⟨_, admissible_sSup hne hadm, fun t ht => ?_⟩
  have htI := hS ht
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact lowerEnvelope_le_of_forall (hS hs) htI (hf0 t ht).1 (fun hle => hf1 t ht s hs hle)
      (fun hle => hf2 s hs t ht hle)
  · have hbdd : BddAbove ((fun s => lowerEnvelope d s (f s) t) '' S) := by
      refine ⟨d, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact ((hadm s hs).1 t htI).2
    have h1 : lowerEnvelope d t (f t) t ≤ sSup ((fun s => lowerEnvelope d s (f s) t) '' S) :=
      le_csSup hbdd ⟨t, ht, rfl⟩
    rwa [lowerEnvelope_self d htI.2] at h1

/-- An example that falls fast. For each `θ₀` in `(0, 1)` the function
`θ ↦ d * max 0 (1 - θ / θ₀) / (1 - θ)` has the conditions. It tends to `d` at `0` and it is
`0` on `[θ₀, 1)`. -/
theorem admissible_drop (d : ℕ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) :
    Admissible d (fun θ => (d : ℝ) * max 0 (1 - θ / θ₀) / (1 - θ)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : ∀ θ : ℝ, θ < 1 →
      (1 - θ) * ((d : ℝ) * max 0 (1 - θ / θ₀) / (1 - θ)) = d * max 0 (1 - θ / θ₀) := by
    intro θ hθ
    have h : (1 - θ) ≠ 0 := by linarith
    field_simp
  have hmono : ∀ η θ : ℝ, η ≤ θ → 1 - θ / θ₀ ≤ 1 - η / θ₀ := fun η θ hηθ => by
    have := div_le_div_of_nonneg_right hηθ hθ₀.1.le
    linarith
  refine admissible_of_forall (fun θ hθ => ?_) (fun η hη θ hθ hηθ => ?_)
    (fun η hη θ hθ hηθ => ?_)
  · have h1θ : 0 < 1 - θ := by linarith [hθ.2]
    have hm0 : 0 ≤ max 0 (1 - θ / θ₀) := le_max_left _ _
    have hm1 : max 0 (1 - θ / θ₀) ≤ 1 - θ := by
      refine max_le h1θ.le ?_
      have : θ ≤ θ / θ₀ := by
        rw [le_div_iff₀ hθ₀.1]
        nlinarith [hθ.1, hθ₀.2]
      linarith
    refine ⟨div_nonneg (mul_nonneg hd0 hm0) h1θ.le, ?_⟩
    rw [div_le_iff₀ h1θ]
    exact mul_le_mul_of_nonneg_left hm1 hd0
  · rw [key θ hθ.2, key η hη.2]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (hmono η θ hηθ)) hd0
  · rw [key θ hθ.2, key η hη.2]
    have hmax : 1 - θ / θ₀ ≤ max 0 (1 - θ / θ₀) := le_max_right _ _
    have hmax0 : 0 ≤ max 0 (1 - θ / θ₀) := le_max_left _ _
    have e : θ * (η / θ₀) = η * (θ / θ₀) := by ring
    rcases le_total (1 - η / θ₀) 0 with h4 | h4
    · rw [max_eq_left h4]
      nlinarith [mul_nonneg hη.1.le (mul_nonneg hd0 hmax0), mul_nonneg hd0 (sub_nonneg.2 hηθ)]
    · rw [max_eq_right h4]
      nlinarith [mul_le_mul_of_nonneg_left hmax (mul_nonneg hη.1.le hd0)]

end Envelope

section Sets

variable (K : Set (Fin d → ℝ)) {x : Fin d → ℝ}

/-- The pointwise Assouad spectrum is continuous in `θ` on `(0, 1)`. -/
theorem continuousOn_assouadSpectrumAt (hx : x ∈ K) :
    ContinuousOn (assouadSpectrumAt K x) (Ioo 0 1) :=
  (admissible_assouadSpectrumAt K hx).continuousOn

/-- The pointwise lower spectrum is continuous in `θ` on `(0, 1)`. -/
theorem continuousOn_lowerSpectrumAt (hx : x ∈ K) :
    ContinuousOn (lowerSpectrumAt K x) (Ioo 0 1) :=
  (admissible_lowerSpectrumAt K hx).continuousOn

/-- The pointwise Assouad spectrum has a limit when `θ` tends to `0`. -/
theorem exists_tendsto_assouadSpectrumAt_zero (hx : x ∈ K) :
    ∃ L : ℝ, Tendsto (assouadSpectrumAt K x) (𝓝[>] 0) (𝓝 L) :=
  (admissible_assouadSpectrumAt K hx).exists_tendsto_zero

/-- If the pointwise Assouad spectrum is `d` at `θ₁`, it is `d` on `[θ₁, 1)`. -/
theorem assouadSpectrumAt_eq_dim_of_eq_dim (hx : x ∈ K) {θ₁ θ : ℝ} (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1)
    (h : assouadSpectrumAt K x θ₁ = d) (hθ : θ ∈ Ico θ₁ 1) : assouadSpectrumAt K x θ = d :=
  (admissible_assouadSpectrumAt K hx).eq_dim_of_eq_dim hθ₁ h hθ

/-- If the pointwise Assouad spectrum is `0` at `θ₁`, it is `0` on `[θ₁, 1)`. -/
theorem assouadSpectrumAt_eq_zero_of_eq_zero (hx : x ∈ K) {θ₁ θ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (h : assouadSpectrumAt K x θ₁ = 0) (hθ : θ ∈ Ico θ₁ 1) :
    assouadSpectrumAt K x θ = 0 :=
  (admissible_assouadSpectrumAt K hx).eq_zero_of_eq_zero hθ₁ h hθ

end Sets

section Realize

/-- Interpolation by sets. Values on a set `S ⊆ (0, 1)` that lie in `[0, d]` and satisfy the
two inequalities at each pair of points of `S` are the values on `S` of the pointwise lower
spectrum and of the pointwise Assouad spectrum of one compact countable set at the point `0`. -/
theorem exists_compact_countable_interpolation (d : ℕ) [NeZero d] {S : Set ℝ} {f : ℝ → ℝ}
    (hS : S ⊆ Ioo (0 : ℝ) 1) (hf0 : ∀ s ∈ S, 0 ≤ f s ∧ f s ≤ d)
    (hf1 : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → (1 - t) * f t ≤ (1 - s) * f s)
    (hf2 : ∀ s ∈ S, ∀ t ∈ S, s ≤ t →
      t * ((1 - s) * f s) ≤ s * ((1 - t) * f t) + d * (t - s)) :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K.Countable ∧ (0 : Fin d → ℝ) ∈ K ∧
      ∀ s ∈ S, lowerSpectrumAt K 0 s = f s ∧ assouadSpectrumAt K 0 s = f s := by
  obtain ⟨φ, hφ, hφf⟩ := exists_admissible_interpolation d hS hf0 hf1 hf2
  obtain ⟨K, hc, hcount, hK0, hK⟩ := hφ.exists_compact_countable d
  refine ⟨K, hc, hcount, hK0, fun s hs => ?_⟩
  rw [(hK s (hS hs)).1, (hK s (hS hs)).2, hφf s hs]
  exact ⟨rfl, rfl⟩

/-- **The pointwise Assouad spectrum at two parameters.** Let `θ₁ < θ₂` in `(0, 1)`. A pair
`(v₁, v₂)` is the pair of the values at `θ₁` and `θ₂` of the pointwise Assouad spectrum of some
set at one of its points if and only if both values lie in `[0, d]` and the two inequalities
hold. -/
theorem exists_assouadSpectrumAt_pair_iff (d : ℕ) [NeZero d] {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (h₂ : θ₂ ∈ Ioo (0 : ℝ) 1) (h12 : θ₁ < θ₂) (v₁ v₂ : ℝ) :
    (∃ K : Set (Fin d → ℝ), ∃ x ∈ K,
        assouadSpectrumAt K x θ₁ = v₁ ∧ assouadSpectrumAt K x θ₂ = v₂) ↔
      (0 ≤ v₁ ∧ v₁ ≤ d) ∧ (0 ≤ v₂ ∧ v₂ ≤ d) ∧ (1 - θ₂) * v₂ ≤ (1 - θ₁) * v₁ ∧
        θ₂ * ((1 - θ₁) * v₁) ≤ θ₁ * ((1 - θ₂) * v₂) + d * (θ₂ - θ₁) := by
  constructor
  · rintro ⟨K, x, hx, rfl, rfl⟩
    have h := admissible_assouadSpectrumAt K hx
    exact ⟨h.1 θ₁ h₁, h.1 θ₂ h₂, h.first_le h₁ h₂ h12.le, h.second_le h₁ h₂ h12.le⟩
  · rintro ⟨hv₁, hv₂, hfirst, hsecond⟩
    set f : ℝ → ℝ := fun t => if t = θ₁ then v₁ else v₂ with hf
    have hf1 : f θ₁ = v₁ := ite_eq_left rfl
    have hf2 : f θ₂ = v₂ := ite_eq_right h12.ne'
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    obtain ⟨K, -, -, hK0, hK⟩ := exists_compact_countable_interpolation d (S := {θ₁, θ₂})
      (f := f) (by
        rintro s (rfl | rfl)
        · exact h₁
        · exact h₂)
      (by
        rintro s (rfl | rfl)
        · rw [hf1]; exact hv₁
        · rw [hf2]; exact hv₂)
      (by
        rintro s (rfl | rfl) t (rfl | rfl) hst
        · exact le_rfl
        · rw [hf1, hf2]; exact hfirst
        · exact absurd hst (not_le.2 h12)
        · exact le_rfl)
      (by
        rintro s (rfl | rfl) t (rfl | rfl) hst
        · linarith
        · rw [hf1, hf2]; exact hsecond
        · exact absurd hst (not_le.2 h12)
        · linarith)
    refine ⟨K, 0, hK0, ?_, ?_⟩
    · rw [(hK θ₁ (by simp)).2, hf1]
    · rw [(hK θ₂ (by simp)).2, hf2]

end Realize

end Fractals.Pointwise
