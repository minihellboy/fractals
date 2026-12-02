/-
Two columns with two maps: the pressures agree at no more than two points.

For a column with width `exp (-A)` and two heights `exp (-b₁)`, `exp (-b₂)` the pressure is
`ψ(t) = -log (exp (-b₁ t) + exp (-b₂ t)) / A` (see `Fractals.columnPressure` in
`TenTransitions.lean`). This file proves: two different pressures of this kind agree at no more
than two points `t > 0`.

The proof. Let `b` be the smaller of `b₁, b₂` and `c ≥ 0` the difference. Then
`ψ(t) = (b t - ℓ(c t)) / A` with `ℓ(w) = log (1 + exp (-w))`. For `t > 0`

  `d/dt [ψ(t) / t] = E(c t) / (A t²)`,   `E(w) = ℓ(w) + w exp (-w) / (1 + exp (-w))`.

`E` is the entropy of the two weights `1 / (1 + exp (-w))` and `exp (-w) / (1 + exp (-w))`. The
main step is that `t ↦ E(a t) / E(b t)` is strictly increasing on `t > 0` when `0 ≤ a < b`. We get
it from derivatives only: with `P(w) = -w E'(w) = w² exp (-w) / (1 + exp (-w))²` the function
`P / E` is strictly increasing on `w ≥ 0`, and the sign of its derivative is the sign of

  `(2 (1 + x) - w (1 - x)) ((1 + x) M + w x) + w² x`,   `x = exp (-w)`, `M = log (1 + x)`,

which is positive because `0 < M ≤ x`. So for two columns with `(c, A) ≠ (c', A')` the derivative
of `(ψ - ψ') / t` is zero at no more than one point `t > 0`, and by Rolle's theorem `ψ - ψ'` is
zero at no more than two points. When `(c, A) = (c', A')` the difference is `(b - b') t / A`.
-/
import Mathlib
import Fractals.TenTransitions

namespace Fractals

namespace TwoMap

/-- `ell w = log (1 + exp (-w))`. -/
noncomputable def ell (w : ℝ) : ℝ := Real.log (1 + Real.exp (-w))

/-- The entropy function `E(w) = log (1 + exp (-w)) + w exp (-w) / (1 + exp (-w))`. -/
noncomputable def ent (w : ℝ) : ℝ := ell w + w * Real.exp (-w) / (1 + Real.exp (-w))

/-- `P(w) = w² exp (-w) / (1 + exp (-w))²`. It is `-w E'(w)`. -/
noncomputable def pw (w : ℝ) : ℝ := w ^ 2 * Real.exp (-w) / (1 + Real.exp (-w)) ^ 2

/-- The pressure of a column with two maps, in the form `(b t - log (1 + exp (-c t))) / A`. -/
noncomputable def twoP (A b c t : ℝ) : ℝ := (b * t - ell (c * t)) / A

theorem hasDerivAt_exp_neg (w : ℝ) :
    HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-w)) w := by
  have h := (hasDerivAt_neg' w).exp
  simpa using h

theorem hasDerivAt_one_add_exp_neg (w : ℝ) :
    HasDerivAt (fun w : ℝ => 1 + Real.exp (-w)) (-Real.exp (-w)) w :=
  (hasDerivAt_exp_neg w).const_add 1

theorem hasDerivAt_ell (w : ℝ) :
    HasDerivAt ell (-Real.exp (-w) / (1 + Real.exp (-w))) w :=
  (hasDerivAt_one_add_exp_neg w).log (by positivity)

/-- `E'(w) = -w exp (-w) / (1 + exp (-w))²`. -/
theorem hasDerivAt_ent (w : ℝ) :
    HasDerivAt ent (-(w * Real.exp (-w) / (1 + Real.exp (-w)) ^ 2)) w := by
  have hpos : (1 + Real.exp (-w)) ≠ 0 := by positivity
  have h4 : HasDerivAt (fun w : ℝ => w * Real.exp (-w))
      (1 * Real.exp (-w) + w * -Real.exp (-w)) w :=
    (hasDerivAt_id' w).fun_mul (hasDerivAt_exp_neg w)
  have h5 : HasDerivAt (fun w : ℝ => w * Real.exp (-w) / (1 + Real.exp (-w))) _ w :=
    h4.fun_div (hasDerivAt_one_add_exp_neg w) hpos
  have h6 : HasDerivAt ent _ w := (hasDerivAt_ell w).fun_add h5
  refine h6.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_pw (w : ℝ) :
    HasDerivAt pw (w * Real.exp (-w) * (2 * (1 + Real.exp (-w)) - w * (1 - Real.exp (-w))) /
      (1 + Real.exp (-w)) ^ 3) w := by
  have hpos : (1 + Real.exp (-w)) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_id' w).fun_pow 2
  have h2 : HasDerivAt (fun w : ℝ => w ^ 2 * Real.exp (-w))
      (2 * w * Real.exp (-w) + w ^ 2 * -Real.exp (-w)) w :=
    h1.fun_mul (hasDerivAt_exp_neg w)
  have h3 : HasDerivAt (fun w : ℝ => (1 + Real.exp (-w)) ^ 2)
      (2 * (1 + Real.exp (-w)) * -Real.exp (-w)) w := by
    simpa using (hasDerivAt_one_add_exp_neg w).fun_pow 2
  have h4 : HasDerivAt pw _ w := h2.fun_div h3 (pow_ne_zero 2 hpos)
  refine h4.congr_deriv ?_
  field_simp
  ring

theorem ell_pos (w : ℝ) : 0 < ell w :=
  Real.log_pos (by linarith [Real.exp_pos (-w)])

theorem ell_le (w : ℝ) : ell w ≤ Real.exp (-w) := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + Real.exp (-w) by positivity)
  unfold ell
  linarith

theorem ent_pos {w : ℝ} (hw : 0 ≤ w) : 0 < ent w := by
  have h1 := ell_pos w
  have h2 : 0 ≤ w * Real.exp (-w) / (1 + Real.exp (-w)) := by positivity
  unfold ent
  linarith

/-- The inequality behind the monotonicity of `P / E`. -/
theorem key_pos {w : ℝ} (hw : 0 < w) :
    0 < (2 * (1 + Real.exp (-w)) - w * (1 - Real.exp (-w))) *
      ((1 + Real.exp (-w)) * ell w + w * Real.exp (-w)) + w ^ 2 * Real.exp (-w) := by
  have hx := Real.exp_pos (-w)
  have hM := ell_pos w
  have hMx := ell_le w
  generalize Real.exp (-w) = x at *
  generalize ell w = M at *
  have e : (2 * (1 + x) - w * (1 - x)) * ((1 + x) * M + w * x) + w ^ 2 * x =
      2 * (1 + x) ^ 2 * M + (w * x * (1 + 2 * x) + w ^ 2 * x ^ 2 + w * x ^ 2 * M) +
        w * (x - M) := by ring
  rw [e]
  have h1 : 0 ≤ w * (x - M) := mul_nonneg hw.le (sub_nonneg.2 hMx)
  have h2 : 0 < 2 * (1 + x) ^ 2 * M := by positivity
  have h3 : 0 ≤ w * x * (1 + 2 * x) + w ^ 2 * x ^ 2 + w * x ^ 2 * M := by positivity
  linarith

/-- `P / E` is strictly increasing on `w ≥ 0`, written without division. -/
theorem pw_mul_ent_lt {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) : pw u * ent v < pw v * ent u := by
  have hd : ∀ w, 0 ≤ w → HasDerivAt (fun w => pw w / ent w)
      ((w * Real.exp (-w) * (2 * (1 + Real.exp (-w)) - w * (1 - Real.exp (-w))) /
        (1 + Real.exp (-w)) ^ 3 * ent w - pw w * -(w * Real.exp (-w) / (1 + Real.exp (-w)) ^ 2)) /
        ent w ^ 2) w :=
    fun w hw => (hasDerivAt_pw w).fun_div (hasDerivAt_ent w) (ent_pos hw).ne'
  have hmono : StrictMonoOn (fun w => pw w / ent w) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro w hw
      exact (hd w hw).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Ici] at hw
      have hw0 : 0 < w := hw
      rw [(hd w hw0.le).deriv]
      refine div_pos ?_ (pow_pos (ent_pos hw0.le) 2)
      have hx := Real.exp_pos (-w)
      have e : w * Real.exp (-w) * (2 * (1 + Real.exp (-w)) - w * (1 - Real.exp (-w))) /
          (1 + Real.exp (-w)) ^ 3 * ent w -
            pw w * -(w * Real.exp (-w) / (1 + Real.exp (-w)) ^ 2) =
          w * Real.exp (-w) / (1 + Real.exp (-w)) ^ 4 *
            ((2 * (1 + Real.exp (-w)) - w * (1 - Real.exp (-w))) *
              ((1 + Real.exp (-w)) * ell w + w * Real.exp (-w)) + w ^ 2 * Real.exp (-w)) := by
        unfold ent pw
        field_simp
        ring
      rw [e]
      exact mul_pos (by positivity) (key_pos hw0)
  have h := hmono (Set.mem_Ici.2 hu) (Set.mem_Ici.2 (hu.trans huv.le)) huv
  simp only at h
  rwa [div_lt_div_iff₀ (ent_pos hu) (ent_pos (hu.trans huv.le))] at h

theorem hasDerivAt_ent_mul (a t : ℝ) :
    HasDerivAt (fun t => ent (a * t))
      (-(a * t * Real.exp (-(a * t)) / (1 + Real.exp (-(a * t))) ^ 2) * a) t := by
  have h := (hasDerivAt_ent (a * t)).comp t ((hasDerivAt_id' t).const_mul a)
  simpa [Function.comp_def] using h

/-- The entropy ratio lemma: for `0 ≤ a < b` the function `t ↦ E(a t) / E(b t)` is strictly
increasing on `t > 0`. Written without division. -/
theorem ent_ratio_lt {a b s t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hs : 0 < s) (hst : s < t) :
    ent (a * s) * ent (b * t) < ent (a * t) * ent (b * s) := by
  have hb : 0 < b := ha.trans_lt hab
  have hd : ∀ τ, 0 < τ → HasDerivAt (fun τ => ent (a * τ) / ent (b * τ))
      ((-(a * τ * Real.exp (-(a * τ)) / (1 + Real.exp (-(a * τ))) ^ 2) * a * ent (b * τ) -
        ent (a * τ) * (-(b * τ * Real.exp (-(b * τ)) / (1 + Real.exp (-(b * τ))) ^ 2) * b)) /
        ent (b * τ) ^ 2) τ :=
    fun τ hτ => (hasDerivAt_ent_mul a τ).fun_div (hasDerivAt_ent_mul b τ)
      (ent_pos (mul_nonneg hb.le hτ.le)).ne'
  have hmono : StrictMonoOn (fun τ => ent (a * τ) / ent (b * τ)) (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro τ hτ
      exact (hd τ hτ).continuousAt.continuousWithinAt
    · intro τ hτ
      rw [interior_Ioi] at hτ
      have hτ0 : 0 < τ := hτ
      rw [(hd τ hτ0).deriv]
      refine div_pos ?_ (pow_pos (ent_pos (mul_nonneg hb.le hτ0.le)) 2)
      have e : -(a * τ * Real.exp (-(a * τ)) / (1 + Real.exp (-(a * τ))) ^ 2) * a * ent (b * τ) -
          ent (a * τ) * (-(b * τ * Real.exp (-(b * τ)) / (1 + Real.exp (-(b * τ))) ^ 2) * b) =
          (pw (b * τ) * ent (a * τ) - pw (a * τ) * ent (b * τ)) / τ := by
        unfold pw
        field_simp
        ring
      rw [e]
      have := pw_mul_ent_lt (mul_nonneg ha hτ0.le) (mul_lt_mul_of_pos_right hab hτ0)
      exact div_pos (by linarith) hτ0
  have h := hmono (Set.mem_Ioi.2 hs) (Set.mem_Ioi.2 (hs.trans hst)) hst
  simp only at h
  rwa [div_lt_div_iff₀ (ent_pos (mul_nonneg hb.le hs.le))
    (ent_pos (mul_nonneg hb.le (hs.trans hst).le))] at h

/-- `d/dt [ℓ(c t) / t] = -E(c t) / t²`. -/
theorem hasDerivAt_ell_div (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t => ell (c * t) / t) (-(ent (c * t)) / t ^ 2) t := by
  have h1 : HasDerivAt (fun t => ell (c * t))
      (-Real.exp (-(c * t)) / (1 + Real.exp (-(c * t))) * (c * 1)) t :=
    (hasDerivAt_ell (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
  have h2 : HasDerivAt (fun t => ell (c * t) / t) _ t := h1.fun_div (hasDerivAt_id' t) ht
  refine h2.congr_deriv ?_
  have hpos : (1 + Real.exp (-(c * t))) ≠ 0 := by positivity
  unfold ent
  field_simp
  ring

/-- A set of real numbers that has no three points `a < b < c` has no more than two points. -/
theorem finite_ncard_le_two {S : Set ℝ}
    (H : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → False) : S.Finite ∧ S.ncard ≤ 2 := by
  by_contra hcon
  have h3 : ∃ T ⊆ S, T.ncard = 3 := by
    by_cases hfin : S.Finite
    · have : 3 ≤ S.ncard := by
        by_contra h
        exact hcon ⟨hfin, by omega⟩
      exact Set.exists_subset_card_eq this
    · obtain ⟨T, hTS, -, hT⟩ := Set.Infinite.exists_subset_ncard_eq hfin 3
      exact ⟨T, hTS, hT⟩
  obtain ⟨T, hTS, hT⟩ := h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.ncard_eq_three.mp hT
  have hx : x ∈ S := hTS (by simp)
  have hy : y ∈ S := hTS (by simp)
  have hz : z ∈ S := hTS (by simp)
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact H x hx y hy z hz h1 h3
  · exact H x hx z hz y hy h2 h3
  · linarith
  · exact H z hz x hx y hy h2 h1
  · exact H y hy x hx z hz h1 h2
  · linarith
  · exact H y hy z hz x hx h3 h2
  · exact H z hz y hy x hx h3 h1

/-- Rolle's theorem, counted: when the derivative of `g` is zero at no more than one point
`t > 0`, then `g` is zero at no more than two points `t > 0`. -/
theorem zeros_le_two {g g' : ℝ → ℝ} (hg : ∀ t, 0 < t → HasDerivAt g (g' t) t)
    (h1 : ∀ s t, 0 < s → s < t → g' s = 0 → g' t = 0 → False) :
    {t : ℝ | 0 < t ∧ g t = 0}.Finite ∧ {t : ℝ | 0 < t ∧ g t = 0}.ncard ≤ 2 := by
  apply finite_ncard_le_two
  rintro a ⟨ha, hga⟩ b ⟨hb, hgb⟩ c ⟨-, hgc⟩ hab hbc
  have rolle : ∀ u v, 0 < u → u < v → g u = 0 → g v = 0 → ∃ s ∈ Set.Ioo u v, g' s = 0 := by
    intro u v hu huv hgu hgv
    refine exists_hasDerivAt_eq_zero huv ?_ (hgu.trans hgv.symm)
      (fun x hx => hg x (hu.trans hx.1))
    intro x hx
    exact (hg x (hu.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨s₁, hs₁, hz₁⟩ := rolle a b ha hab hga hgb
  obtain ⟨s₂, hs₂, hz₂⟩ := rolle b c hb hbc hgb hgc
  exact h1 s₁ s₂ (ha.trans hs₁.1) (hs₁.2.trans hs₂.1) hz₁ hz₂

/-- Two different pressures in the form `twoP` agree at no more than two points `t > 0`. -/
theorem twoP_crossings_le_two {A A' b b' c c' : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hne : ∃ t, 0 < t ∧ twoP A b c t ≠ twoP A' b' c' t) :
    {t : ℝ | 0 < t ∧ twoP A b c t = twoP A' b' c' t}.Finite ∧
    {t : ℝ | 0 < t ∧ twoP A b c t = twoP A' b' c' t}.ncard ≤ 2 := by
  by_cases hsame : c = c' ∧ A = A'
  · -- the difference is `(b - b') t / A`
    obtain ⟨rfl, rfl⟩ := hsame
    obtain ⟨t₀, ht₀, hne₀⟩ := hne
    have hbb : b ≠ b' := by
      rintro rfl
      exact hne₀ rfl
    have hempty : {t : ℝ | 0 < t ∧ twoP A b c t = twoP A b' c t} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro t ⟨ht, h⟩
      unfold twoP at h
      rw [div_left_inj' hA.ne'] at h
      have : b * t = b' * t := by linarith
      exact hbb (mul_right_cancel₀ ht.ne' this)
    rw [hempty]
    simp
  · -- the general case
    have hset : {t : ℝ | 0 < t ∧ twoP A b c t = twoP A' b' c' t} =
        {t : ℝ | 0 < t ∧ (b / A - b' / A') - ell (c * t) / t / A + ell (c' * t) / t / A' = 0} := by
      ext t
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun ht => ?_
      have e : twoP A b c t - twoP A' b' c' t =
          t * ((b / A - b' / A') - ell (c * t) / t / A + ell (c' * t) / t / A') := by
        unfold twoP
        field_simp
        ring
      constructor
      · intro h
        have h0 : t * ((b / A - b' / A') - ell (c * t) / t / A + ell (c' * t) / t / A') = 0 := by
          rw [← e, h, sub_self]
        exact (mul_eq_zero.1 h0).resolve_left ht.ne'
      · intro h
        rw [h, mul_zero] at e
        linarith
    rw [hset]
    apply zeros_le_two (g' := fun t => (ent (c * t) / A - ent (c' * t) / A') / t ^ 2)
    · intro t ht
      have h1 := (hasDerivAt_ell_div c ht.ne').div_const A
      have h2 := (hasDerivAt_ell_div c' ht.ne').div_const A'
      have h3 := ((hasDerivAt_const t (b / A - b' / A')).fun_sub h1).fun_add h2
      refine h3.congr_deriv ?_
      field_simp
      ring
    · intro s t hs hst hzs hzt
      have ht : 0 < t := hs.trans hst
      have es : ent (c * s) * A' = ent (c' * s) * A := by
        have := sub_eq_zero.1 ((div_eq_zero_iff.1 hzs).resolve_right (pow_ne_zero 2 hs.ne'))
        rwa [div_eq_div_iff hA.ne' hA'.ne'] at this
      have et : ent (c * t) * A' = ent (c' * t) * A := by
        have := sub_eq_zero.1 ((div_eq_zero_iff.1 hzt).resolve_right (pow_ne_zero 2 ht.ne'))
        rwa [div_eq_div_iff hA.ne' hA'.ne'] at this
      have ecross : ent (c * s) * ent (c' * t) * A = ent (c * t) * ent (c' * s) * A := by
        linear_combination (ent (c * t)) * es - (ent (c * s)) * et
      have ecross' : ent (c * s) * ent (c' * t) = ent (c * t) * ent (c' * s) :=
        mul_right_cancel₀ hA.ne' ecross
      rcases lt_trichotomy c c' with hlt | heq | hgt
      · have := ent_ratio_lt hc hlt hs hst
        linarith
      · subst heq
        have hE := ent_pos (mul_nonneg hc hs.le)
        have : ent (c * s) * (A' - A) = 0 := by linarith
        have hAA : A' - A = 0 := (mul_eq_zero.1 this).resolve_left hE.ne'
        exact hsame ⟨rfl, by linarith⟩
      · have := ent_ratio_lt hc' hgt hs hst
        linarith

/-- The pressure of a column with two maps has the form `twoP` with `c ≥ 0`. -/
theorem columnPressure_two (A b₁ b₂ : ℝ) :
    ∃ b c, 0 ≤ c ∧ ∀ t, columnPressure A [b₁, b₂] t = twoP A b c t := by
  have main : ∀ p q : ℝ, ∀ t, -Real.log (Real.exp (-p * t) + Real.exp (-q * t)) / A =
      twoP A p (q - p) t := by
    intro p q t
    have e : Real.exp (-p * t) + Real.exp (-q * t) =
        Real.exp (-p * t) * (1 + Real.exp (-((q - p) * t))) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      ring_nf
    rw [e, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    unfold twoP ell
    ring
  rcases le_total b₁ b₂ with h | h
  · refine ⟨b₁, b₂ - b₁, sub_nonneg.2 h, fun t => ?_⟩
    rw [← main b₁ b₂ t]
    simp [columnPressure]
  · refine ⟨b₂, b₁ - b₂, sub_nonneg.2 h, fun t => ?_⟩
    rw [← main b₂ b₁ t, add_comm]
    simp [columnPressure]

end TwoMap

open TwoMap in
/-- Two different pressures of two-map columns agree at no more than two points `t > 0`. -/
theorem twoMap_crossings_le_two {A A' b₁ b₂ b₁' b₂' : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hne : ∃ t, 0 < t ∧ columnPressure A [b₁, b₂] t ≠ columnPressure A' [b₁', b₂'] t) :
    {t : ℝ | 0 < t ∧ columnPressure A [b₁, b₂] t = columnPressure A' [b₁', b₂'] t}.Finite ∧
    {t : ℝ | 0 < t ∧ columnPressure A [b₁, b₂] t = columnPressure A' [b₁', b₂'] t}.ncard ≤ 2 := by
  obtain ⟨b, c, hc, h⟩ := columnPressure_two A b₁ b₂
  obtain ⟨b', c', hc', h'⟩ := columnPressure_two A' b₁' b₂'
  simp only [h, h'] at hne ⊢
  exact twoP_crossings_le_two hA hA' hc hc' hne

end Fractals

#print axioms Fractals.twoMap_crossings_le_two
