/-
Shadows. For a set `F` in the plane and an angle `θ`, the shadow of `F` in the direction `θ` is
its image under `(x, y) ↦ x cos θ + y sin θ`. Fraser asks which functions of the direction occur as
`θ ↦ dim_A (shadow of F)` for a compact set `F` (Bonus question 1 in his list of updates to
Chapter 17 of "Assouad dimension and fractal geometry"; he asks whether every function of Baire
class 2 occurs).

This file formalizes a condition that every such function meets, for an arbitrary set `F`:
for every number `s`, the set of directions in which the shadow has Assouad dimension at least `s`
is a `G_δ` set (a countable intersection of open sets). The indicator function of a countable dense
set of directions is of Baire class 2 and fails this condition, so it does not occur.

The reason is short. "The shadow has Assouad dimension below `s`" means: for some `t < s` and some
constant `C`, no finite family of points of `F` is a witness against the bound with `t` and `C`.
A witness is a finite list of strict inequalities between shadows, so it stays a witness when the
direction moves a little. Hence the directions that have a witness form an open set.

Prior work: Fraser, Miao and Troscheit, "The Assouad dimension of randomly generated fractals",
Section 6.4 (author manuscript, 14 June 2016), already use the G-delta superlevel argument for
continuous compact-set families. The method is not new. This file checks its projection version,
including the finite packing/covering equivalence, directly for the definition in this project.
The descriptive-set-theoretic counterexample in the introduction is explained in the research
note; only the G-delta necessary condition is formalized here. For unbounded F the definition
uses all scales, which need not agree with a convention restricted to small outer radii.
-/
import Mathlib
import Fractals.Assouad

open Set

namespace Fractals

/-- The shadow of a point of the plane on the line with direction `θ`. -/
noncomputable def shadow (θ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 * Real.cos θ + p.2 * Real.sin θ

/-- A witness against the bound with exponent `t` and constant `C`, in the direction `θ`:
a point `x` of `F`, two scales `0 < r ≤ R`, and finitely many points of `F` whose shadows lie
within `R` of the shadow of `x` and more than `r` apart from each other, more than `C (R / r) ^ t`
in number. -/
def ShadowWitness (F : Set (ℝ × ℝ)) (t C θ : ℝ) : Prop :=
  ∃ x ∈ F, ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ ∃ Q : Finset (ℝ × ℝ), (↑Q : Set (ℝ × ℝ)) ⊆ F ∧
    (∀ q ∈ Q, |shadow θ q - shadow θ x| < R) ∧
    (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → r < |shadow θ q - shadow θ q'|) ∧
    C * (R / r) ^ t < (Q.card : ℝ)

/-- The shadow of a fixed point is a continuous function of the direction. -/
theorem continuous_shadow_left (p : ℝ × ℝ) : Continuous fun θ : ℝ => shadow θ p := by
  exact (continuous_const.mul Real.continuous_cos).add
    (continuous_const.mul Real.continuous_sin)

/-- A witness stays a witness when the direction moves a little. -/
theorem isOpen_setOf_shadowWitness (F : Set (ℝ × ℝ)) (t C : ℝ) :
    IsOpen {θ : ℝ | ShadowWitness F t C θ} := by
  rw [isOpen_iff_mem_nhds]
  intro θ hθ
  obtain ⟨x, hx, r, R, hr, hrR, Q, hQ, hball, hsep, hcard⟩ := hθ
  have hb : ∀ᶠ φ in nhds θ, ∀ q ∈ Q, |shadow φ q - shadow φ x| < R := by
    apply (Filter.eventually_all_finset Q).mpr
    intro q hq
    exact (isOpen_lt ((continuous_shadow_left q).sub
      (continuous_shadow_left x)).abs continuous_const).mem_nhds (hball q hq)
  have hs : ∀ᶠ φ in nhds θ,
      ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → r < |shadow φ q - shadow φ q'| := by
    apply (Filter.eventually_all_finset Q).mpr
    intro q hq
    apply (Filter.eventually_all_finset Q).mpr
    intro q' hq'
    by_cases hne : q = q'
    · exact Filter.Eventually.of_forall (by simp [hne])
    · have hh : ∀ᶠ φ in nhds θ, r < |shadow φ q - shadow φ q'| :=
        (isOpen_lt continuous_const ((continuous_shadow_left q).sub
          (continuous_shadow_left q')).abs).mem_nhds (hsep q hq q' hq' hne)
      exact hh.mono (fun _ h _ => h)
  filter_upwards [hb, hs] with φ hb hs
  exact ⟨x, hx, r, R, hr, hrR, Q, hQ, hb, hs, hcard⟩

/-- A larger exponent is also a bound. (The same statement as `AssouadDimLE.mono` in
`Fractals/Main.lean`; it is repeated here so that this file does not need that one.) -/
theorem assouadDimLE_mono_exponent {X : Type*} [PseudoMetricSpace X] {E : Set X} {s s' : ℝ}
    (h : AssouadDimLE E s) (hs : s ≤ s') : AssouadDimLE E s' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun p hp r R hr hrR => ?_⟩
  obtain ⟨Q, hQ, hcov⟩ := hC p hp r R hr hrR
  refine ⟨Q, ?_, hcov⟩
  have h1 : (1 : ℝ) ≤ R / r := by rw [le_div_iff₀ hr]; simpa using hrR
  have h2 := Real.rpow_le_rpow_of_exponent_le h1 hs
  have h3 : 0 ≤ (R / r) ^ s := Real.rpow_nonneg (by linarith) s
  calc (Q.card : ℝ) ≤ C * (R / r) ^ s := hQ
    _ ≤ max C 0 * (R / r) ^ s := mul_le_mul_of_nonneg_right (le_max_left _ _) h3
    _ ≤ max C 0 * (R / r) ^ s' := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)

/-- If the shadow has Assouad dimension at most `t`, then for some constant there is no witness. -/
theorem exists_not_shadowWitness_of_assouadDimLE {F : Set (ℝ × ℝ)} {t θ : ℝ}
    (h : AssouadDimLE (shadow θ '' F) t) : ∃ C : ℕ, ¬ ShadowWitness F t C θ := by
  classical
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (2 : ℝ) ^ t)
  refine ⟨N, ?_⟩
  rintro ⟨x, hx, r, R, hr, hrR, Q, hQ, hb, hs, hcard⟩
  have hR : 0 < R := hr.trans_le hrR
  obtain ⟨B, hB, hcov⟩ := hC (shadow θ x) ⟨x, hx, rfl⟩ (r / 2) R
    (by positivity) (by linarith)
  have hbc : ∀ q ∈ Q, ∃ b ∈ B, shadow θ q ∈ Metric.closedBall b (r / 2) := by
    intro q hq
    have hh := hcov ⟨⟨q, hQ hq, rfl⟩, (by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact (hb q hq).le)⟩
    simp only [Set.mem_iUnion] at hh
    obtain ⟨b, hb, hh⟩ := hh
    exact ⟨b, hb, hh⟩
  choose! g hg1 hg2 using hbc
  have hle : Q.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn g (fun q hq => hg1 q hq) ?_
    intro q hq q' hq' heq
    by_contra hne
    have h1 : dist (shadow θ q) (g q') ≤ r / 2 := by
      rw [← heq]; exact Metric.mem_closedBall.mp (hg2 q hq)
    have h2 := Metric.mem_closedBall.mp (hg2 q' hq')
    have h3 := dist_triangle (shadow θ q) (g q') (shadow θ q')
    rw [dist_comm (g q') (shadow θ q')] at h3
    have h4 := hs q hq q' hq' hne
    rw [Real.dist_eq] at h3
    linarith
  have hp : 0 ≤ (R / r) ^ t := Real.rpow_nonneg (by positivity) _
  have heq : (R / (r / 2)) ^ t = (2 : ℝ) ^ t * (R / r) ^ t := by
    rw [show R / (r / 2) = 2 * (R / r) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
  have hc : (Q.card : ℝ) ≤ (N : ℝ) * (R / r) ^ t := calc
    (Q.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hle
    _ ≤ C * (R / (r / 2)) ^ t := hB
    _ = (C * (2 : ℝ) ^ t) * (R / r) ^ t := by rw [heq]; ring
    _ ≤ (N : ℝ) * (R / r) ^ t := mul_le_mul_of_nonneg_right hN hp
  linarith

private theorem exists_max_card {X : Type*} (P : Finset X → Prop)
    (he : P ∅) (B : ℝ) (hb : ∀ Q, P Q → (Q.card : ℝ) ≤ B) :
    ∃ Q, P Q ∧ ∀ T, P T → T.card ≤ Q.card := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_ge B
  let p : ℕ → Prop := fun n => ∃ Q, P Q ∧ Q.card = n
  have hp : p 0 := ⟨∅, he, rfl⟩
  obtain ⟨Q, hQ, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le N) hp
  refine ⟨Q, hQ, fun T hT => ?_⟩
  rw [hcard]
  exact Nat.le_findGreatest (by exact_mod_cast (hb T hT).trans hN) ⟨T, hT, rfl⟩

/-- If there is no witness for the exponent `t` and some constant, then the shadow has Assouad
dimension at most `t`. -/
theorem assouadDimLE_of_not_shadowWitness {F : Set (ℝ × ℝ)} {t C θ : ℝ}
    (h : ¬ ShadowWitness F t C θ) : AssouadDimLE (shadow θ '' F) t := by
  classical
  refine ⟨C * (2 : ℝ) ^ t, ?_⟩
  rintro p ⟨x, hx, rfl⟩ r R hr hrR
  have hR : 0 < R := hr.trans_le hrR
  let P : Finset (ℝ × ℝ) → Prop := fun Q =>
    (∀ q ∈ Q, q ∈ F ∧ |shadow θ q - shadow θ x| ≤ R) ∧
    (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → r < |shadow θ q - shadow θ q'|)
  have hb : ∀ Q, P Q → (Q.card : ℝ) ≤ C * (2 * R / r) ^ t := by
    intro Q hQ
    by_contra hn
    apply h
    refine ⟨x, hx, r, 2 * R, hr, by linarith, Q,
      fun q hq => (hQ.1 q hq).1, ?_, hQ.2, lt_of_not_ge hn⟩
    intro q hq
    exact ((hQ.1 q hq).2).trans_lt (by linarith)
  obtain ⟨Q, hQ, hmax⟩ := exists_max_card P (by simp [P]) _ hb
  have hnet : ∀ q ∈ F, |shadow θ q - shadow θ x| ≤ R →
      ∃ q' ∈ Q, |shadow θ q - shadow θ q'| ≤ r := by
    intro q hq hqx
    by_contra hn
    have hs : ∀ q' ∈ Q, r < |shadow θ q - shadow θ q'| := by
      intro q' hq'
      exact lt_of_not_ge (fun hh => hn ⟨q', hq', hh⟩)
    have hnot : q ∉ Q := by
      intro hmem
      have hh := hs q hmem
      simp only [sub_self, abs_zero] at hh
      linarith
    have hins : P (insert q Q) := by
      constructor
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ⟨hq, hqx⟩
        · exact hQ.1 y hy
      · intro y hy z hz hne
        rcases Finset.mem_insert.mp hy with hyq | hyQ
        · subst y
          rcases Finset.mem_insert.mp hz with hzq | hzQ
          · exact False.elim (hne hzq.symm)
          · exact hs z hzQ
        · rcases Finset.mem_insert.mp hz with hzq | hzQ
          · rw [hzq, abs_sub_comm]; exact hs y hyQ
          · exact hQ.2 y hyQ z hzQ hne
    have hh := hmax (insert q Q) hins
    rw [Finset.card_insert_of_notMem hnot] at hh
    omega
  refine ⟨Q.image (shadow θ), ?_, ?_⟩
  · calc
      ((Q.image (shadow θ)).card : ℝ) ≤ (Q.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      _ ≤ C * (2 * R / r) ^ t := hb Q hQ
      _ = (C * (2 : ℝ) ^ t) * (R / r) ^ t := by
        rw [show 2 * R / r = 2 * (R / r) by ring,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
        ring
  · rintro y ⟨⟨q, hq, rfl⟩, hy⟩
    obtain ⟨q', hq', hh⟩ := hnet q hq (by simpa [Metric.mem_closedBall, Real.dist_eq] using hy)
    simp only [Set.mem_iUnion]
    exact ⟨shadow θ q', Finset.mem_image.mpr ⟨q', hq', rfl⟩,
      by simpa [Metric.mem_closedBall, Real.dist_eq] using hh⟩

/-- **The directions with a large shadow form a `G_δ` set.** For every set `F` in the plane and
every `s`, the set of directions `θ` in which no `t < s` bounds the Assouad dimension of the shadow
(that is, in which the shadow has Assouad dimension at least `s`) is a countable intersection of
open sets. -/
theorem isGδ_setOf_shadow_assouadDim_ge (F : Set (ℝ × ℝ)) (s : ℝ) :
    IsGδ {θ : ℝ | ∀ t : ℝ, t < s → ¬ AssouadDimLE (shadow θ '' F) t} := by
  have heq : {θ : ℝ | ∀ t : ℝ, t < s → ¬ AssouadDimLE (shadow θ '' F) t} =
      ⋂ q : ℚ, ⋂ (_ : (q : ℝ) < s), ⋂ C : ℕ,
        {θ : ℝ | ShadowWitness F q C θ} := by
    ext θ
    simp only [mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h q hq C
      by_contra hn
      exact h q hq (assouadDimLE_of_not_shadowWitness hn)
    · intro h t ht hdim
      obtain ⟨q, htq, hqs⟩ := exists_rat_btwn ht
      obtain ⟨C, hC⟩ := exists_not_shadowWitness_of_assouadDimLE
        (assouadDimLE_mono_exponent hdim htq.le)
      exact hC (h q hqs C)
  rw [heq]
  exact IsGδ.iInter fun q => IsGδ.iInter fun _ =>
    IsGδ.iInter_of_isOpen fun C => isOpen_setOf_shadowWitness F q C

#print axioms isGδ_setOf_shadow_assouadDim_ge

end Fractals
