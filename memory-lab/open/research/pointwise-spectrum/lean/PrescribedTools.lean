/-
Tools for the theorem that prescribes the pointwise Assouad dimension at every point of a set
(`Prescribed.lean`).

* Facts about `AssouadDimAtLE` and `assouadDimAt`: monotone in the exponent and in the set.
* The set of points where the pointwise Assouad dimension is at least `s` is a Gδ set
  (`isGδ_setOf_le_assouadDimAt`). This is known: Käenmäki and Rutar, arXiv:2309.11971,
  Proposition 2.4 (i) of version 2.
* A family of open sets for a function with Gδ upper level sets (`exists_open_system_of_isGδ`).
* Finite nets of separated points, and counts for unions and for grids.
-/
import Fractals.Pointwise.Classification
import Fractals.Pointwise.Dimensions

open Set Filter Topology Metric

namespace Fractals.Pointwise

section Dim

variable {d : ℕ}

/-- An upper exponent stays an upper exponent when it is made larger. -/
theorem AssouadDimAtLE.mono {X : Type*} [PseudoMetricSpace X] {K : Set X} {x : X} {s s' : ℝ}
    (h : AssouadDimAtLE K x s) (hs : s ≤ s') : AssouadDimAtLE K x s' := by
  obtain ⟨C, ρ, hρ, h⟩ := h
  refine ⟨max C 0, ρ, hρ, fun r R hr hrR hR => ?_⟩
  have h1 : 1 ≤ R / r := (one_le_div hr).mpr hrR
  have h2 : (R / r) ^ s ≤ (R / r) ^ s' := Real.rpow_le_rpow_of_exponent_le h1 hs
  have h3 : 0 ≤ (R / r) ^ s := Real.rpow_nonneg (by linarith) s
  calc (covNum (K ∩ closedBall x R) r : ℝ) ≤ C * (R / r) ^ s := h r R hr hrR hR
    _ ≤ max C 0 * (R / r) ^ s := mul_le_mul_of_nonneg_right (le_max_left _ _) h3
    _ ≤ max C 0 * (R / r) ^ s' := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)

/-- Each number above the pointwise Assouad dimension is an upper exponent. -/
theorem assouadDimAtLE_of_assouadDimAt_lt {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} {τ : ℝ}
    (h : assouadDimAt K x < τ) : AssouadDimAtLE K x τ := by
  have hne : {s : ℝ | 0 ≤ s ∧ AssouadDimAtLE K x s}.Nonempty :=
    ⟨d, Nat.cast_nonneg d, assouadDimAtLE_dim K x⟩
  obtain ⟨s, hs, hsτ⟩ := exists_lt_of_csInf_lt hne h
  exact hs.2.mono hsτ.le

/-- If each number above `a` is an upper exponent, the pointwise Assouad dimension is at most
`a`. -/
theorem assouadDimAt_le_of_forall {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, a < t → AssouadDimAtLE K x t) : assouadDimAt K x ≤ a := by
  have hbdd : BddBelow {s : ℝ | 0 ≤ s ∧ AssouadDimAtLE K x s} := ⟨0, fun s hs => hs.1⟩
  refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
  exact csInf_le hbdd ⟨ha.trans ht.le, h t ht⟩

/-- If no number below `a` is an upper exponent, the pointwise Assouad dimension is at least
`a`. -/
theorem le_assouadDimAt_of_forall {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} {a : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → s < a → ¬ AssouadDimAtLE K x s) : a ≤ assouadDimAt K x := by
  refine le_csInf ⟨d, Nat.cast_nonneg d, assouadDimAtLE_dim K x⟩ fun b hb => ?_
  by_contra hlt
  exact h b hb.1 (not_le.mp hlt) hb.2

/-- The pointwise Assouad dimension does not decrease when the set grows. -/
theorem assouadDimAt_mono_set {K K' : Set (Fin d → ℝ)} (h : K ⊆ K') (x : Fin d → ℝ) :
    assouadDimAt K x ≤ assouadDimAt K' x := by
  have hbdd : BddBelow {s : ℝ | 0 ≤ s ∧ AssouadDimAtLE K x s} := ⟨0, fun s hs => hs.1⟩
  refine csInf_le_csInf hbdd ⟨d, Nat.cast_nonneg d, assouadDimAtLE_dim K' x⟩ ?_
  rintro s ⟨hs0, C, ρ, hρ, hs⟩
  refine ⟨hs0, C, ρ, hρ, fun r R hr hrR hR => ?_⟩
  have hcov := inter_closedBall_coveredBy K' x hr (hr.le.trans hrR)
  have hmono : covNum (K ∩ closedBall x R) r ≤ covNum (K' ∩ closedBall x R) r :=
    covNum_mono (inter_subset_inter_left _ h) hcov
  exact (Nat.cast_le.mpr hmono).trans (hs r R hr hrR hR)

/-- The points with a count above `C * (R / r) ^ s'` at some pair of radii `r ≤ R < ρ` form an
open set. -/
theorem isOpen_setOf_exists_count_gt (K : Set (Fin d → ℝ)) (s' C ρ : ℝ) :
    IsOpen {x : Fin d → ℝ | ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ R < ρ ∧
      C * (R / r) ^ s' < (covNum (K ∩ closedBall x R) r : ℝ)} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨r, R, hr, hrR, hRρ, hlt⟩
  have hR : 0 < R := hr.trans_le hrR
  have hcont : ContinuousAt (fun δ : ℝ => C * ((R + δ) / r) ^ s') 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => (R + δ) / r) 0 := by fun_prop
    have h2 : ContinuousAt (fun y : ℝ => y ^ s') ((R + 0) / r) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (by rw [add_zero]; positivity))
    exact continuousAt_const.mul (ContinuousAt.comp (f := fun δ : ℝ => (R + δ) / r) h2 h1)
  have hev1 : ∀ᶠ δ : ℝ in 𝓝 0,
      C * ((R + δ) / r) ^ s' < (covNum (K ∩ closedBall x R) r : ℝ) :=
    hcont.eventually_lt continuousAt_const (by simpa using hlt)
  have hev2 : ∀ᶠ δ : ℝ in 𝓝 0, R + δ < ρ := by
    have h1 : ContinuousAt (fun δ : ℝ => R + δ) 0 := by fun_prop
    exact h1.eventually_lt continuousAt_const (by simpa using hRρ)
  obtain ⟨δ, hδ, h1, h2⟩ := (hev1.and hev2).exists_gt
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [mem_ball] at hy
  have hsub : K ∩ closedBall x R ⊆ K ∩ closedBall y (R + δ) :=
    inter_subset_inter_right _ (closedBall_subset_closedBall' (by rw [dist_comm]; linarith))
  have hcov := inter_closedBall_coveredBy K y hr (by linarith : (0 : ℝ) ≤ R + δ)
  have hmono := covNum_mono hsub hcov
  exact ⟨r, R + δ, hr, by linarith, h2, lt_of_lt_of_le h1 (Nat.cast_le.mpr hmono)⟩

/-- `s'` is not an upper exponent exactly when, for each natural number `N`, some count at radii
below `1 / (N + 1)` is above `N * (R / r) ^ s'`. -/
theorem not_assouadDimAtLE_iff_forall_nat (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) (s' : ℝ) :
    ¬ AssouadDimAtLE K x s' ↔ ∀ N : ℕ, ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ R < 1 / ((N : ℝ) + 1) ∧
      (N : ℝ) * (R / r) ^ s' < (covNum (K ∩ closedBall x R) r : ℝ) := by
  constructor
  · intro h N
    by_contra hN
    push Not at hN
    exact h ⟨N, 1 / ((N : ℝ) + 1), by positivity, fun r R hr hrR hR => hN r R hr hrR hR⟩
  · rintro h ⟨C, ρ, hρ, hC⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (max C (1 / ρ))
    obtain ⟨r, R, hr, hrR, hR, hlt⟩ := h N
    have hCN : C ≤ N := (le_max_left _ _).trans hN
    have hρN : 1 / ρ ≤ N := (le_max_right _ _).trans hN
    have h1 : 1 / ((N : ℝ) + 1) ≤ ρ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hρ] at hρN
      nlinarith
    have h2 := hC r R hr hrR (lt_of_lt_of_le hR h1)
    have h3 : 0 ≤ (R / r) ^ s' := Real.rpow_nonneg (div_nonneg (hr.le.trans hrR) hr.le) _
    have h4 : C * (R / r) ^ s' ≤ N * (R / r) ^ s' := mul_le_mul_of_nonneg_right hCN h3
    linarith

/-- The pointwise Assouad dimension is at least `s` exactly when no rational number `q` with
`0 ≤ q < s` is an upper exponent. -/
theorem le_assouadDimAt_iff_forall_rat (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) (s : ℝ) :
    s ≤ assouadDimAt K x ↔ ∀ q : ℚ, 0 ≤ q → (q : ℝ) < s → ¬ AssouadDimAtLE K x q := by
  constructor
  · intro h q hq0 hqs hq
    have hbdd : BddBelow {s : ℝ | 0 ≤ s ∧ AssouadDimAtLE K x s} := ⟨0, fun s hs => hs.1⟩
    have h1 : assouadDimAt K x ≤ q := csInf_le hbdd ⟨by exact_mod_cast hq0, hq⟩
    linarith
  · intro h
    refine le_assouadDimAt_of_forall fun b hb0 hbs hb => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hbs
    exact h q (by exact_mod_cast hb0.trans hq1.le) hq2 (hb.mono hq1.le)

/-- The points where the pointwise Assouad dimension of `K` is at least `s` form a Gδ set.
Known: Käenmäki and Rutar, arXiv:2309.11971, Proposition 2.4 (i) of version 2. -/
theorem isGδ_setOf_le_assouadDimAt (K : Set (Fin d → ℝ)) (s : ℝ) :
    IsGδ {x : Fin d → ℝ | s ≤ assouadDimAt K x} := by
  have e : {x : Fin d → ℝ | s ≤ assouadDimAt K x} =
      ⋂ q ∈ {q : ℚ | 0 ≤ q ∧ (q : ℝ) < s}, ⋂ N : ℕ,
        {x : Fin d → ℝ | ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ R < 1 / ((N : ℝ) + 1) ∧
          (N : ℝ) * (R / r) ^ (q : ℝ) < (covNum (K ∩ closedBall x R) r : ℝ)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    rw [le_assouadDimAt_iff_forall_rat]
    constructor
    · intro h q hq N
      exact (not_assouadDimAtLE_iff_forall_nat K x q).mp (h q hq.1 hq.2) N
    · intro h q hq0 hqs
      exact (not_assouadDimAtLE_iff_forall_nat K x q).mpr (h q ⟨hq0, hqs⟩)
  rw [e]
  exact IsGδ.biInter (Set.to_countable _) fun q _ => IsGδ.iInter fun N =>
    (isOpen_setOf_exists_count_gt K q N _).isGδ

end Dim

section OpenSystem

/-- A function whose upper level sets are Gδ in `X` has a family of open sets `U k n`:
a point with `k / n ≤ ψ x` is in `U k n`, and a point with `ψ x < t` is outside `U k n` for all
large `n` and all `k` with `t ≤ k / n`. -/
theorem exists_open_system_of_isGδ {E : Type*} [TopologicalSpace E] (X : Set E) (ψ : E → ℝ)
    (hG : ∀ s : ℝ, ∃ G : Set E, IsGδ G ∧ G ∩ X = {x | x ∈ X ∧ s ≤ ψ x}) :
    ∃ U : ℕ → ℕ → Set E, (∀ k n : ℕ, IsOpen (U k n)) ∧
      (∀ k n : ℕ, ∀ x ∈ X, 0 < n → (k : ℝ) / n ≤ ψ x → x ∈ U k n) ∧
      (∀ x ∈ X, ∀ t : ℝ, ψ x < t →
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ k : ℕ, t ≤ (k : ℝ) / n → x ∉ U k n) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  choose G hGδ hGX using fun i : ℕ => hG ((e i : ℚ) : ℝ)
  choose O hOo hOe using fun i : ℕ => (hGδ i).eq_iInter_nat
  refine ⟨fun k n => ⋂ i ∈ Finset.range n, ⋂ m ∈ Finset.range n,
    {p | ((e i : ℚ) : ℝ) ≤ (k : ℝ) / n → p ∈ O i m}, fun k n => ?_, fun k n x hx _ hkx => ?_,
    fun x hx t ht => ?_⟩
  · refine isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun m _ => ?_
    by_cases h : ((e i : ℚ) : ℝ) ≤ (k : ℝ) / n
    · have e' : {p : E | ((e i : ℚ) : ℝ) ≤ (k : ℝ) / n → p ∈ O i m} = O i m := by
        ext p
        simp [h]
      rw [e']
      exact hOo i m
    · have e' : {p : E | ((e i : ℚ) : ℝ) ≤ (k : ℝ) / n → p ∈ O i m} = Set.univ := by
        ext p
        simp [h]
      rw [e']
      exact isOpen_univ
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro i _ m _ hik
    have hxG : x ∈ G i ∩ X := by
      rw [hGX i]
      exact ⟨hx, hik.trans hkx⟩
    have hxO : x ∈ ⋂ m, O i m := by
      rw [← hOe i]
      exact hxG.1
    exact Set.mem_iInter.mp hxO m
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ht
    obtain ⟨i₀, hi₀⟩ := he q
    have hxG : x ∉ G i₀ := by
      intro hmem
      have h1 : x ∈ G i₀ ∩ X := ⟨hmem, hx⟩
      rw [hGX i₀, hi₀] at h1
      have h2 : (q : ℝ) ≤ ψ x := h1.2
      linarith
    rw [hOe i₀, Set.mem_iInter, not_forall] at hxG
    obtain ⟨m₀, hm₀⟩ := hxG
    refine ⟨max i₀ m₀ + 1, fun n hn k hk hmem => ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hmem
    have hi : i₀ ∈ Finset.range n :=
      Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) hn)
    have hm : m₀ ∈ Finset.range n :=
      Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) hn)
    have hle : ((e i₀ : ℚ) : ℝ) ≤ (k : ℝ) / n := by
      rw [hi₀]
      linarith
    exact hm₀ (hmem i₀ hi m₀ hm hle)

end OpenSystem

section Nets

variable {E : Type*} [PseudoMetricSpace E]

/-- A totally bounded set has a finite subset of points with mutual distances at least `ρ`
that comes within `ρ` of each point of the set. -/
theorem exists_separated_net_of_totallyBounded {V : Set E} (hV : TotallyBounded V) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ Y : Finset E, (Y : Set E) ⊆ V ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ρ ≤ dist y y') ∧
      ∀ v ∈ V, ∃ y ∈ Y, dist v y < ρ := by
  classical
  obtain ⟨t, ht, hVt⟩ := Metric.totallyBounded_iff.mp hV (ρ / 2) (half_pos hρ)
  -- A set of points of `V` with mutual distances at least `ρ` has at most as many points as `t`.
  have hbound : ∀ S : Finset E, (S : Set E) ⊆ V →
      (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → ρ ≤ dist y y') → S.card ≤ ht.toFinset.card := by
    intro S hSV hsep
    have hex : ∀ y ∈ S, ∃ c ∈ ht.toFinset, y ∈ ball c (ρ / 2) := fun y hy => by
      simpa using mem_iUnion₂.mp (hVt (hSV hy))
    choose! c hct hc using hex
    refine Finset.card_le_card_of_injOn c (fun y hy => hct y hy) ?_
    intro y hy y' hy' hyy
    by_contra hne
    have h1 : dist y (c y) < ρ / 2 := mem_ball.mp (hc y hy)
    have h2 : dist y' (c y') < ρ / 2 := mem_ball.mp (hc y' hy')
    have h3 : dist y y' ≤ dist y (c y) + dist (c y) y' := dist_triangle _ _ _
    have h4 : dist (c y) y' = dist y' (c y') := by rw [hyy, dist_comm]
    have := hsep y hy y' hy' hne
    linarith
  -- If there is no net, then there are such sets with any number of points.
  by_contra hno
  push Not at hno
  have hstep : ∀ n : ℕ, ∃ S : Finset E, (S : Set E) ⊆ V ∧
      (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → ρ ≤ dist y y') ∧ S.card = n := by
    intro n
    induction n with
    | zero => exact ⟨∅, by simp, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨S, hSV, hsep, hcard⟩ := ih
      obtain ⟨v, hvV, hv⟩ := hno S hSV hsep
      have hvS : v ∉ S := fun hvS => by
        have := hv v hvS
        rw [dist_self] at this
        linarith
      refine ⟨insert v S, ?_, ?_, ?_⟩
      · intro y hy
        rw [Finset.coe_insert] at hy
        rcases hy with rfl | hy
        · exact hvV
        · exact hSV hy
      · intro y hy y' hy' hne
        rw [Finset.mem_insert] at hy hy'
        rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
        · exact absurd rfl hne
        · exact hv y' hy'
        · rw [dist_comm]
          exact hv y hy
        · exact hsep y hy y' hy' hne
      · rw [Finset.card_insert_of_notMem hvS, hcard]
  obtain ⟨S, hSV, hsep, hcard⟩ := hstep (ht.toFinset.card + 1)
  have := hbound S hSV hsep
  omega

/-- Points of `A` with mutual distances at least `ρ` are at most as many as the balls of
radius `ρ / 3` in a cover of `A`. -/
theorem card_le_covNum_of_separated {A : Set E} {S : Finset E} {ρ : ℝ} {n : ℕ} (hρ : 0 < ρ)
    (hS : (S : Set E) ⊆ A) (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ρ ≤ dist p q)
    (hA : CoveredBy A (ρ / 3) n) : S.card ≤ covNum A (ρ / 3) := by
  obtain ⟨F, hF, hAF⟩ := coveredBy_covNum hA
  have hsep' : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * (ρ / 3) < dist p q := fun p hp q hq hpq => by
    have := hsep p hp q hq hpq
    linarith
  exact (card_le_of_separated hS hsep' hAF).trans hF

/-- A finite union is covered by the sum of the counts of its parts. -/
theorem CoveredBy.biUnion_sum {ι : Type*} (s : Finset ι) {A : ι → Set E} {r : ℝ} {c : ι → ℕ}
    (h : ∀ i ∈ s, CoveredBy (A i) r (c i)) : CoveredBy (⋃ i ∈ s, A i) r (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact h1.union h2

end Nets

section GridBounds

variable {D : ℕ}

/-- The inequality for the middle radii in `covNum_grid_le`. -/
theorem grid_count_mid {D n k c : ℕ} (hn : 0 < n) (hk : k ≤ n * D) (hc2 : D * c ≤ k + D)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 2 ^ n) :
    (a * 2 ^ c / 2 ^ n) ^ D ≤ 2 ^ D * a ^ ((k : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hke : (k : ℝ) / n ≤ D := by
    rw [div_le_iff₀ hn']
    have h : ((k : ℕ) : ℝ) ≤ ((n * D : ℕ) : ℝ) := Nat.cast_le.mpr hk
    push_cast at h
    linarith
  have hX : 0 < a ^ ((k : ℝ) / n) := Real.rpow_pos_of_pos ha0 _
  have hY0 : 0 ≤ a ^ ((D : ℝ) - (k : ℝ) / n) := Real.rpow_nonneg ha0.le _
  -- Split the power `a ^ D`.
  have hsplit : a ^ D = a ^ ((k : ℝ) / n) * a ^ ((D : ℝ) - (k : ℝ) / n) := by
    rw [← Real.rpow_add ha0, ← Real.rpow_natCast]
    congr 1
    ring
  -- The second factor is at most `2 ^ (n D - k)`.
  have hY : a ^ ((D : ℝ) - (k : ℝ) / n) ≤ (2 : ℝ) ^ (n * D - k) := by
    have h1 : a ^ ((D : ℝ) - (k : ℝ) / n) ≤ ((2 : ℝ) ^ n) ^ ((D : ℝ) - (k : ℝ) / n) :=
      Real.rpow_le_rpow ha0.le ha (sub_nonneg.mpr hke)
    have h2 : ((2 : ℝ) ^ n) ^ ((D : ℝ) - (k : ℝ) / n) = (2 : ℝ) ^ (n * D - k) := by
      rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 (n * D - k),
        Nat.cast_sub hk]
      congr 1
      push_cast
      field_simp
    rw [h2] at h1
    exact h1
  -- The powers of `2`.
  have hpow : (2 : ℝ) ^ (n * D - k) * 2 ^ (c * D) ≤ 2 ^ D * 2 ^ (n * D) := by
    rw [← pow_add, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [Nat.mul_comm c D]
    omega
  have hexp : (a * 2 ^ c / 2 ^ n) ^ D = a ^ D * 2 ^ (c * D) / 2 ^ (n * D) := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
  rw [hexp, hsplit, div_le_iff₀ (by positivity)]
  calc a ^ ((k : ℝ) / n) * a ^ ((D : ℝ) - (k : ℝ) / n) * 2 ^ (c * D)
      ≤ a ^ ((k : ℝ) / n) * (2 : ℝ) ^ (n * D - k) * 2 ^ (c * D) := by gcongr
    _ = a ^ ((k : ℝ) / n) * ((2 : ℝ) ^ (n * D - k) * 2 ^ (c * D)) := by ring
    _ ≤ a ^ ((k : ℝ) / n) * (2 ^ D * 2 ^ (n * D)) := by gcongr
    _ = 2 ^ D * a ^ ((k : ℝ) / n) * 2 ^ (n * D) := by ring

/-- The inequality for the small radii in `covNum_grid_le`. -/
theorem grid_count_small {D n k c : ℕ} (hn : 0 < n) (hc2 : D * c ≤ k + D) {a : ℝ}
    (ha : 2 ^ n ≤ a) : ((2 : ℝ) ^ c) ^ D ≤ 2 ^ D * a ^ ((k : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : ((2 : ℝ) ^ c) ^ D ≤ 2 ^ D * 2 ^ k := by
    rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [Nat.mul_comm c D]
    omega
  have h2 : ((2 : ℝ) ^ n) ^ ((k : ℝ) / n) = 2 ^ k := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 k]
    congr 1
    field_simp
  have h3 : ((2 : ℝ) ^ n) ^ ((k : ℝ) / n) ≤ a ^ ((k : ℝ) / n) :=
    Real.rpow_le_rpow (by positivity) ha (by positivity)
  rw [h2] at h3
  calc ((2 : ℝ) ^ c) ^ D ≤ 2 ^ D * 2 ^ k := h1
    _ ≤ 2 ^ D * a ^ ((k : ℝ) / n) := by gcongr

-- The proof does not use the hypotheses `hc1` and `hcn`. They stay in the statement for the
-- files that use this theorem.
set_option linter.unusedVariables false in
/-- A grid with spacing `ρ / 2 ^ n` and `2 ^ c` points on each axis, where `D c` is between `k`
and `k + D`, has at every radius `r` at most `4 ^ D * max 1 ((ρ / r) ^ (k / n))` balls in its
least cover. -/
theorem covNum_grid_le (p : Fin D → ℝ) {n k c : ℕ} (hn : 0 < n) (hk : k ≤ n * D)
    (hc1 : k ≤ D * c) (hc2 : D * c ≤ k + D) (hcn : c ≤ n) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    (covNum (grid p (ρ * (1 / 2 : ℝ) ^ n) (2 ^ c)) r : ℝ) ≤
      4 ^ D * max 1 ((ρ / r) ^ ((k : ℝ) / n)) := by
  set σ : ℝ := ρ * (1 / 2 : ℝ) ^ n with hσdef
  set a : ℝ := ρ / r with hadef
  have hσ : 0 < σ := by positivity
  have ha0 : 0 < a := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hρσ : ρ = σ * 2 ^ n := by
    rw [hσdef, one_div, inv_pow]
    field_simp
  have hmax1 : (1 : ℝ) ≤ max 1 (a ^ ((k : ℝ) / n)) := le_max_left _ _
  have hmax2 : a ^ ((k : ℝ) / n) ≤ max 1 (a ^ ((k : ℝ) / n)) := le_max_right _ _
  have h4 : (1 : ℝ) ≤ 4 ^ D := one_le_pow₀ (by norm_num)
  have hq : ((2 ^ c : ℕ) : ℝ) = 2 ^ c := by push_cast; rfl
  have hside : (((2 ^ c : ℕ) : ℝ) - 1) * σ ≤ 2 ^ c * σ := by
    rw [hq]
    nlinarith
  rcases le_or_gt ((2 : ℝ) ^ c * σ) r with h1 | h1
  · -- The whole grid is in one ball of radius `r`.
    have hsub : grid p σ (2 ^ c) ⊆ closedBall p r :=
      grid_subset_closedBall hσ.le hr.le (hside.trans h1)
    have hle : covNum (grid p σ (2 ^ c)) r ≤ 1 :=
      covNum_le (coveredBy_one_of_subset_closedBall hsub)
    calc (covNum (grid p σ (2 ^ c)) r : ℝ) ≤ 1 := by exact_mod_cast hle
      _ = 1 * 1 := by ring
      _ ≤ 4 ^ D * max 1 (a ^ ((k : ℝ) / n)) := mul_le_mul h4 hmax1 zero_le_one (by positivity)
  · rcases le_or_gt σ r with h2 | h2
    · -- The radius is between the spacing and the side of the grid.
      have hL0 : 0 ≤ (2 : ℝ) ^ c * σ := by positivity
      have hsub : grid p σ (2 ^ c) ⊆ closedBall p (2 ^ c * σ) :=
        grid_subset_closedBall hσ.le hL0 hside
      have hle := covNum_le ((closedBall_coveredBy p hr hL0).subset hsub)
      have hquot : 1 < 2 ^ c * σ / r := (one_lt_div hr).mpr h1
      have hfloor : ((⌊2 ^ c * σ / r⌋₊ : ℕ) : ℝ) ≤ 2 ^ c * σ / r :=
        Nat.floor_le (by positivity)
      have hcount : (((⌊2 ^ c * σ / r⌋₊ + 1) ^ D : ℕ) : ℝ) ≤ (2 * (2 ^ c * σ / r)) ^ D := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith) D
      have haeq : 2 ^ c * σ / r = a * 2 ^ c / 2 ^ n := by
        rw [hadef, hρσ]
        field_simp
      have ha_le : a ≤ 2 ^ n := by
        rw [hadef, hρσ, div_le_iff₀ hr]
        nlinarith
      have hmid := grid_count_mid (c := c) hn hk hc2 ha0 ha_le
      calc (covNum (grid p σ (2 ^ c)) r : ℝ)
          ≤ (((⌊2 ^ c * σ / r⌋₊ + 1) ^ D : ℕ) : ℝ) := by exact_mod_cast hle
        _ ≤ (2 * (2 ^ c * σ / r)) ^ D := hcount
        _ = 2 ^ D * (a * 2 ^ c / 2 ^ n) ^ D := by rw [mul_pow, haeq]
        _ ≤ 2 ^ D * (2 ^ D * a ^ ((k : ℝ) / n)) := by gcongr
        _ = 4 ^ D * a ^ ((k : ℝ) / n) := by
          rw [← mul_assoc, ← mul_pow]
          norm_num
        _ ≤ 4 ^ D * max 1 (a ^ ((k : ℝ) / n)) := by gcongr
    · -- The radius is below the spacing: one ball for each point of the grid.
      have hle := covNum_le (grid_coveredBy_card p σ (2 ^ c) hr.le)
      have ha_ge : (2 : ℝ) ^ n ≤ a := by
        rw [hadef, hρσ, le_div_iff₀ hr]
        nlinarith
      have hsmall := grid_count_small (D := D) (k := k) (c := c) hn hc2 ha_ge
      have h24 : (2 : ℝ) ^ D ≤ 4 ^ D := pow_le_pow_left₀ (by norm_num) (by norm_num) D
      calc (covNum (grid p σ (2 ^ c)) r : ℝ) ≤ (((2 ^ c) ^ D : ℕ) : ℝ) := by exact_mod_cast hle
        _ = ((2 : ℝ) ^ c) ^ D := by push_cast; rfl
        _ ≤ 2 ^ D * a ^ ((k : ℝ) / n) := hsmall
        _ ≤ 4 ^ D * max 1 (a ^ ((k : ℝ) / n)) :=
          mul_le_mul h24 hmax2 (by positivity) (by positivity)

/-- A grid with spacing `σ` and `2 ^ c` points on each axis needs at least `2 ^ k / 3 ^ D` balls
of radius `σ`, when `k ≤ D c`. -/
theorem le_covNum_grid (p : Fin D → ℝ) {k c : ℕ} (hc1 : k ≤ D * c) {σ : ℝ} (hσ : 0 < σ) :
    (2 : ℝ) ^ k / 3 ^ D ≤ (covNum (grid p σ (2 ^ c)) σ : ℝ) := by
  obtain ⟨F, hF, hcov⟩ := coveredBy_covNum (grid_coveredBy_card p σ (2 ^ c) hσ.le)
  have h1 := grid_card_le_of_cover (p := p) (n := 2 ^ c) hσ le_rfl hcov
  have h2 : (((2 ^ c : ℕ) : ℝ) * σ / (3 * σ)) ^ D = (2 : ℝ) ^ (D * c) / 3 ^ D := by
    have h : ((2 ^ c : ℕ) : ℝ) * σ / (3 * σ) = 2 ^ c / 3 := by
      push_cast
      field_simp
    rw [h, div_pow, ← pow_mul, mul_comm]
  have h3 : (2 : ℝ) ^ k ≤ 2 ^ (D * c) := pow_le_pow_right₀ (by norm_num) hc1
  calc (2 : ℝ) ^ k / 3 ^ D ≤ 2 ^ (D * c) / 3 ^ D :=
        div_le_div_of_nonneg_right h3 (by positivity)
    _ = (((2 ^ c : ℕ) : ℝ) * σ / (3 * σ)) ^ D := h2.symm
    _ ≤ F.card := h1
    _ ≤ covNum (grid p σ (2 ^ c)) σ := by exact_mod_cast hF

end GridBounds

/-- A sum of powers of `2` over distinct levels of a strictly increasing sequence is at most
the geometric series. -/
theorem sum_two_rpow_le {ε : ℝ} (hε : 0 < ε) {a : ℕ → ℕ} (ha : StrictMono a) (S : Finset ℕ)
    (A : ℕ) (hS : ∀ m ∈ S, A ≤ a m) :
    ∑ m ∈ S, (2 : ℝ) ^ (-(ε * ((a m : ℝ) - A))) ≤ 1 / (1 - (2 : ℝ) ^ (-ε)) := by
  classical
  set x : ℝ := (2 : ℝ) ^ (-ε) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hinj : Set.InjOn (fun m => a m - A) (S : Set ℕ) := by
    intro m hm m' hm' hmm
    have h1 := hS m hm
    have h2 := hS m' hm'
    apply ha.injective
    simp only at hmm
    omega
  have hterm : ∀ m ∈ S, (2 : ℝ) ^ (-(ε * ((a m : ℝ) - A))) = x ^ (a m - A) := by
    intro m hm
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_sub (hS m hm)]
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun i => x ^ i) hinj, one_div,
    ← tsum_geometric_of_lt_one hx0 hx1]
  exact (summable_geometric_of_lt_one hx0 hx1).sum_le_tsum _ fun i _ => by positivity

end Fractals.Pointwise
