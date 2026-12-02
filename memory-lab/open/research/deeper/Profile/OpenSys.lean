/-
The open sets and the choice of the blocks (the sections "The open sets" and "The set" of
`research/2026-11-15-deeper/proofs.md`, Part I).

A direction `θ` is recorded by the point `ee θ = (cos 2θ, sin 2θ)` of the plane, which does not
change when `θ` moves by `π`. So open sets of the plane give open sets of directions that have
the period `π`.
-/
import Mathlib

open Set Metric

namespace Fractals.Profile

/-- The point of the unit circle that records the direction `θ` up to multiples of `π`. -/
noncomputable def ee (θ : ℝ) : ℝ × ℝ := (Real.cos (2 * θ), Real.sin (2 * θ))

/-- (E0) `ee` is continuous. -/
theorem continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

/-- (E1) Two directions with the same point differ by a multiple of `π`. -/
theorem ee_eq_imp (θ x : ℝ) (h : ee θ = ee x) : ∃ m : ℤ, θ = x + m * Real.pi := by
  have h1 : Real.cos (2 * θ) = Real.cos (2 * x) := congrArg Prod.fst h
  have h2 : Real.sin (2 * θ) = Real.sin (2 * x) := congrArg Prod.snd h
  have h3 : ((2 * θ : ℝ) : Real.Angle) = ((2 * x : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj h1 h2
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h3
  obtain ⟨k, hk⟩ := h3
  exact ⟨k, by linarith⟩

/-- (E1) A function with the period `π` takes the same value at two directions with the same
point. -/
theorem eq_of_ee_eq (φ : ℝ → ℝ) (hper : ∀ θ, φ (θ + Real.pi) = φ θ) (θ x : ℝ)
    (h : ee θ = ee x) : φ θ = φ x := by
  obtain ⟨m, hm⟩ := ee_eq_imp θ x h
  have hp : Function.Periodic φ Real.pi := hper
  rw [hm]
  exact hp.int_mul m x

/-- (E2) Every point `ee θ` comes from a direction in `[0, π]`. -/
theorem exists_Icc_ee (θ : ℝ) : ∃ x ∈ Set.Icc (0 : ℝ) Real.pi, ee x = ee θ := by
  have hpi := Real.pi_pos
  have h1 : (⌊θ / Real.pi⌋ : ℝ) * Real.pi ≤ θ := (le_div_iff₀ hpi).mp (Int.floor_le _)
  have h2 : θ < ((⌊θ / Real.pi⌋ : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)
  refine ⟨θ - ⌊θ / Real.pi⌋ * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
  have e : 2 * (θ - ⌊θ / Real.pi⌋ * Real.pi) = 2 * θ - ⌊θ / Real.pi⌋ * (2 * Real.pi) := by
    ring
  unfold ee
  rw [e, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

/-- (E3) The distance of two points, by the sine of the difference of the directions. -/
theorem dist_ee_le (θ c : ℝ) : dist (ee θ) (ee c) ≤ 2 * |Real.sin (θ - c)| := by
  unfold ee
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have e1 : (2 * θ - 2 * c) / 2 = θ - c := by ring
  have hB := abs_nonneg (Real.sin (θ - c))
  apply max_le
  · rw [Real.cos_sub_cos, e1]
    have hA := Real.abs_sin_le_one ((2 * θ + 2 * c) / 2)
    calc |-2 * Real.sin ((2 * θ + 2 * c) / 2) * Real.sin (θ - c)|
        = 2 * |Real.sin ((2 * θ + 2 * c) / 2)| * |Real.sin (θ - c)| := by
          rw [abs_mul, abs_mul]; norm_num
      _ ≤ 2 * 1 * |Real.sin (θ - c)| := by gcongr
      _ = 2 * |Real.sin (θ - c)| := by ring
  · rw [Real.sin_sub_sin, e1]
    have hA := Real.abs_cos_le_one ((2 * θ + 2 * c) / 2)
    calc |2 * Real.sin (θ - c) * Real.cos ((2 * θ + 2 * c) / 2)|
        = 2 * |Real.sin (θ - c)| * |Real.cos ((2 * θ + 2 * c) / 2)| := by
          rw [abs_mul, abs_mul]; norm_num
      _ ≤ 2 * |Real.sin (θ - c)| * 1 := by gcongr
      _ = 2 * |Real.sin (θ - c)| := by ring

/-- (E3) An open set of the plane that contains `ee c` contains `ee θ` for all `θ` with a small
`|sin (θ - c)|`. -/
theorem exists_eta (O : Set (ℝ × ℝ)) (hO : IsOpen O) (c : ℝ) (hc : ee c ∈ O) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ θ, |Real.sin (θ - c)| < η → ee θ ∈ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (ee c) hc
  refine ⟨min 1 (ε / 2), lt_min one_pos (half_pos hε), min_le_left _ _, fun θ hθ => hball ?_⟩
  rw [Metric.mem_ball]
  have h1 := dist_ee_le θ c
  have h2 : |Real.sin (θ - c)| < ε / 2 := lt_of_lt_of_le hθ (min_le_right _ _)
  linarith

/-- A sequence that runs through a dense subset of `(0, 1]`. -/
theorem exists_dense_seq : ∃ sq : ℕ → ℝ, (∀ i, 0 < sq i ∧ sq i ≤ 1) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ i, a < sq i ∧ sq i < b := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  refine ⟨fun i => if 0 < (f i : ℝ) ∧ (f i : ℝ) ≤ 1 then (f i : ℝ) else 1, fun i => ?_,
    fun a b ha hab hb => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact ⟨one_pos, le_refl _⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
    obtain ⟨i, rfl⟩ := hf q
    have h : 0 < (f i : ℝ) ∧ (f i : ℝ) ≤ 1 := ⟨by linarith, by linarith⟩
    refine ⟨i, ?_⟩
    simp only [ite_eq_left h]
    exact ⟨hq1, hq2⟩

/-- For one value `s`: closed sets `K k` of the plane such that the directions with `φ θ < s`
are exactly the directions whose point is in some `K k`. -/
theorem exists_closed_family (φ : ℝ → ℝ) (hper : ∀ θ, φ (θ + Real.pi) = φ θ) (s : ℝ)
    (hG : IsGδ {θ : ℝ | s ≤ φ θ}) :
    ∃ K : ℕ → Set (ℝ × ℝ), (∀ k, IsClosed (K k)) ∧ (∀ θ, s ≤ φ θ → ∀ k, ee θ ∉ K k) ∧
      (∀ θ, φ θ < s → ∃ k, ee θ ∈ K k) := by
  obtain ⟨W, hWo, hWe⟩ := hG.eq_iInter_nat
  refine ⟨fun k => ee '' ((W k)ᶜ ∩ Set.Icc 0 Real.pi), fun k => ?_, fun θ hθ k hmem => ?_,
    fun θ hθ => ?_⟩
  · have hcomp : IsCompact ((W k)ᶜ ∩ Set.Icc 0 Real.pi) :=
      isCompact_Icc.inter_left (hWo k).isClosed_compl
    exact (hcomp.image continuous_ee).isClosed
  · obtain ⟨x, ⟨hxW, _⟩, hx⟩ := hmem
    have hφ : φ x = φ θ := eq_of_ee_eq φ hper x θ hx
    have hx' : x ∈ {θ : ℝ | s ≤ φ θ} := by
      show s ≤ φ x
      rw [hφ]; exact hθ
    rw [hWe] at hx'
    exact hxW (Set.mem_iInter.mp hx' k)
  · obtain ⟨x, hxI, hx⟩ := exists_Icc_ee θ
    have hφ : φ x = φ θ := eq_of_ee_eq φ hper x θ hx
    have hx' : x ∉ ⋂ k, W k := by
      rw [← hWe]
      show ¬ s ≤ φ x
      rw [hφ]; exact not_le.mpr hθ
    rw [Set.mem_iInter, not_forall] at hx'
    obtain ⟨k, hk⟩ := hx'
    exact ⟨k, x, ⟨hk, hxI⟩, hx⟩

/-- **The open sets** `U_{i,n}` (as sets `O i n` of the plane, pulled back by `ee`), with the
properties (U1) and (U3) of the written proof. -/
theorem exists_open_system (φ : ℝ → ℝ) (hper : ∀ θ, φ (θ + Real.pi) = φ θ)
    (hG : ∀ s : ℝ, IsGδ {θ : ℝ | s ≤ φ θ}) (sq : ℕ → ℝ) :
    ∃ O : ℕ → ℕ → Set (ℝ × ℝ), (∀ i n, IsOpen (O i n)) ∧
      (∀ i n θ, sq i ≤ φ θ → ee θ ∈ O i n) ∧
      (∀ j θ, φ θ < sq j → ∃ N, ∀ n, N ≤ n → ∀ i, sq j ≤ sq i → ee θ ∉ O i n) := by
  choose K hKc hK1 hK2 using fun j => exists_closed_family φ hper (sq j) (hG (sq j))
  refine ⟨fun i n => ⋂ j ∈ Finset.range (n + 1), ⋂ k ∈ Finset.range (n + 1),
    {p | sq j ≤ sq i → p ∉ K j k}, fun i n => ?_, fun i n θ hθ => ?_, fun j θ hθ => ?_⟩
  · refine isOpen_biInter_finset fun j _ => isOpen_biInter_finset fun k _ => ?_
    by_cases h : sq j ≤ sq i
    · have e : {p : ℝ × ℝ | sq j ≤ sq i → p ∉ K j k} = (K j k)ᶜ := by
        ext p
        simp [h]
      rw [e]
      exact (hKc j k).isOpen_compl
    · have e : {p : ℝ × ℝ | sq j ≤ sq i → p ∉ K j k} = Set.univ := by
        ext p
        simp [h]
      rw [e]
      exact isOpen_univ
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro j _ k _ hji
    exact hK1 j θ (le_trans hji hθ) k
  · obtain ⟨k, hk⟩ := hK2 j θ hθ
    refine ⟨max j k, fun n hn i hji hmem => ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hmem
    have hj : j ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_max_left _ _) hn))
    have hk' : k ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_max_right _ _) hn))
    exact hmem j hj k hk' hji hk

/-- A countable choice of centres: if every admissible centre `c` has a positive radius `r c`,
then countably many admissible centres are enough to see every admissible direction. -/
theorem exists_countable_cover (P : ℝ → Prop) (r : ℝ → ℝ) (hr : ∀ c, P c → 0 < r c) :
    ∃ T : Set ℝ, T.Countable ∧ (∀ c ∈ T, P c) ∧
      ∀ θ, P θ → ∃ c ∈ T, |Real.sin (θ - c)| < r c := by
  let s : {c : ℝ // P c} → Set ℝ := fun c => {θ | |Real.sin (θ - c.1)| < r c.1}
  have hs : ∀ c, IsOpen (s c) := by
    intro c
    have hc : Continuous fun θ : ℝ => |Real.sin (θ - c.1)| := by fun_prop
    exact isOpen_lt hc continuous_const
  obtain ⟨T, hTc, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable s hs
  refine ⟨Subtype.val '' T, hTc.image _, ?_, ?_⟩
  · rintro _ ⟨c, _, rfl⟩
    exact c.2
  · intro θ hθ
    have h1 : θ ∈ ⋃ c, s c := by
      refine Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, ?_⟩
      show |Real.sin (θ - θ)| < r θ
      rw [sub_self, Real.sin_zero, abs_zero]
      exact hr θ hθ
    rw [← hTu] at h1
    obtain ⟨c, hc, h⟩ := Set.mem_iUnion₂.mp h1
    exact ⟨c.1, ⟨c, hc, rfl⟩, h⟩

/-- **The choice of the blocks.** Countably many triples (value index, level, direction) with a
protection radius `bη`, numbered by `ℕ` (repetitions are allowed, and blocks of level 0 need not
be protected), such that every direction `θ` in `U_{i,n}` is seen in full by a block of the
pair `(i, n)`. -/
theorem exists_blocks (O : ℕ → ℕ → Set (ℝ × ℝ)) (hO : ∀ i n, IsOpen (O i n))
    (om : ℕ → ℕ → ℝ → ℝ) (hom : ∀ i n η, 0 < η → 0 < om i n η) :
    ∃ (bi bn : ℕ → ℕ) (bc bη : ℕ → ℝ),
      (∀ m, 0 < bη m ∧ bη m ≤ 1) ∧
      (∀ m, bn m = 0 ∨ ∀ θ, |Real.sin (θ - bc m)| < bη m → ee θ ∈ O (bi m) (bn m)) ∧
      (∀ i n θ, ee θ ∈ O i n →
        ∃ m, bi m = i ∧ bn m = n ∧ |Real.sin (θ - bc m)| < om i n (bη m)) := by
  -- the protection radius of a direction `c` for the pair `(i, n)`
  have hη : ∀ (i n : ℕ) (c : ℝ), ∃ η : ℝ, ee c ∈ O i n →
      0 < η ∧ η ≤ 1 ∧ ∀ θ, |Real.sin (θ - c)| < η → ee θ ∈ O i n := by
    intro i n c
    by_cases hc : ee c ∈ O i n
    · obtain ⟨η, h⟩ := exists_eta (O i n) (hO i n) c hc
      exact ⟨η, fun _ => h⟩
    · exact ⟨1, fun h => absurd h hc⟩
  choose η hη using hη
  -- countably many centres for each pair `(i, n)`
  have hT : ∀ i n : ℕ, ∃ T : Set ℝ, T.Countable ∧ (∀ c ∈ T, ee c ∈ O i n) ∧
      ∀ θ, ee θ ∈ O i n → ∃ c ∈ T, |Real.sin (θ - c)| < om i n (η i n c) := fun i n =>
    exists_countable_cover (fun c => ee c ∈ O i n) (fun c => om i n (η i n c))
      (fun c hc => hom i n _ (hη i n c hc).1)
  choose T hTc hTO hTcov using hT
  -- the countable set of all blocks, with one dummy block of level 0
  obtain ⟨S, hS⟩ : ∃ S : Set (ℕ × ℕ × ℝ × ℝ),
      S = insert (0, 0, 0, 1) (⋃ i, ⋃ n, (fun c : ℝ => (i, n, c, η i n c)) '' T i n) :=
    ⟨_, rfl⟩
  have hSc : S.Countable := by
    rw [hS]
    exact (Set.countable_iUnion fun i => Set.countable_iUnion fun n =>
      (hTc i n).image _).insert _
  have hSne : S.Nonempty := by
    rw [hS]
    exact Set.insert_nonempty _ _
  obtain ⟨f, hf⟩ := hSc.exists_eq_range hSne
  have hfS : ∀ m, f m ∈ S := fun m => by
    rw [hf]
    exact Set.mem_range_self m
  have hP : ∀ q ∈ S, 0 < q.2.2.2 ∧ q.2.2.2 ≤ 1 ∧
      (q.2.1 = 0 ∨ ∀ θ, |Real.sin (θ - q.2.2.1)| < q.2.2.2 → ee θ ∈ O q.1 q.2.1) := by
    intro q hq
    rw [hS] at hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨one_pos, le_refl _, Or.inl rfl⟩
    · simp only [Set.mem_iUnion, Set.mem_image] at hq
      obtain ⟨i, n, c, hcT, rfl⟩ := hq
      obtain ⟨h1, h2, h3⟩ := hη i n c (hTO i n c hcT)
      exact ⟨h1, h2, Or.inr h3⟩
  refine ⟨fun m => (f m).1, fun m => (f m).2.1, fun m => (f m).2.2.1, fun m => (f m).2.2.2,
    fun m => ⟨(hP _ (hfS m)).1, (hP _ (hfS m)).2.1⟩, fun m => (hP _ (hfS m)).2.2, ?_⟩
  intro i n θ hθ
  obtain ⟨c, hcT, hc⟩ := hTcov i n θ hθ
  have hmem : (i, n, c, η i n c) ∈ S := by
    rw [hS]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n, c, hcT, rfl⟩⟩)
  rw [hf] at hmem
  obtain ⟨m, hm⟩ := hmem
  refine ⟨m, ?_, ?_, ?_⟩
  · show (f m).1 = i
    rw [hm]
  · show (f m).2.1 = n
    rw [hm]
  · show |Real.sin (θ - (f m).2.2.1)| < om i n (f m).2.2.2
    rw [hm]
    exact hc

end Fractals.Profile
