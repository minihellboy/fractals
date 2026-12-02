/-
Descartes' rule of signs for exponential sums, and the crossings of the two pressures.

An exponential sum is a function `f t = ∑ c * exp (-r * t)` over finitely many pairs `(r, c)`
(rate, coefficient). Write the pairs in the order of the rates, and count the places where two
neighbouring coefficients have opposite signs. The rule of signs (Descartes, Laguerre) says that
`f` has no more real zeros than this count.

The proof is by induction on the count `V`. If `V = 0`, all terms have one sign and `f` has no
zero. Otherwise take a place where the sign changes and a number `ρ` between the two rates there.
The function `exp (ρ t) * f t` has the same zeros as `f`. Its derivative is again an exponential
sum, with `V - 1` changes of sign, so it has at most `V - 1` zeros. By Rolle's theorem a function
has at most one zero more than its derivative.

The second part applies the rule to the two column pressures of `Fractals/TenTransitions.lean`.
`psiTwo t = psiThree t` holds exactly when `D t = 5 log S₃ t - 8 log S₂ t` is zero. The derivative
of `D` is `E / (S₂ * S₃)`, and `E` is an exponential sum with six terms and three changes of sign.
So `D'` has at most three zeros and `D` has at most four. `exists_four_changes` and the
intermediate value theorem give four zeros with `t > 0`. So the two pressures agree at exactly
four points, and all four are positive.
-/
import Mathlib
import Fractals.TenTransitions

namespace Fractals

/-- The exponential sum `∑ c * exp (-r * t)` over a list of pairs `(r, c)`: rate, coefficient. -/
noncomputable def expSum (L : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (L.map fun p => p.2 * Real.exp (-p.1 * t)).sum

/-- The number of places in a list where two neighbours have opposite signs. -/
noncomputable def signChanges : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if a * b < 0 then 1 else 0) + signChanges (b :: l)

namespace ExpSums

/-! ### Exponential sums -/

@[simp] theorem expSum_nil (t : ℝ) : expSum [] t = 0 := by simp [expSum]

@[simp] theorem expSum_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) (t : ℝ) :
    expSum (p :: L) t = p.2 * Real.exp (-p.1 * t) + expSum L t := by simp [expSum]

/-- The derivative of an exponential sum is the exponential sum with the same rates and the
coefficients `-r * c`. -/
theorem hasDerivAt_expSum (L : List (ℝ × ℝ)) (t : ℝ) :
    HasDerivAt (expSum L) (expSum (L.map fun p => (p.1, -p.1 * p.2)) t) t := by
  induction L with
  | nil =>
    have h : expSum [] = fun _ => (0 : ℝ) := by funext s; simp
    rw [h]
    simpa using hasDerivAt_const t (0 : ℝ)
  | cons p L ih =>
    have h1 : HasDerivAt (fun s => p.2 * Real.exp (-p.1 * s))
        (-p.1 * p.2 * Real.exp (-p.1 * t)) t := by
      have h := (((hasDerivAt_id' t).const_mul (-p.1)).exp).const_mul p.2
      convert h using 1
      ring
    have h2 : HasDerivAt (fun s => p.2 * Real.exp (-p.1 * s) + expSum L s)
        (-p.1 * p.2 * Real.exp (-p.1 * t) + expSum (L.map fun p => (p.1, -p.1 * p.2)) t) t :=
      h1.add ih
    have h : expSum (p :: L) = fun s => p.2 * Real.exp (-p.1 * s) + expSum L s := by
      funext s; simp
    rw [h]
    simpa using h2

/-- Rates moved by `ρ`: the sum is multiplied by `exp (ρ t)`. -/
theorem expSum_shift (ρ : ℝ) (L : List (ℝ × ℝ)) (t : ℝ) :
    expSum (L.map fun p => (p.1 - ρ, p.2)) t = Real.exp (ρ * t) * expSum L t := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, expSum_cons, ih]
    rw [mul_add, show -(p.1 - ρ) * t = ρ * t + -p.1 * t by ring, Real.exp_add]
    ring

theorem expSum_neg_coeff (L : List (ℝ × ℝ)) (t : ℝ) :
    expSum (L.map fun p => (p.1, -p.2)) t = -expSum L t := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, expSum_cons, ih]
    ring

theorem expSum_nonneg (L : List (ℝ × ℝ)) (h : ∀ p ∈ L, 0 < p.2) (t : ℝ) : 0 ≤ expSum L t := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [expSum_cons]
    exact add_nonneg (mul_nonneg (h p (by simp)).le (Real.exp_pos _).le)
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- A sum with positive coefficients, and at least one term, is positive. -/
theorem expSum_pos (L : List (ℝ × ℝ)) (hne : L ≠ []) (h : ∀ p ∈ L, 0 < p.2) (t : ℝ) :
    0 < expSum L t := by
  cases L with
  | nil => exact absurd rfl hne
  | cons p L =>
    rw [expSum_cons]
    exact add_pos_of_pos_of_nonneg (mul_pos (h p (by simp)) (Real.exp_pos _))
      (expSum_nonneg L (fun q hq => h q (List.mem_cons_of_mem _ hq)) t)

/-! ### Changes of sign in a list -/

theorem mul_neg_iff_of_pos {a c : ℝ} (hc : 0 < c) : a * c < 0 ↔ a < 0 :=
  ⟨fun h => by
    by_contra h'
    exact absurd h (not_lt.2 (mul_nonneg (not_lt.1 h') hc.le)),
   fun h => mul_neg_of_neg_of_pos h hc⟩

/-- The count is the same for two lists with the same pattern of signs. -/
theorem signChanges_map_congr {α : Type*} (f g : α → ℝ) (l : List α)
    (h : ∀ x ∈ l, ∀ y ∈ l, (f x * f y < 0 ↔ g x * g y < 0)) :
    signChanges (l.map f) = signChanges (l.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      have ih' := ih fun a ha b hb =>
        h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons] at ih' ⊢
      simp only [signChanges, ih', h x (by simp) y (by simp)]

/-- The count of a list, cut at one place. -/
theorem signChanges_append (l₁ : List ℝ) (a b : ℝ) (l₂ : List ℝ) :
    signChanges (l₁ ++ a :: b :: l₂) =
      signChanges (l₁ ++ [a]) + (if a * b < 0 then 1 else 0) + signChanges (b :: l₂) := by
  induction l₁ with
  | nil => simp [signChanges]
  | cons x l₁ ih =>
    cases l₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append, signChanges]
      ring
    | cons y l₁ =>
      simp only [List.cons_append, signChanges] at ih ⊢
      rw [ih]
      ring

theorem signChanges_map_append {α : Type*} (f : α → ℝ) (l₁ : List α) (a b : α) (l₂ : List α) :
    signChanges ((l₁ ++ a :: b :: l₂).map f) =
      signChanges ((l₁ ++ [a]).map f) + (if f a * f b < 0 then 1 else 0) +
        signChanges ((b :: l₂).map f) := by
  simpa using signChanges_append (l₁.map f) (f a) (f b) (l₂.map f)

/-- If the count is not zero, there is a place where the sign changes. -/
theorem exists_split_of_signChanges_ne_zero {α : Type*} (f : α → ℝ) (l : List α)
    (h : signChanges (l.map f) ≠ 0) :
    ∃ l₁ a b l₂, l = l₁ ++ a :: b :: l₂ ∧ f a * f b < 0 := by
  induction l with
  | nil => exact absurd rfl h
  | cons x l ih =>
    cases l with
    | nil => exact absurd rfl h
    | cons y l =>
      by_cases hxy : f x * f y < 0
      · exact ⟨[], x, y, l, rfl, hxy⟩
      · simp only [List.map_cons, signChanges, hxy, ↓reduceIte, zero_add] at h
        obtain ⟨l₁, a, b, l₂, e, hab⟩ := ih (by simpa using h)
        exact ⟨x :: l₁, a, b, l₂, by rw [e]; rfl, hab⟩

/-- If the count is zero and no entry is zero, all entries have one sign. -/
theorem pos_or_neg_of_signChanges_eq_zero (l : List ℝ) (h0 : ∀ x ∈ l, x ≠ 0)
    (h : signChanges l = 0) : (∀ x ∈ l, 0 < x) ∨ (∀ x ∈ l, x < 0) := by
  induction l with
  | nil => left; simp
  | cons a l ih =>
    cases l with
    | nil =>
      rcases lt_or_gt_of_ne (h0 a (by simp)) with ha | ha
      · right; simpa using ha
      · left; simpa using ha
    | cons b l =>
      simp only [signChanges, Nat.add_eq_zero_iff] at h
      obtain ⟨hab, hl⟩ := h
      have hab' : ¬ a * b < 0 := by
        intro hh
        simp [hh] at hab
      have ha := h0 a (by simp)
      rcases ih (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) hl with hp | hn
      · left
        intro x hx
        rcases List.mem_cons.1 hx with hxa | hx
        · rw [hxa]
          by_contra hx0
          exact hab' (mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 hx0) ha) (hp b (by simp)))
        · exact hp x hx
      · right
        intro x hx
        rcases List.mem_cons.1 hx with hxa | hx
        · rw [hxa]
          by_contra hx0
          exact hab' (mul_neg_of_pos_of_neg (lt_of_le_of_ne (not_lt.1 hx0) ha.symm)
            (hn b (by simp)))
        · exact hn x hx

/-- No change of sign: the sum has no zero. -/
theorem expSum_ne_zero_of_signChanges_eq_zero (L : List (ℝ × ℝ)) (hne : L ≠ [])
    (hc : ∀ p ∈ L, p.2 ≠ 0) (h : signChanges (L.map Prod.snd) = 0) (t : ℝ) :
    expSum L t ≠ 0 := by
  have h0 : ∀ x ∈ L.map Prod.snd, x ≠ 0 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hc p hp
  rcases pos_or_neg_of_signChanges_eq_zero (L.map Prod.snd) h0 h with hp | hn
  · exact (expSum_pos L hne (fun p hp' => hp p.2 (List.mem_map.2 ⟨p, hp', rfl⟩)) t).ne'
  · have hpos := expSum_pos (L.map fun p => (p.1, -p.2)) (by simpa using hne) (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact neg_pos.2 (hn p.2 (List.mem_map.2 ⟨p, hp, rfl⟩))) t
    rw [expSum_neg_coeff] at hpos
    linarith

end ExpSums

/-! ### Rolle's theorem and the number of zeros -/

/-- A function on the real line has at most one zero more than its derivative. -/
theorem encard_zeros_le_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {m : ℕ}
    (hm : {t | f' t = 0}.encard ≤ m) : {t | f t = 0}.encard ≤ m + 1 := by
  -- Between a finite set of zeros of `f` there are zeros of `f'`, one fewer.
  have key : ∀ s : Finset ℝ, (∀ x ∈ s, f x = 0) →
      (s.card : ℕ∞) ≤ {t | f' t = 0 ∧ ∃ x ∈ s, t < x}.encard + 1 := by
    intro s
    induction s using Finset.induction_on_max with
    | empty => intro _; simp
    | insert a s has ih =>
      intro hz
      have hnotin : a ∉ s := fun h => lt_irrefl a (has a h)
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      · have hz' : ∀ x ∈ s, f x = 0 := fun x hx => hz x (Finset.mem_insert_of_mem hx)
        obtain ⟨b, hb, hbmax⟩ := s.exists_max_image id hne
        have hba : b < a := has b hb
        obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hba
          (fun x _ => (hf x).continuousAt.continuousWithinAt)
          ((hz' b hb).trans (hz a (Finset.mem_insert_self _ _)).symm) (fun x _ => hf x)
        have hnot : c ∉ {t | f' t = 0 ∧ ∃ x ∈ s, t < x} := by
          rintro ⟨-, x, hx, hcx⟩
          exact absurd (hcx.trans_le (hbmax x hx)) (not_lt.2 hc.1.le)
        have hsub : insert c {t | f' t = 0 ∧ ∃ x ∈ s, t < x} ⊆
            {t | f' t = 0 ∧ ∃ x ∈ insert a s, t < x} := by
          intro t ht
          rcases Set.mem_insert_iff.1 ht with rfl | ⟨h1, x, hx, htx⟩
          · exact ⟨hc0, a, Finset.mem_insert_self _ _, hc.2⟩
          · exact ⟨h1, x, Finset.mem_insert_of_mem hx, htx⟩
        have h1 := Set.encard_le_encard hsub
        rw [Set.encard_insert_of_notMem hnot] at h1
        rw [Finset.card_insert_of_notMem hnotin]
        push_cast
        calc (s.card : ℕ∞) + 1 ≤ {t | f' t = 0 ∧ ∃ x ∈ s, t < x}.encard + 1 + 1 := by
              gcongr
              exact ih hz'
          _ ≤ {t | f' t = 0 ∧ ∃ x ∈ insert a s, t < x}.encard + 1 := by
              gcongr
  by_contra hcon
  rw [not_le] at hcon
  have h2 : ((m + 1 + 1 : ℕ) : ℕ∞) ≤ {t | f t = 0}.encard := by
    have := Order.add_one_le_of_lt hcon
    exact_mod_cast this
  obtain ⟨u, hu, hucard⟩ := Set.exists_subset_encard_eq h2
  have hfin := Set.finite_of_encard_eq_coe hucard
  have hk := key hfin.toFinset fun x hx => hu (hfin.mem_toFinset.1 hx)
  rw [← hfin.encard_eq_coe_toFinset_card, hucard] at hk
  have hle : {t | f' t = 0 ∧ ∃ x ∈ hfin.toFinset, t < x}.encard ≤ m :=
    (Set.encard_le_encard fun t ht => ht.1).trans hm
  have h3 : ((m + 1 + 1 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by
    refine hk.trans ?_
    push_cast
    gcongr
  have h4 : m + 1 + 1 ≤ m + 1 := by exact_mod_cast h3
  omega

/-! ### The rule of signs -/

theorem expSum_zeros_aux (m : ℕ) : ∀ L : List (ℝ × ℝ), L ≠ [] →
    (L.Pairwise fun p q => p.1 < q.1) → (∀ p ∈ L, p.2 ≠ 0) →
    signChanges (L.map Prod.snd) = m → {t | expSum L t = 0}.encard ≤ m := by
  induction m with
  | zero =>
    intro L hne _ hc hV
    have h : {t | expSum L t = 0} = ∅ := by
      ext t
      simp [ExpSums.expSum_ne_zero_of_signChanges_eq_zero L hne hc hV t]
    simp [h]
  | succ m ih =>
    intro L hne hr hc hV
    obtain ⟨L₁, p, q, L₂, rfl, hpq⟩ :=
      ExpSums.exists_split_of_signChanges_ne_zero Prod.snd L (by omega)
    -- the rates before the cut are below `ρ`, the rates after it are above `ρ`
    obtain ⟨-, h2, h12⟩ := List.pairwise_append.1 hr
    obtain ⟨hp, h3⟩ := List.pairwise_cons.1 h2
    obtain ⟨hq, -⟩ := List.pairwise_cons.1 h3
    have hpq1 : p.1 < q.1 := hp q (by simp)
    obtain ⟨ρ, hpρ, hρq⟩ := exists_between hpq1
    have hlo : ∀ x ∈ L₁ ++ [p], x.1 < ρ := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact (h12 x hx p (by simp)).trans hpρ
      · rw [List.mem_singleton.1 hx]; exact hpρ
    have hhi : ∀ x ∈ q :: L₂, ρ < x.1 := by
      intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]; exact hρq
      · exact hρq.trans (hq x hx)
    have hmem : ∀ x ∈ L₁ ++ p :: q :: L₂, x ∈ L₁ ++ [p] ∨ x ∈ q :: L₂ := by
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      tauto
    have hρne : ∀ x ∈ L₁ ++ p :: q :: L₂, x.1 ≠ ρ := by
      intro x hx
      rcases hmem x hx with h | h
      · exact (hlo x h).ne
      · exact (hhi x h).ne'
    -- the new coefficients
    set G : ℝ × ℝ → ℝ := fun x => -(x.1 - ρ) * x.2 with hG
    set L' : List (ℝ × ℝ) := (L₁ ++ p :: q :: L₂).map fun x => (x.1 - ρ, x.2) with hL'
    set L'' : List (ℝ × ℝ) := L'.map fun x => (x.1, -x.1 * x.2) with hL''
    have hsnd : L''.map Prod.snd = (L₁ ++ p :: q :: L₂).map G := by
      rw [hL'', hL', List.map_map, List.map_map]
      rfl
    have hGG : ∀ x y : ℝ × ℝ, G x * G y = x.2 * y.2 * ((ρ - x.1) * (ρ - y.1)) := by
      intro x y
      simp only [hG]
      ring
    have hV'' : signChanges (L''.map Prod.snd) = m := by
      rw [hsnd, ExpSums.signChanges_map_append]
      rw [ExpSums.signChanges_map_append] at hV
      simp only [hpq, ↓reduceIte] at hV
      have e1 : signChanges ((L₁ ++ [p]).map G) = signChanges ((L₁ ++ [p]).map Prod.snd) := by
        apply ExpSums.signChanges_map_congr
        intro x hx y hy
        rw [hGG]
        exact ExpSums.mul_neg_iff_of_pos
          (mul_pos (sub_pos.2 (hlo x hx)) (sub_pos.2 (hlo y hy)))
      have e2 : signChanges ((q :: L₂).map G) = signChanges ((q :: L₂).map Prod.snd) := by
        apply ExpSums.signChanges_map_congr
        intro x hx y hy
        rw [hGG]
        exact ExpSums.mul_neg_iff_of_pos
          (mul_pos_of_neg_of_neg (sub_neg.2 (hhi x hx)) (sub_neg.2 (hhi y hy)))
      have e3 : ¬ G p * G q < 0 := by
        rw [hGG]
        exact not_lt.2 (mul_pos_of_neg_of_neg hpq
          (mul_neg_of_pos_of_neg (sub_pos.2 hpρ) (sub_neg.2 hρq))).le
      rw [e1, e2]
      simp only [e3, ↓reduceIte]
      omega
    have hne'' : L'' ≠ [] := by simp [hL'', hL']
    have hr'' : L''.Pairwise fun p q => p.1 < q.1 := by
      rw [hL'', hL', List.pairwise_map, List.pairwise_map]
      exact hr.imp fun h => sub_lt_sub_right h ρ
    have hc'' : ∀ x ∈ L'', x.2 ≠ 0 := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact mul_ne_zero (neg_ne_zero.2 (sub_ne_zero.2 (hρne y hy))) (hc y hy)
    have hih := ih L'' hne'' hr'' hc'' hV''
    have hrolle := encard_zeros_le_of_hasDerivAt (fun t => ExpSums.hasDerivAt_expSum L' t) hih
    have hset : {t | expSum (L₁ ++ p :: q :: L₂) t = 0} = {t | expSum L' t = 0} := by
      ext t
      show expSum (L₁ ++ p :: q :: L₂) t = 0 ↔ expSum L' t = 0
      rw [hL', ExpSums.expSum_shift, mul_eq_zero]
      simp [Real.exp_ne_zero]
    rw [hset]
    exact_mod_cast hrolle

/-- **Descartes' rule of signs for exponential sums.** Let `L` be a list of pairs `(r, c)` with
increasing rates `r` and coefficients `c ≠ 0`, with at least one pair. Then the number of real
zeros of `t ↦ ∑ c * exp (-r * t)` is not more than the number of places where two neighbouring
coefficients have opposite signs. (The bound is for `Set.encard`, so the set of zeros is
finite.) -/
theorem expSum_zeros_encard_le (L : List (ℝ × ℝ)) (hne : L ≠ [])
    (hr : L.Pairwise fun p q => p.1 < q.1) (hc : ∀ p ∈ L, p.2 ≠ 0) :
    {t | expSum L t = 0}.encard ≤ signChanges (L.map Prod.snd) :=
  expSum_zeros_aux _ L hne hr hc rfl

/-- The rule of signs: the set of zeros is finite. -/
theorem expSum_zeros_finite (L : List (ℝ × ℝ)) (hne : L ≠ [])
    (hr : L.Pairwise fun p q => p.1 < q.1) (hc : ∀ p ∈ L, p.2 ≠ 0) :
    {t | expSum L t = 0}.Finite :=
  Set.finite_of_encard_le_coe (expSum_zeros_encard_le L hne hr hc)

/-- The rule of signs, for `Set.ncard`. -/
theorem expSum_zeros_ncard_le (L : List (ℝ × ℝ)) (hne : L ≠ [])
    (hr : L.Pairwise fun p q => p.1 < q.1) (hc : ∀ p ∈ L, p.2 ≠ 0) :
    {t | expSum L t = 0}.ncard ≤ signChanges (L.map Prod.snd) :=
  (Set.encard_le_coe_iff_finite_ncard_le.1 (expSum_zeros_encard_le L hne hr hc)).2

/-! ### The crossings of the two pressures -/

namespace Crossings

/-- The sum of the two-map column: `S₂ t = exp (-t) + exp (-1001 t)`. -/
noncomputable def L2 : List (ℝ × ℝ) := [(1, 1), (1001, 1)]

/-- The sum of the three-map column: `S₃ t = exp (-2 t) + exp (-902 t) + exp (-1402 t)`. -/
noncomputable def L3 : List (ℝ × ℝ) := [(2, 1), (902, 1), (1402, 1)]

/-- The numerator of `D'`: `E = 5 S₃' S₂ - 8 S₂' S₃`. Signs `-, -, +, -, +, +`. -/
noncomputable def LE : List (ℝ × ℝ) :=
  [(3, -2), (903, -4502), (1003, 7998), (1403, -7002), (1903, 3498), (2403, 998)]

/-- `D t = 5 log S₃ t - 8 log S₂ t`; the two pressures agree exactly where `D` is zero. -/
noncomputable def D (t : ℝ) : ℝ := 5 * Real.log (expSum L3 t) - 8 * Real.log (expSum L2 t)

theorem expSum_L2_pos (t : ℝ) : 0 < expSum L2 t :=
  ExpSums.expSum_pos L2 (by simp [L2]) (by simp [L2]) t

theorem expSum_L3_pos (t : ℝ) : 0 < expSum L3 t :=
  ExpSums.expSum_pos L3 (by simp [L3]) (by simp [L3]) t

theorem psiTwo_eq (t : ℝ) : psiTwo t = -Real.log (expSum L2 t) / (9 / 10) := by
  simp [psiTwo, columnPressure, expSum, L2]

theorem psiThree_eq (t : ℝ) : psiThree t = -Real.log (expSum L3 t) / (36 / 25) := by
  simp [psiThree, columnPressure, expSum, L3]

theorem psiTwo_sub_psiThree (t : ℝ) : psiTwo t - psiThree t = 5 / 36 * D t := by
  rw [psiTwo_eq, psiThree_eq, D]
  ring

theorem psiTwo_eq_psiThree_iff (t : ℝ) : psiTwo t = psiThree t ↔ D t = 0 := by
  have h := psiTwo_sub_psiThree t
  constructor
  · intro e
    rw [e, sub_self] at h
    linarith
  · intro e
    rw [e, mul_zero] at h
    linarith

theorem exp_neg_nat_mul (n : ℕ) (t : ℝ) : Real.exp (-(n : ℝ) * t) = Real.exp (-t) ^ n := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- `E = 5 S₃' S₂ - 8 S₂' S₃`, where `S'` is the derivative of `S`. -/
theorem expSum_LE (t : ℝ) :
    expSum LE t = 5 * expSum (L3.map fun p => (p.1, -p.1 * p.2)) t * expSum L2 t -
      8 * expSum (L2.map fun p => (p.1, -p.1 * p.2)) t * expSum L3 t := by
  have h1 := exp_neg_nat_mul 1 t
  have h2 := exp_neg_nat_mul 2 t
  have h3 := exp_neg_nat_mul 3 t
  have h902 := exp_neg_nat_mul 902 t
  have h903 := exp_neg_nat_mul 903 t
  have h1001 := exp_neg_nat_mul 1001 t
  have h1003 := exp_neg_nat_mul 1003 t
  have h1402 := exp_neg_nat_mul 1402 t
  have h1403 := exp_neg_nat_mul 1403 t
  have h1903 := exp_neg_nat_mul 1903 t
  have h2403 := exp_neg_nat_mul 2403 t
  norm_num at h1 h2 h3 h902 h903 h1001 h1003 h1402 h1403 h1903 h2403
  simp [expSum, LE, L2, L3, h2, h3, h902, h903, h1001, h1003, h1402, h1403, h1903, h2403]
  ring

/-- The derivative of `D` is `E / (S₂ * S₃)`. -/
theorem hasDerivAt_D (t : ℝ) :
    HasDerivAt D (expSum LE t / (expSum L2 t * expSum L3 t)) t := by
  have p2 := expSum_L2_pos t
  have p3 := expSum_L3_pos t
  have h := (((ExpSums.hasDerivAt_expSum L3 t).log p3.ne').const_mul 5).sub
    (((ExpSums.hasDerivAt_expSum L2 t).log p2.ne').const_mul 8)
  refine h.congr_deriv ?_
  rw [eq_div_iff (mul_pos p2 p3).ne', expSum_LE]
  field_simp

theorem continuous_D : Continuous D :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_D t).continuousAt

/-- `E` has three changes of sign, so at most three zeros. -/
theorem expSum_LE_zeros : {t | expSum LE t = 0}.encard ≤ 3 := by
  have h := expSum_zeros_encard_le LE (by simp [LE]) (by simp [LE]; norm_num)
    (by simp [LE])
  have hV : signChanges (LE.map Prod.snd) = 3 := by
    norm_num [LE, signChanges]
  rw [hV] at h
  exact_mod_cast h

/-- `D` has at most four zeros. -/
theorem D_zeros : {t | D t = 0}.encard ≤ 4 := by
  have hE : {t | expSum LE t / (expSum L2 t * expSum L3 t) = 0}.encard ≤ ((3 : ℕ) : ℕ∞) := by
    have hset : {t | expSum LE t / (expSum L2 t * expSum L3 t) = 0} = {t | expSum LE t = 0} := by
      ext t
      simp [(expSum_L2_pos t).ne', (expSum_L3_pos t).ne']
    rw [hset]
    exact_mod_cast expSum_LE_zeros
  have h := encard_zeros_le_of_hasDerivAt hasDerivAt_D hE
  exact_mod_cast h

/-- A zero of `D` between two points where `D` has opposite signs. -/
theorem exists_zero_D {a b : ℝ} (hab : a < b)
    (h : (D a < 0 ∧ 0 < D b) ∨ (D b < 0 ∧ 0 < D a)) : ∃ c, a < c ∧ c < b ∧ D c = 0 := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hab.le continuous_D.continuousOn ⟨ha, hb⟩
    exact ⟨c, hc.1, hc.2, hc0⟩
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hab.le continuous_D.continuousOn ⟨hb, ha⟩
    exact ⟨c, hc.1, hc.2, hc0⟩

theorem D_neg_of_lt {t : ℝ} (h : psiTwo t < psiThree t) : D t < 0 := by
  have := psiTwo_sub_psiThree t
  linarith

theorem D_pos_of_lt {t : ℝ} (h : psiThree t < psiTwo t) : 0 < D t := by
  have := psiTwo_sub_psiThree t
  linarith

theorem crossings_eq : {t : ℝ | psiTwo t = psiThree t} = {t | D t = 0} := by
  ext t
  exact psiTwo_eq_psiThree_iff t

end Crossings

open Crossings in
/-- The two pressures agree at no more than four real points (bound for `Set.encard`). -/
theorem psiTwo_psiThree_crossings_encard_le : {t : ℝ | psiTwo t = psiThree t}.encard ≤ 4 := by
  rw [crossings_eq]
  exact D_zeros

/-- The set of real points where the two pressures agree is finite. -/
theorem psiTwo_psiThree_crossings_finite : {t : ℝ | psiTwo t = psiThree t}.Finite :=
  Set.finite_of_encard_le_coe (k := 4) (by exact_mod_cast psiTwo_psiThree_crossings_encard_le)

/-- The two pressures agree at no more than four real points. -/
theorem psiTwo_psiThree_crossings_le : {t : ℝ | psiTwo t = psiThree t}.ncard ≤ 4 :=
  (Set.encard_le_coe_iff_finite_ncard_le.1
    (by exact_mod_cast psiTwo_psiThree_crossings_encard_le)).2

open Crossings in
/-- The two pressures agree at exactly four points `t > 0`. With the bound above, these are all
the real points where they agree: there is no crossing at `t ≤ 0`. -/
theorem psiTwo_psiThree_crossings_pos :
    {t : ℝ | 0 < t ∧ psiTwo t = psiThree t}.ncard = 4 := by
  obtain ⟨t₀, t₁, t₂, t₃, t₄, h0, h01, h12, h23, h34, s0, s1, s2, s3, s4, -⟩ :=
    exists_four_changes
  obtain ⟨c₀, a0, b0, z0⟩ := exists_zero_D h01 (Or.inl ⟨D_neg_of_lt s0, D_pos_of_lt s1⟩)
  obtain ⟨c₁, a1, b1, z1⟩ := exists_zero_D h12 (Or.inr ⟨D_neg_of_lt s2, D_pos_of_lt s1⟩)
  obtain ⟨c₂, a2, b2, z2⟩ := exists_zero_D h23 (Or.inl ⟨D_neg_of_lt s2, D_pos_of_lt s3⟩)
  obtain ⟨c₃, a3, b3, z3⟩ := exists_zero_D h34 (Or.inr ⟨D_neg_of_lt s4, D_pos_of_lt s3⟩)
  have hsub : ({c₀, c₁, c₂, c₃} : Set ℝ) ⊆ {t | 0 < t ∧ psiTwo t = psiThree t} := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by linarith, (psiTwo_eq_psiThree_iff _).2 z0⟩
    · exact ⟨by linarith, (psiTwo_eq_psiThree_iff _).2 z1⟩
    · exact ⟨by linarith, (psiTwo_eq_psiThree_iff _).2 z2⟩
    · exact ⟨by linarith, (psiTwo_eq_psiThree_iff _).2 z3⟩
  have hfin : {t : ℝ | 0 < t ∧ psiTwo t = psiThree t}.Finite :=
    psiTwo_psiThree_crossings_finite.subset fun t ht => ht.2
  have n01 : c₀ ≠ c₁ := ne_of_lt (by linarith)
  have n02 : c₀ ≠ c₂ := ne_of_lt (by linarith)
  have n03 : c₀ ≠ c₃ := ne_of_lt (by linarith)
  have n12 : c₁ ≠ c₂ := ne_of_lt (by linarith)
  have n13 : c₁ ≠ c₃ := ne_of_lt (by linarith)
  have n23 : c₂ ≠ c₃ := ne_of_lt (by linarith)
  have h4 : ({c₀, c₁, c₂, c₃} : Set ℝ).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [n01, n02, n03]),
      Set.ncard_insert_of_notMem (by simp [n12, n13]), Set.ncard_pair n23]
  apply le_antisymm
  · exact (Set.ncard_le_ncard (fun t ht => ht.2) psiTwo_psiThree_crossings_finite).trans
      psiTwo_psiThree_crossings_le
  · rw [← h4]
    exact Set.ncard_le_ncard hsub hfin

end Fractals

#print axioms Fractals.encard_zeros_le_of_hasDerivAt
#print axioms Fractals.expSum_zeros_encard_le
#print axioms Fractals.expSum_zeros_finite
#print axioms Fractals.expSum_zeros_ncard_le
#print axioms Fractals.psiTwo_psiThree_crossings_finite
#print axioms Fractals.psiTwo_psiThree_crossings_le
#print axioms Fractals.psiTwo_psiThree_crossings_pos
