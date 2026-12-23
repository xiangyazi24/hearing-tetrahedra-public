import HearingTetrahedra.FourContactZero.CircleRate

/-!
# Full contact and orthogonality of coincident labels

If every order of maximal radius has all its cumulative points on the sphere, then no linear loss occurs in
any direction from an optimal schedule.  Comparing two opposite displacements of a set of labels shows
that the directions of labels at the same optimal place are orthogonal.
-/

noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.FourContactZero

open BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every maximizer of the rate that starts at zero has orthogonal directions at coincident labels. -/
def OrthogonalContacts {n : ℕ} (a : Fin (n + 1) → V) (R : ℝ) : Prop :=
  ∀ τ : Fin n → ℝ, (∀ j, τ j ∈ Set.Ico (0 : ℝ) 1) → circleRate a (Fin.cons 0 τ) = R ^ 2 →
    ∀ i j : Fin (n + 1), i ≠ j →
      (Fin.cons 0 τ : Fin (n + 1) → ℝ) i = (Fin.cons 0 τ : Fin (n + 1) → ℝ) j → ⟪a i, a j⟫ = 0

section Differences

variable {I : Type*} [Fintype I]

/-- The interaction of the coincident labels in a displacement. -/
def coincidentSum (a : I → V) (τ u : I → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ j, if τ i = τ j then |u i - u j| * ⟪a i, a j⟫ else 0

/-- The rate depends only on the differences of the places. -/
theorem circleRate_add_const (a : I → V) (τ : I → ℝ) (r : ℝ) :
    circleRate a (fun i => τ i + r) = circleRate a τ := by
  simp only [circleRate, add_sub_add_right_eq_sub]

/-- **Second differences of the rate.**  Two opposite small displacements change the rate by the
quadratic form and the interaction of coincident labels. -/
theorem eventually_second_difference {a : I → V} (ha : ∑ i, a i = 0) (τ u : I → ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), circleRate a (fun i => τ i + r * u i) +
      circleRate a (fun i => τ i - r * u i) =
        2 * circleRate a τ - r * coincidentSum a τ u - 2 * (r ^ 2 * ‖∑ i, u i • a i‖ ^ 2) := by
  classical
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, τ i ≠ τ j → r * |u i - u j| ≤ |τ i - τ j| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : τ i = τ j
    · exact Eventually.of_forall fun r h' => absurd h h'
    · have h1 : Tendsto (fun r : ℝ => r * |u i - u j|) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Continuous fun r : ℝ => r * |u i - u j| := by fun_prop
        simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [h1.eventually_le_const (abs_pos.mpr (sub_ne_zero.mpr h))] with r h2 _
      exact h2
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have hterm (i j : I) : turn 1 (τ i + r * u i - (τ j + r * u j)) * ⟪a i, a j⟫ +
      turn 1 (τ i - r * u i - (τ j - r * u j)) * ⟪a i, a j⟫ = 2 * (turn 1 (τ i - τ j) * ⟪a i, a j⟫) +
        2 * (r * if τ i = τ j then |u i - u j| * ⟪a i, a j⟫ else 0) -
          2 * r ^ 2 * ((u i - u j) ^ 2 * ⟪a i, a j⟫) := by
    rw [show τ i + r * u i - (τ j + r * u j) = (τ i - τ j) + r * (u i - u j) by ring,
      show τ i - r * u i - (τ j - r * u j) = (τ i - τ j) - r * (u i - u j) by ring]
    simp only [turn, div_one]
    split_ifs with h
    · rw [h, sub_self, zero_add, zero_sub, abs_neg, abs_mul, abs_of_pos hr0, abs_zero]
      ring
    · have h1 := hr i j h
      have h2 : |r * (u i - u j)| ≤ |τ i - τ j| := by rwa [abs_mul, abs_of_pos hr0]
      have h3 := abs_le.mp h2
      have h4 : |(τ i - τ j) + r * (u i - u j)| + |(τ i - τ j) - r * (u i - u j)| =
          2 * |τ i - τ j| := by
        rcases le_total 0 (τ i - τ j) with h5 | h5
        · rw [abs_of_nonneg h5] at h3 ⊢
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          ring
        · rw [abs_of_nonpos h5] at h3 ⊢
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          ring
      linear_combination ⟪a i, a j⟫ * h4
  have h1 := sum_sq_sub_mul_inner ha u
  have h2 : circleRate a (fun i => τ i + r * u i) + circleRate a (fun i => τ i - r * u i) =
      -(1 / 2) * ∑ i, ∑ j, (2 * (turn 1 (τ i - τ j) * ⟪a i, a j⟫) +
        2 * (r * if τ i = τ j then |u i - u j| * ⟪a i, a j⟫ else 0) -
          2 * r ^ 2 * ((u i - u j) ^ 2 * ⟪a i, a j⟫)) := by
    rw [circleRate, circleRate, ← mul_add, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, hterm]
  rw [h2]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, circleRate, coincidentSum]
  ring

/-- Vanishing interactions for all sets of labels give orthogonality. -/
theorem inner_eq_zero_of_coincidentSum {a : I → V} {τ : I → ℝ}
    (h : ∀ S : I → Prop, ∀ [DecidablePred S], coincidentSum a τ (fun i => if S i then 1 else 0) = 0)
    {i j : I} (hij : i ≠ j) (hτ : τ i = τ j) : ⟪a i, a j⟫ = 0 := by
  classical
  have h1 := h fun l => l = i
  have h2 := h fun l => l = j
  have h3 := h fun l => l = i ∨ l = j
  have hterm (k l : I) : (if τ k = τ l then
        |(if k = i then (1 : ℝ) else 0) - if l = i then 1 else 0| * ⟪a k, a l⟫ else 0) +
      (if τ k = τ l then |(if k = j then (1 : ℝ) else 0) - if l = j then 1 else 0| * ⟪a k, a l⟫
        else 0) - (if τ k = τ l then |(if k = i ∨ k = j then (1 : ℝ) else 0) -
          if l = i ∨ l = j then 1 else 0| * ⟪a k, a l⟫ else 0) =
        (if k = i then if l = j then 2 * ⟪a i, a j⟫ else 0 else 0) +
          if k = j then if l = i then 2 * ⟪a i, a j⟫ else 0 else 0 := by
    by_cases hki : k = i
    · subst hki
      by_cases hlj : l = j
      · subst hlj
        simp [hij, hij.symm, hτ]
        ring
      · by_cases hlk : l = k
        · subst hlk
          simp [hij]
        · simp [hij, hlj, hlk]
    · by_cases hkj : k = j
      · subst hkj
        by_cases hli : l = i
        · subst hli
          simp [hij, hij.symm, hτ, real_inner_comm]
          ring
        · by_cases hlk : l = k
          · subst hlk
            simp [hij.symm]
          · simp [hij.symm, hli, hlk]
      · by_cases hli : l = i
        · subst hli
          simp [hki, hkj, hij]
        · by_cases hlj : l = j
          · subst hlj
            simp [hki, hkj, hij.symm]
          · simp [hki, hkj, hli, hlj]
  have h4 : coincidentSum a τ (fun l => if l = i then 1 else 0) +
      coincidentSum a τ (fun l => if l = j then 1 else 0) -
        coincidentSum a τ (fun l => if l = i ∨ l = j then 1 else 0) = 4 * ⟪a i, a j⟫ := by
    simp only [coincidentSum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const_zero]
    ring
  rw [h1, h2, h3] at h4
  linarith

end Differences

variable {n : ℕ} {a : Fin (n + 1) → V} [FiniteDimensional ℝ V]

/-- **No linear loss from an optimal schedule.**  If all orders of maximal radius have all their points on the
sphere, the rate along every admissible direction from a maximizer is a pure quadratic form. -/
theorem eventually_circleRate_eq (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) (hfull : ∀ σ, (B σ).radius = R → ∀ k, (B σ).slack k = 0)
    {τ v : Fin n → ℝ} (hτ : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, τ j + r * v j ∈ Set.Icc (0 : ℝ) 1)
    (hmax : circleRate a (Fin.cons 0 τ) = R ^ 2) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), circleRate a (Fin.cons 0 fun j => τ j + r * v j) =
      R ^ 2 - r ^ 2 * ‖∑ j, v j • a j.succ‖ ^ 2 := by
  have hsep : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, τ i < τ j → τ i + r * v i < τ j + r * v j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : τ i < τ j
    · have h1 : Continuous fun r : ℝ => τ j + r * v j - (τ i + r * v i) := by fun_prop
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simp only [zero_mul, add_zero] at h2
      filter_upwards [h2.eventually_const_lt (sub_pos.mpr h)] with r h3 _
      linarith
    · exact Eventually.of_forall fun r h' => absurd h' h
  filter_upwards [hv, hsep] with r h1 h2
  let σ := Tuple.sort fun j => τ j + r * v j
  have hσ : Monotone fun j => τ (σ j) + r * v (σ j) :=
    Tuple.monotone_sort fun j => τ j + r * v j
  have hσ' : Monotone fun j => τ (σ j) := fun i j hij => by
    by_contra h
    exact absurd (hσ hij) (not_le.mpr (h2 _ _ (not_le.mp h)))
  obtain ⟨h3, h4⟩ := eq_optimum_of_circleRate_eq ha hb (B σ) (hR σ) hσ' hτ hmax
  have h5 := circleRate_eq_of_ball ha (B σ) (τ := fun j => τ j + r * v j) hσ h1
  have h6 : ∑ j, (τ j + r * v j - optimum (B σ) j) • a j.succ = r • ∑ j, v j • a j.succ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h4, add_sub_cancel_left, mul_smul]
  rw [h5, h6, h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Finset.sum_eq_zero fun k _ => by rw [hfull σ h3 k, mul_zero], sub_zero]

/-- **Full contact gives orthogonality.**  If all orders of maximal radius have all their points on the sphere,
the directions of coincident labels of every maximizer are orthogonal. -/
theorem orthogonalContacts_of_full (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) (hfull : ∀ σ, (B σ).radius = R → ∀ k, (B σ).slack k = 0) :
    OrthogonalContacts a R := by
  classical
  intro τ hτ hmax i j hij heq
  -- sets of labels without the first label
  have key (S : Fin n → Prop) [DecidablePred S] : coincidentSum a (Fin.cons 0 τ)
      (Fin.cons 0 fun j => if S j then 1 else 0) = 0 := by
    let v : Fin n → ℝ := fun j => if S j then 1 else 0
    have hv0 (j) : 0 ≤ v j := by simp only [v]; split_ifs <;> norm_num
    have hv1 (j) : v j ≤ 1 := by simp only [v]; split_ifs <;> norm_num
    have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, r < 1 - τ j ∧ (τ j ≠ 0 → r < τ j) := by
      refine eventually_all.mpr fun j => ?_
      have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 - τ j :=
        eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (sub_pos.mpr (hτ j).2))
      by_cases h : τ j = 0
      · exact h1.mono fun r hr => ⟨hr, fun h' => absurd h h'⟩
      · have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < τ j :=
          eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_of_le_of_ne (hτ j).1 (Ne.symm h)))
        exact (h1.and h2).mono fun r hr => ⟨hr.1, fun _ => hr.2⟩
    have hrv {r : ℝ} (hr : 0 < r) (j) : 0 ≤ r * v j ∧ r * v j ≤ r :=
      ⟨mul_nonneg hr.le (hv0 j), mul_le_of_le_one_right hr.le (hv1 j)⟩
    -- the forward displacement
    have hplus := eventually_circleRate_eq ha hb B hR hfull (τ := τ) (v := v)
      (fun j => ⟨(hτ j).1, (hτ j).2.le⟩) (by
        filter_upwards [hpos, hlt] with r h1 h2 j
        have h3 := hrv h1 j
        exact ⟨by linarith [(hτ j).1], by linarith [(h2 j).1]⟩) hmax
    -- the backward displacement, with the places before zero moved to the end
    let τ' : Fin n → ℝ := fun j => if S j ∧ τ j = 0 then 1 else τ j
    have hτ' (j) : τ' j ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [τ']
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨(hτ j).1, (hτ j).2.le⟩
    have hback {r : ℝ} (hr : 0 < r) (hr' : ∀ j, r < 1 - τ j ∧ (τ j ≠ 0 → r < τ j)) (hr1 : r < 1) :
        (fun i => Int.fract ((Fin.cons 0 τ : Fin (n + 1) → ℝ) i +
          r * (1 - (Fin.cons 0 v : Fin (n + 1) → ℝ) i) + -r)) =
            Fin.cons 0 fun j => τ' j + r * (-v) j := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.cons_succ, Pi.neg_apply]
        rw [show τ j + r * (1 - v j) + -r = τ j - r * v j by ring]
        simp only [τ', v]
        by_cases hS : S j
        · by_cases h0 : τ j = 0
          · rw [if_pos hS, if_pos ⟨hS, h0⟩, h0, Int.fract_eq_iff]
            exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
          · rw [if_pos hS, if_neg fun h => h0 h.2, Int.fract_eq_iff]
            have h1 := (hr' j).2 h0
            exact ⟨by linarith, by linarith [(hτ j).2], 0, by push_cast; ring⟩
        · rw [if_neg hS, if_neg fun h => hS h.1, Int.fract_eq_iff]
          exact ⟨by linarith [(hτ j).1], by linarith [(hτ j).2], 0, by push_cast; ring⟩
    have hmax' : circleRate a (Fin.cons 0 τ') = R ^ 2 := by
      rw [← circleRate_fract a (τ := Fin.cons 0 τ') (fun i => ?_) 0]
      · rw [← hmax]
        congr 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp only [Fin.cons_succ, add_zero, τ']
          split_ifs with h
          · rw [h.2, Int.fract_one]
          · exact Int.fract_eq_self.mpr (hτ j)
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using hτ' j
    have hone : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
    have hminus := eventually_circleRate_eq ha hb B hR hfull (τ := τ') (v := -v) hτ' (by
      filter_upwards [hpos, hlt, hone] with r h1 h2 h3 j
      have h4 := hrv h1 j
      have h5 := (hτ' j).2
      rw [Pi.neg_apply, mul_neg]
      refine ⟨?_, by linarith⟩
      simp only [τ', v] at h4 ⊢
      by_cases h6 : S j
      · by_cases h7 : τ j = 0
        · rw [if_pos h6, if_pos ⟨h6, h7⟩]
          linarith
        · rw [if_pos h6, if_neg fun h => h7 h.2]
          linarith [(h2 j).2 h7]
      · rw [if_neg h6, if_neg fun h => h6 h.1]
        linarith [(hτ j).1]) hmax'
    have hsum : ∑ j, (-v) j • a j.succ = -∑ j, v j • a j.succ := by
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    have hsum' : ∑ i, (Fin.cons 0 v : Fin (n + 1) → ℝ) i • a i = ∑ j, v j • a j.succ := by
      rw [Fin.sum_univ_succ]
      simp
    obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := (hpos.and (hlt.and (hone.and (hplus.and (hminus.and
      (eventually_second_difference ha (Fin.cons 0 τ) (Fin.cons 0 v))))))).exists
    have h7 : (fun i => (Fin.cons 0 τ : Fin (n + 1) → ℝ) i +
        r * (Fin.cons 0 v : Fin (n + 1) → ℝ) i) = Fin.cons 0 fun j => τ j + r * v j := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have h8 : circleRate a (fun i => (Fin.cons 0 τ : Fin (n + 1) → ℝ) i -
        r * (Fin.cons 0 v : Fin (n + 1) → ℝ) i) = circleRate a (Fin.cons 0 fun j => τ' j + r * (-v) j) := by
      rw [← hback h1 h2 h3, circleRate_fract a (fun i => ?_), ← circleRate_add_const a _ r]
      · congr 1
        funext i
        ring
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp [h1.le, h3.le]
        · have h9 := hrv h1 j
          simp only [Fin.cons_succ]
          exact ⟨by linarith [(hτ j).1], by linarith [(h2 j).1]⟩
    rw [h7, h8, h4, h5, hmax, hsum, norm_neg, hsum'] at h6
    have h9 : r * coincidentSum a (Fin.cons 0 τ) (Fin.cons 0 v) = 0 := by linarith
    exact (mul_eq_zero.mp h9).resolve_left h1.ne'
  refine inner_eq_zero_of_coincidentSum (τ := Fin.cons 0 τ) (fun S _ => ?_) hij heq
  by_cases h0 : S 0
  · refine Eq.trans ?_ (key fun j => ¬S j.succ)
    simp only [coincidentSum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 2
    have h1 (k : Fin (n + 1)) : (if S k then (1 : ℝ) else 0) =
        1 - (Fin.cons 0 (fun j => if ¬S j.succ then 1 else 0) : Fin (n + 1) → ℝ) k := by
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [h0]
      · by_cases h : S j.succ <;> simp [h]
    rw [h1, h1, sub_sub_sub_cancel_left, abs_sub_comm]
  · refine Eq.trans ?_ (key fun j => S j.succ)
    congr 1
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [h0]
    · simp

end HearingTetrahedra.FourContactZero
