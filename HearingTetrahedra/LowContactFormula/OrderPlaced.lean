import HearingTetrahedra.LowContactFormula.BlockTerm
import HearingTetrahedra.LowContactFormula.OrderCompanion

/-!
# The companion of an order in terms of placed moments

The slack weights and the phases of the short gaps are exactly the exponential of the
exponent of the places.  The companion of an order is therefore a plain sum of placed
moments over its configurations.
-/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The labels behind a gap have the negative displacement direction as their sum. -/
theorem sum_behind (ha : ∑ i, a i = 0) (k l : Fin (n + 1)) :
    ∑ i, (if l ∈ cutSet k (rank σ i) then a i else 0) = -cutDirection a σ k l := by
  have h2 (i : Fin (n + 1)) : (if l ∈ cutSet k (rank σ i) then a i else 0) =
      (if rank σ i ≤ (k : ℕ) then a i else 0) - (if rank σ i ≤ (l : ℕ) then a i else 0) +
        (if (k : ℕ) < l then a i else 0) := by
    simp only [mem_cutSet]
    split_ifs <;> first | omega | simp
  simp only [h2]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← orderPoint_eq_sum_rank,
    ← orderPoint_eq_sum_rank, cutDirection]
  split_ifs
  · rw [ha]
    abel
  · simp

/-- The smaller of two places is the sum of the common gaps. -/
theorem min_place (k : Fin (n + 1)) (K : ℕ) (g : Fin (n + 1) → ℕ) (i j : Fin (n + 1)) :
    min (place σ k K g i : ℝ) (place σ k K g j) = K + ∑ l, (g l : ℝ) *
      ((if l ∈ cutSet k (rank σ i) then 1 else 0) * if l ∈ cutSet k (rank σ j) then 1 else 0) := by
  have h1 (s : ℕ) : ∑ l, (g l : ℝ) * (if l ∈ cutSet k s then 1 else 0) =
      ((∑ l ∈ cutSet k s, g l : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [place, place, ← Nat.cast_min, Nat.add_min_add_left, Nat.cast_add]
  congr 1
  rcases cutSet_subset_or k (rank σ i) (rank σ j) with h | h
  · rw [min_eq_left (Finset.sum_le_sum_of_subset h), ← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ cutSet k (rank σ i)
    · rw [if_pos hl, if_pos (h hl), one_mul]
    · rw [if_neg hl, zero_mul]
  · rw [min_eq_right (Finset.sum_le_sum_of_subset h), ← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ cutSet k (rank σ j)
    · rw [if_pos hl, if_pos (h hl), one_mul]
    · rw [if_neg hl, mul_zero, mul_zero, mul_zero]

omit [FiniteDimensional ℝ V] in
/-- **The exponent of a configuration.** -/
theorem placeExponent_place (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {k : Fin (n + 1)}
    (hk : 0 < B.weight k) (K : ℕ) (g : Fin (n + 1) → ℕ) (ξ : V) :
    placeExponent a (cutDrift B k + ξ) (place σ k K g) =
      -∑ l, g l * B.slack l - 2 * ∑ l, g l * ⟪cutDirection a σ k l, ξ⟫ := by
  -- the linear part
  have h1 : ∑ i, 2 * (place σ k K g i : ℝ) * ⟪cutDrift B k + ξ, a i⟫ =
      -2 * ∑ l, (g l : ℝ) * ⟪cutDrift B k + ξ, cutDirection a σ k l⟫ := by
    have h := congrArg (fun x => ⟪cutDrift B k + ξ, x⟫) (sum_place_smul ha σ k K g)
    simp only [inner_neg_right, inner_sum, real_inner_smul_right] at h
    rw [neg_mul, ← mul_neg, ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the quadratic part
  have h2 : ∑ i, ∑ j, min (place σ k K g i : ℝ) (place σ k K g j) * ⟪a i, a j⟫ =
      ∑ l, (g l : ℝ) * ‖cutDirection a σ k l‖ ^ 2 := by
    have h3 (l : Fin (n + 1)) : ‖cutDirection a σ k l‖ ^ 2 = ∑ i, ∑ j,
        ((if l ∈ cutSet k (rank σ i) then 1 else 0) *
          if l ∈ cutSet k (rank σ j) then 1 else 0) * ⟪a i, a j⟫ := by
      rw [← norm_neg, ← sum_behind ha, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have h4 : ∑ i, ∑ j, (K : ℝ) * ⟪a i, a j⟫ = 0 := by
      have h5 : ∑ i, ∑ j, (K : ℝ) * ⟪a i, a j⟫ = K * ⟪∑ i, a i, ∑ j, a j⟫ := by
        rw [sum_inner, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [inner_sum, Finset.mul_sum]
      rw [h5, ha, inner_zero_left, mul_zero]
    simp only [min_place, add_mul, Finset.sum_add_distrib, h4, zero_add, h3, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  -- the slack
  have h3 : cutDrift B k = B.center - orderPoint a σ k := by
    rw [cutDrift, EnclosingBall.center]
    simp only [cutDirection, smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, B.weight_sum, one_smul]
  have h4 (l : Fin (n + 1)) : ‖cutDirection a σ k l‖ ^ 2 -
      2 * ⟪cutDrift B k, cutDirection a σ k l⟫ = -B.slack l := by
    have h5 := B.slack_eq_zero hk
    have h6 : orderPoint a σ l - B.center = cutDirection a σ k l - cutDrift B k := by
      rw [h3, cutDirection]
      abel
    have h7 : ‖orderPoint a σ k - B.center‖ = ‖cutDrift B k‖ := by rw [h3, norm_sub_rev]
    rw [EnclosingBall.slack] at h5 ⊢
    rw [h7] at h5
    rw [h6, norm_sub_sq_real, real_inner_comm]
    linarith
  rw [placeExponent, h1, h2]
  simp only [inner_add_left, mul_add, Finset.sum_add_distrib, real_inner_comm ξ]
  have h5 : ∑ l, (g l : ℝ) * B.slack l = -(∑ l, (g l : ℝ) * ‖cutDirection a σ k l‖ ^ 2 -
      2 * ∑ l, (g l : ℝ) * ⟪cutDrift B k, cutDirection a σ k l⟫) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    linear_combination (g l : ℝ) * h4 l
  rw [h5]
  ring

/-- **The companion of an order is a sum of placed moments**, on displacements orthogonal to the
free directions. -/
theorem orderCompanion_eq (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {k : Fin (n + 1)}
    (hk : 0 < B.weight k) (G : ℕ → Finset (Fin (n + 1) → ℕ)) (m : ℕ) {ξ : V}
    (hξ : ∀ l, 0 < B.weight l → ⟪cutDirection a σ k l, ξ⟫ = 0) :
    orderCompanion B k G m ξ = ∑ c ∈ G m,
      (placedMoment (m ^ 2) a (cutDrift B k + ξ) (configPlaces σ k m c)).toReal := by
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : ⟪configShift B k c, ξ⟫ = ∑ l, (c l : ℝ) * ⟪cutDirection a σ k l, ξ⟫ := by
    rw [configShift, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rw [real_inner_smul_left]
    · rw [inner_zero_left, hξ l (B.weight_pos h), mul_zero]
  rw [companionTerm, recordMean_eq_toReal, placedMoment, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, configPlaces, placeExponent_place ha B hk,
    ← mul_assoc, ← Real.exp_add, h1]
  congr 2

end HearingTetrahedra.LowContactFormula
