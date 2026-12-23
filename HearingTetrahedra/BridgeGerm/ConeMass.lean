import HearingTetrahedra.BridgeGerm.OrderDensity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian masses of cones of displacements

The integral of the limiting density of an order is the full Gaussian integral of the quadratic form
of the directions times the Gaussian mass of the cone of admissible displacements.  The full
integral is given by a determinant, and the mass of the cone is positive.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

variable {n : ℕ}

/-- The Gaussian integral of the standard quadratic form in finitely many variables. -/
theorem lintegral_exp_neg_sum_sq :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-∑ i, x i ^ 2)) = ENNReal.ofReal (√Real.pi ^ n) := by
  have h1 : Integrable fun x : Fin n → ℝ => ∏ i, Real.exp (-(1 : ℝ) * x i ^ 2) :=
    Integrable.fintype_prod (f := fun _ s => Real.exp (-(1 : ℝ) * s ^ 2))
      fun _ => integrable_exp_neg_mul_sq one_pos
  have h2 (x : Fin n → ℝ) : Real.exp (-∑ i, x i ^ 2) = ∏ i, Real.exp (-(1 : ℝ) * x i ^ 2) := by
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    simp only [neg_mul, one_mul]
  simp_rw [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal h1
    (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  congr 1
  have h3 := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
    fun _ (s : ℝ) => Real.exp (-(1 : ℝ) * s ^ 2)
  refine h3.trans ?_
  simp only [integral_gaussian, div_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The Gaussian integral of the quadratic form given by a square matrix of directions. -/
theorem lintegral_exp_neg_directions {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : (Matrix.of fun i j => b j i).det ≠ 0) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (-‖∑ j, z j • b j‖ ^ 2)) =
      ENNReal.ofReal (|(Matrix.of fun i j => b j i).det|⁻¹ * √Real.pi ^ n) := by
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => b j i
  let f : (Fin n → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-∑ i, x i ^ 2))
  have hf : Measurable f := by fun_prop
  have h1 (z : Fin n → ℝ) : ENNReal.ofReal (Real.exp (-‖∑ j, z j • b j‖ ^ 2)) =
      f (Matrix.toLin' M z) := by
    simp only [f]
    congr 3
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    congr 1
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [h1]
  rw [← lintegral_map hf (LinearMap.continuous_on_pi _).measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hb, lintegral_smul_measure, smul_eq_mul]
  simp only [f]
  rw [lintegral_exp_neg_sum_sq, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- The Gaussian weight of a displacement. -/
def directionWeight (a : Fin (n + 1) → V) (z : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-directionForm a z))

/-- The Gaussian weight is measurable. -/
theorem measurable_directionWeight (a : Fin (n + 1) → V) : Measurable (directionWeight a) := by
  have := (continuous_directionForm a).measurable
  unfold directionWeight
  fun_prop

/-- The fraction of the Gaussian weight carried by the admissible displacements of an order. -/
def coneMass (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) : ℝ≥0∞ :=
  (∫⁻ z in gapCone B, directionWeight a z) / ∫⁻ z, directionWeight a z

/-- The cone of admissible displacements is measurable. -/
theorem measurableSet_gapCone (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) :
    MeasurableSet (gapCone B) := by
  have h : gapCone B = ⋂ k, ⋂ _ : B.weight k = 0, {z | 0 ≤ gapMap σ k z} := by
    ext z
    simp only [gapCone, Set.mem_iInter]
    rfl
  rw [h]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (LinearMap.continuous_of_finiteDimensional _).measurable

/-- The mass of a cone is at most one. -/
theorem coneMass_le_one (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) :
    coneMass B ≤ 1 := ENNReal.div_le_of_le_mul (by
  rw [one_mul]
  exact setLIntegral_le_lintegral _ _)

/-- The full weight is positive. -/
theorem lintegral_directionWeight_ne_zero (a : Fin (n + 1) → V) :
    ∫⁻ z, directionWeight a z ≠ 0 := by
  rw [Ne, lintegral_eq_zero_iff (measurable_directionWeight a)]
  intro h
  have h1 : (volume : Measure (Fin n → ℝ)) Set.univ = 0 := by
    refine measure_mono_null (fun z _ => ?_) h
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  exact (NeZero.ne (volume : Measure (Fin n → ℝ))) (Measure.measure_univ_eq_zero.mp h1)

/-- The cone of admissible displacements has positive mass. -/
theorem coneMass_pos (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (hfin : ∫⁻ z, directionWeight a z ≠ ⊤) : 0 < coneMass B := by
  let U : Set (Fin n → ℝ) := ⋂ k, {z | B.weight k = 0 → 0 < gapMap σ k z}
  have hU : IsOpen U := by
    refine isOpen_iInter_of_finite fun k => ?_
    by_cases hk : B.weight k = 0
    · simp only [hk, true_implies]
      exact isOpen_lt continuous_const (LinearMap.continuous_of_finiteDimensional _)
    · simp [hk]
  have hne : U.Nonempty := by
    let w : Fin (n + 1) → ℝ := fun k => 1 / (n + 1) - B.weight k
    have hw : ∑ k, w k = 0 := by
      simp only [w, Finset.sum_sub_distrib, B.weight_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
      ring
    refine ⟨positions w σ, Set.mem_iInter.mpr fun k hk => ?_⟩
    change 0 < orderGap 0 (positions w σ) σ k
    rw [orderGap_positions w σ hw]
    simp only [w, hk, sub_zero]
    positivity
  have hsub : U ⊆ gapCone B := fun z hz k hk => (Set.mem_iInter.mp hz k hk).le
  have hpos : 0 < ∫⁻ z in gapCone B, directionWeight a z := by
    refine lt_of_lt_of_le ?_ (lintegral_mono_set hsub)
    rw [setLIntegral_pos_iff (measurable_directionWeight a)]
    have h1 : Function.support (directionWeight a) ∩ U = U := by
      refine Set.inter_eq_right.mpr fun z _ => ?_
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [h1]
    exact hU.measure_pos _ hne
  exact ENNReal.div_pos hpos.ne' hfin

/-- The integral of the limiting density of an order. -/
theorem lintegral_orderDensity (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (R : ℝ)
    (hfin : ∫⁻ z, directionWeight a z ≠ ⊤) [Decidable (HasFullContact B R)] :
    ∫⁻ z, orderDensity B R z = (∏ i, ENNReal.ofReal (‖a i‖ ^ 2)) *
      (∫⁻ z, directionWeight a z) * if HasFullContact B R then coneMass B else 0 := by
  classical
  by_cases h : HasFullContact B R
  · rw [if_pos h, coneMass, mul_assoc, ENNReal.mul_div_cancel
      (lintegral_directionWeight_ne_zero a) hfin,
      ← lintegral_const_mul _ (measurable_directionWeight a),
      ← lintegral_indicator (measurableSet_gapCone B)]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ gapCone B
    · rw [orderDensity, if_pos ⟨h, hz⟩, Set.indicator_of_mem hz, directionWeight]
    · rw [orderDensity, if_neg fun h' => hz h'.2, Set.indicator_of_notMem hz]
  · rw [if_neg h, mul_zero]
    have h1 (z : Fin n → ℝ) : orderDensity B R z = 0 := by
      rw [orderDensity, if_neg fun h' => h h'.1]
    simp [h1]

end HearingTetrahedra.BridgeGerm
