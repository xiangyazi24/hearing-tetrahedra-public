import HearingTetrahedra.BridgeReading.Expansion
import HearingTetrahedra.BridgeReading.LineLaw

/-!
# Moments of projected maxima

The exponential law of the squared projected maximum gives its first two moments.
Homogeneity extends them to every projection vector.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Every vector is its norm times a unit vector, in a nontrivial direction. -/
theorem exists_unit_smul {a : V} (h : a ≠ 0) : ∃ u : V, ‖u‖ = 1 ∧ a = ‖a‖ • u := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine ⟨‖a‖⁻¹ • a, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- The projected maximum on the zero vector vanishes. -/
theorem lineMax_zero (ω : BridgeSpace V) : lineMax (0 : V) ω = 0 := by
  have h := lineMax_smul (le_refl (0 : ℝ)) (0 : V) ω
  rwa [zero_smul, zero_mul] at h

variable [MeasurableSpace V] [BorelSpace V]

/-- The projected maximum has finite first and second moments. -/
theorem integrable_lineMax (a : V) :
    Integrable (lineMax a) (bridgeProb V) ∧
      Integrable (fun ω => lineMax a ω ^ 2) (bridgeProb V) := by
  rcases eq_or_ne a 0 with rfl | h0
  · have : lineMax (0 : V) = fun _ => 0 := funext lineMax_zero
    simp [this]
  obtain ⟨u, hu, ha⟩ := exists_unit_smul h0
  have h := integrable_moments_of_tail (P := bridgeProb V) (measurable_lineMax u)
    (lineMax_nonneg u) (C := 1) (c := 1) one_pos zero_le_one fun s hs => by
      rw [← ofReal_measureReal, measure_lineMax_gt hu hs, one_mul, one_mul]
  have he : lineMax a = fun ω => ‖a‖ * lineMax u ω := by
    funext ω
    rw [← lineMax_smul (norm_nonneg a), ← ha]
  rw [he]
  refine ⟨h.1.const_mul _, ?_⟩
  simp_rw [mul_pow]
  exact h.2.const_mul _

/-- The product of two projected maxima is integrable. -/
theorem integrable_lineMax_mul (a c : V) :
    Integrable (fun ω => lineMax a ω * lineMax c ω) (bridgeProb V) := by
  refine ((integrable_lineMax a).2.add (integrable_lineMax c).2).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (lineMax_nonneg a ω) (lineMax_nonneg c ω)), Pi.add_apply]
  nlinarith [sq_nonneg (lineMax a ω - lineMax c ω), sq_nonneg (lineMax a ω),
    sq_nonneg (lineMax c ω)]

/-- The mean projected maximum on a unit vector. -/
theorem integral_lineMax_unit {a : V} (ha : ‖a‖ = 1) :
    ∫ ω, lineMax a ω ∂bridgeProb V = √Real.pi / 2 := by
  rw [(integrable_lineMax a).1.integral_eq_integral_meas_lt
    (Eventually.of_forall (lineMax_nonneg a))]
  have h := integral_gaussian_Ioi 1
  rw [div_one] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  rw [measure_lineMax_gt ha hs'.le, neg_one_mul]

/-- The second moment of the projected maximum on a unit vector. -/
theorem integral_lineMax_sq_unit {a : V} (ha : ‖a‖ = 1) :
    ∫ ω, lineMax a ω ^ 2 ∂bridgeProb V = 1 := by
  rw [(integrable_lineMax a).2.integral_eq_integral_meas_lt
    (Eventually.of_forall fun ω => sq_nonneg _), ← integral_exp_neg_Ioi_zero]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  have hset : {ω | s < lineMax a ω ^ 2} = {ω | √s < lineMax a ω} := by
    ext ω
    refine ⟨fun h => ?_, fun h => Real.lt_sq_of_sqrt_lt h⟩
    have h1 := Real.sqrt_lt_sqrt hs'.le h
    rwa [Real.sqrt_sq (lineMax_nonneg a ω)] at h1
  rw [hset, measure_lineMax_gt ha (Real.sqrt_nonneg s), Real.sq_sqrt hs'.le]

/-- The mean projected maximum. -/
theorem integral_lineMax (a : V) :
    ∫ ω, lineMax a ω ∂bridgeProb V = ‖a‖ * (√Real.pi / 2) := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [lineMax_zero]
  obtain ⟨u, hu, ha⟩ := exists_unit_smul h0
  rw [← integral_lineMax_unit hu, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [← lineMax_smul (norm_nonneg a), ← ha]

/-- The second moment of the projected maximum. -/
theorem integral_lineMax_sq (a : V) :
    ∫ ω, lineMax a ω ^ 2 ∂bridgeProb V = ‖a‖ ^ 2 := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [lineMax_zero]
  obtain ⟨u, hu, ha⟩ := exists_unit_smul h0
  rw [← mul_one (‖a‖ ^ 2), ← integral_lineMax_sq_unit hu, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [← mul_pow, ← lineMax_smul (norm_nonneg a), ← ha]

end HearingTetrahedra.BridgeLaw
