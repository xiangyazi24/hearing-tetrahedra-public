import HearingTetrahedra.Wave.RowEvaluation.PoleEndChart

/-!
# Bounds for the principal value across the hyperplane of the pole

The principal value of a function with compact support is bounded by the geometric mean of a
bound for the function and a bound for its difference quotient. A function that is smaller than
every power of the frequency, with a difference quotient of polynomial growth, has a principal
value that is smaller than every power of the frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The reflection preserves the norm. -/
theorem norm_crossFlip (x : Plane × ℝ) : ‖crossFlip x‖ = ‖x‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [crossFlip, norm_stretch_neg_one norm_crossUnit]

/-- The reflection is continuous. -/
theorem continuous_crossFlip : Continuous crossFlip := by
  unfold crossFlip stretch
  fun_prop

/-- The coordinates are bounded by the norm. -/
theorem abs_coord_le (x : Plane × ℝ) (i : Fin 2) : |x.1 i| ≤ ‖x‖ :=
  (PiLp.norm_apply_le x.1 i).trans (norm_fst_le x)

/-- The distance of a point from its reflection. -/
theorem norm_sub_crossFlip (x : Plane × ℝ) : ‖x - crossFlip x‖ = 2 * |x.1 0| := by
  have h1 : x - crossFlip x = ((2 * x.1 0) • crossUnit, 0) := by
    refine Prod.ext ?_ (sub_self _)
    change x.1 - stretch crossUnit (-1) x.1 = _
    rw [stretch, inner_crossUnit]
    module
  rw [h1, Prod.norm_def]
  simp [norm_smul, norm_crossUnit]

/-- The quotient is measurable for a continuous function. -/
theorem measurable_crossQuotient {F : Plane × ℝ → ℂ} (hF : Continuous F) :
    Measurable (crossQuotient F) := by
  have h1 : Continuous fun x : Plane × ℝ => (2 * ((x.1 0 : ℝ) : ℂ)) := by fun_prop
  exact (hF.sub (hF.comp continuous_crossFlip)).measurable.div h1.measurable

/-- The hyperplane of the pole is a null set of the chart. -/
theorem ae_coord_ne_zero : ∀ᵐ x : Plane × ℝ, x.1 0 ≠ 0 := by
  have h1 : MeasurePreserving (Prod.swap : ℝ × Plane → Plane × ℝ) := Measure.measurePreserving_swap
  have h2 := ae_inner_ne_zero (volume : Measure ℝ) norm_crossUnit
  rw [← h1.map_eq]
  refine (ae_map_iff measurable_swap.aemeasurable ?_).mpr ?_
  · exact (isClosed_eq (by fun_prop : Continuous fun x : Plane × ℝ => x.1 0)
      continuous_const).measurableSet.compl
  · filter_upwards [h2] with z hz
    rwa [inner_crossUnit] at hz

/-- The quotient of a function with support in a ball has support in the ball. -/
theorem crossQuotient_eq_zero {F : Plane × ℝ → ℂ} {R : ℝ} (hs : ∀ x, R < ‖x‖ → F x = 0)
    {x : Plane × ℝ} (hx : R < ‖x‖) : crossQuotient F x = 0 := by
  rw [crossQuotient, hs x hx, hs _ (by rwa [norm_crossFlip]), sub_zero, zero_div]

/-- A bounded quotient of a function with compact support is integrable. -/
theorem integrable_crossQuotient {F : Plane × ℝ → ℂ} (hF : Continuous F) {R Λ : ℝ}
    (hs : ∀ x, R < ‖x‖ → F x = 0) (hL : ∀ x : Plane × ℝ, x.1 0 ≠ 0 → ‖crossQuotient F x‖ ≤ Λ) :
    Integrable (crossQuotient F) := by
  have h1 : IntegrableOn (crossQuotient F) (Metric.closedBall 0 R) :=
    Measure.integrableOn_of_bounded (M := Λ) (isCompact_closedBall _ _).measure_lt_top.ne
      (measurable_crossQuotient hF).aestronglyMeasurable
        ((ae_restrict_of_ae ae_coord_ne_zero).mono fun x hx => hL x hx)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp h1
  by_contra h
  exact hx (crossQuotient_eq_zero hs (not_le.mp (mt mem_closedBall_zero_iff.mpr h)))

/-- The inverse square root of the modulus of the first coordinate, on a cube. -/
private def rootWeight (R : ℝ) (x : Plane × ℝ) : ℝ :=
  (Icc (-R) R).indicator (fun t : ℝ => |t| ^ (-(1 / 2) : ℝ)) (x.1 0) *
    (Icc (-R) R).indicator 1 (x.1 1) * (Icc (-R) R).indicator 1 x.2

/-- The weight is integrable. -/
private theorem integrable_rootWeight (R : ℝ) : Integrable (rootWeight R) := by
  have h1 : Integrable ((Icc (-R) R).indicator fun t : ℝ => |t| ^ (-(1 / 2) : ℝ)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    rcases lt_or_ge R 0 with hR | hR
    · rw [Icc_eq_empty (by linarith)]
      exact integrableOn_empty
    · have h2 := (intervalIntegral.intervalIntegrable_cpow' (a := -R) (b := R)
        (r := ((-(1 / 2) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; norm_num)).norm
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at h2
      refine h2.congr (ae_of_all _ fun t => ?_)
      simp only [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]
  have h2 : Integrable ((Icc (-R) R).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have h3 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h4 := (volume_preserving_finTwoArrow ℝ).comp h3
  have h5 := h4.prod (MeasurePreserving.id (volume : Measure ℝ))
  exact h5.integrable_comp_of_integrable ((h1.mul_prod h2).mul_prod h2)

/-- **The principal value of a small function.** -/
theorem exists_cross_error (R : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ F : Plane × ℝ → ℂ, ∀ ε Λ : ℝ, 0 ≤ ε →
    0 ≤ Λ → (∀ x, ‖F x‖ ≤ ε) → (∀ x : Plane × ℝ, x.1 0 ≠ 0 → ‖crossQuotient F x‖ ≤ Λ) →
      (∀ x, R < ‖x‖ → F x = 0) → ‖∫ x, crossQuotient F x‖ ≤ B * √(ε * Λ) := by
  refine ⟨∫ x, rootWeight R x, integral_nonneg fun x => ?_, fun F ε Λ hε hΛ hb hL hs => ?_⟩
  · refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact indicator_nonneg (fun t _ => by positivity) _
    · exact indicator_nonneg (fun t _ => zero_le_one) _
    · exact indicator_nonneg (fun t _ => zero_le_one) _
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_rootWeight R).mul_const _) ?_
  filter_upwards [ae_coord_ne_zero] with x hx
  rcases lt_or_ge R ‖x‖ with h | h
  · rw [crossQuotient_eq_zero hs h, norm_zero]
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (Real.sqrt_nonneg _)
    · exact indicator_nonneg (fun t _ => by positivity) _
    · exact indicator_nonneg (fun t _ => zero_le_one) _
    · exact indicator_nonneg (fun t _ => zero_le_one) _
  have h0 : x.1 0 ∈ Icc (-R) R := abs_le.mp ((abs_coord_le x 0).trans h)
  have h1 : x.1 1 ∈ Icc (-R) R := abs_le.mp ((abs_coord_le x 1).trans h)
  have h2 : x.2 ∈ Icc (-R) R := abs_le.mp ((norm_snd_le x).trans h)
  have ht : 0 < |x.1 0| := abs_pos.mpr hx
  rw [rootWeight, indicator_of_mem h0, indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply,
    Pi.one_apply, mul_one, mul_one]
  have h3 : ‖crossQuotient F x‖ ≤ ε * |x.1 0|⁻¹ := by
    rw [crossQuotient, norm_div, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    refine (norm_sub_le _ _).trans ((add_le_add (hb _) (hb _)).trans_eq ?_)
    field_simp
    ring
  have h4 : |x.1 0| ^ (-(1 / 2) : ℝ) = √(|x.1 0|⁻¹) := by
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  rw [h4, ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  refine (mul_le_mul h3 (hL x hx) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end HearingTetrahedra.Wave.RowEvaluation
