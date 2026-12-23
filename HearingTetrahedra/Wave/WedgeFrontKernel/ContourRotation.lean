import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Rotation of a contour under a cutoff

For a holomorphic function near the origin and a cutoff in the radial variable, the integrals
along the real and the imaginary axis differ by an integral that only contains the derivative of
the cutoff.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The unit vector of angle `θ`. -/
def ray (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

/-- The unit vector has modulus one. -/
theorem norm_ray (θ : ℝ) : ‖ray θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- The unit vector depends smoothly on its angle. -/
theorem contDiff_ray : ContDiff ℝ ∞ ray := by
  unfold ray
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

/-- The derivative of the unit vector in the angle. -/
theorem hasDerivAt_ray (θ : ℝ) : HasDerivAt ray (ray θ * Complex.I) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) (1 * Complex.I) θ :=
    ((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I
  have h2 : HasDerivAt ray (Complex.exp (θ * Complex.I) * (1 * Complex.I)) θ := h1.cexp
  rwa [one_mul] at h2

/-- The derivative along the ray of the radial variable times the function. -/
def rayDivergence (E : ℂ → ℂ) (θ t : ℝ) : ℂ :=
  ray θ * E (ray θ * t) + ray θ * ((ray θ * t) * deriv E (ray θ * t))

variable {E : ℂ → ℂ} {η : ℝ}

/-- The derivative in the radial variable. -/
theorem hasDerivAt_radial (hE : DifferentiableOn ℂ E (Metric.ball 0 η)) (θ : ℝ) {t : ℝ}
    (ht : |t| < η) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * (ray θ * E (ray θ * t))) (rayDivergence E θ t) t := by
  have hw : ray θ * t ∈ Metric.ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff, norm_mul, norm_ray, one_mul, Complex.norm_real]
    exact ht
  have h1 : HasDerivAt E (deriv E (ray θ * t)) (ray θ * t) :=
    (hE.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => ray θ * (t : ℂ)) (ray θ * 1) t := h0.const_mul _
  have h3 : HasDerivAt (fun t : ℝ => E (ray θ * t)) (deriv E (ray θ * t) * (ray θ * 1)) t :=
    HasDerivAt.comp t h1 h2
  refine (h0.mul (h3.const_mul (ray θ))).congr_deriv ?_
  unfold rayDivergence
  ring

/-- The derivative in the angle. -/
theorem hasDerivAt_angle (hE : DifferentiableOn ℂ E (Metric.ball 0 η)) (θ : ℝ) {t : ℝ}
    (ht : |t| < η) :
    HasDerivAt (fun θ : ℝ => ray θ * E (ray θ * t)) (Complex.I * rayDivergence E θ t) θ := by
  have hw : ray θ * t ∈ Metric.ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff, norm_mul, norm_ray, one_mul, Complex.norm_real]
    exact ht
  have h1 : HasDerivAt E (deriv E (ray θ * t)) (ray θ * t) :=
    (hE.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
  have h2 : HasDerivAt (fun θ : ℝ => ray θ * (t : ℂ)) (ray θ * Complex.I * t) θ :=
    (hasDerivAt_ray θ).mul_const _
  have h3 : HasDerivAt (fun θ : ℝ => E (ray θ * t))
      (deriv E (ray θ * t) * (ray θ * Complex.I * t)) θ :=
    HasDerivAt.comp θ h1 h2
  refine ((hasDerivAt_ray θ).mul h3).congr_deriv ?_
  unfold rayDivergence
  ring

variable {χ : ℝ → ℂ}

/-- A function with a cutoff is continuous if it is continuous near the cutoff. -/
theorem continuous_cutoff_mul (hχ : Continuous χ) (hs : tsupport χ ⊆ Ioo (-η) η)
    {B : ℝ × ℝ → ℂ} (hB : ∀ z : ℝ × ℝ, |z.2| < η → ContinuousAt B z) :
    Continuous fun z : ℝ × ℝ => χ z.2 * B z := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.2 ∈ tsupport χ
  · exact (hχ.continuousAt.comp continuousAt_snd).mul (hB z (abs_lt.mpr (hs hz)))
  · have h0 : (fun z : ℝ × ℝ => χ z.2 * B z) =ᶠ[𝓝 z] fun _ => 0 := by
      have h1 := continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)
      filter_upwards [h1] with y hy
      rw [hy]
      simp
    exact continuousAt_const.congr h0.symm

/-- The rotation of the contour from the real to the imaginary axis. -/
theorem rotate_contour (hE : DifferentiableOn ℂ E (Metric.ball 0 η)) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioo (-η) η) :
    (∫ t : ℝ, χ t * (Complex.I * E (Complex.I * t))) - ∫ t : ℝ, χ t * E t =
      -(Complex.I * ∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ t : ℝ,
        deriv χ t * ((t : ℂ) * (ray θ * E (ray θ * t)))) := by
  have hπ : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hball (θ : ℝ) {t : ℝ} (ht : |t| < η) : ray θ * t ∈ Metric.ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff, norm_mul, norm_ray, one_mul, Complex.norm_real]
    exact ht
  have hw : Continuous fun z : ℝ × ℝ => ray z.1 * (z.2 : ℂ) :=
    (contDiff_ray.continuous.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp continuous_snd)
  have hr : Continuous fun z : ℝ × ℝ => ray z.1 := contDiff_ray.continuous.comp continuous_fst
  have hEc (z : ℝ × ℝ) (hz : |z.2| < η) :
      ContinuousAt (fun z : ℝ × ℝ => E (ray z.1 * (z.2 : ℂ))) z :=
    ContinuousAt.comp (f := fun z : ℝ × ℝ => ray z.1 * (z.2 : ℂ))
      (hE.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hball z.1 hz))) hw.continuousAt
  have hEd (z : ℝ × ℝ) (hz : |z.2| < η) :
      ContinuousAt (fun z : ℝ × ℝ => deriv E (ray z.1 * (z.2 : ℂ))) z :=
    ContinuousAt.comp (f := fun z : ℝ × ℝ => ray z.1 * (z.2 : ℂ))
      ((hE.deriv Metric.isOpen_ball).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (hball z.1 hz))) hw.continuousAt
  have hD : Continuous fun z : ℝ × ℝ => χ z.2 * rayDivergence E z.1 z.2 := by
    refine continuous_cutoff_mul (B := fun z => rayDivergence E z.1 z.2) hχ.continuous hs
      fun z hz => ?_
    unfold rayDivergence
    exact (hr.continuousAt.mul (hEc z hz)).add
      (hr.continuousAt.mul (hw.continuousAt.mul (hEd z hz)))
  have hzero (t : ℝ) (ht : ¬|t| < η) : χ t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => ht (abs_lt.mpr (hs h))
  have hint : Integrable (fun z : ℝ × ℝ => χ z.2 * rayDivergence E z.1 z.2)
      ((volume.restrict (Ioc 0 (Real.pi / 2))).prod volume) := by
    have h1 : IntegrableOn (fun z : ℝ × ℝ => χ z.2 * rayDivergence E z.1 z.2)
        (Icc 0 (Real.pi / 2) ×ˢ tsupport χ) :=
      hD.continuousOn.integrableOn_compact (isCompact_Icc.prod hc.isCompact)
    have h2 : IntegrableOn (fun z : ℝ × ℝ => χ z.2 * rayDivergence E z.1 z.2)
        (Icc 0 (Real.pi / 2) ×ˢ univ) := by
      refine h1.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ) ?_
      intro z hz
      have h3 : z.2 ∉ tsupport χ := fun h => hz.2 ⟨hz.1.1, h⟩
      rw [image_eq_zero_of_notMem_tsupport h3, zero_mul]
    have h3 := h2.mono_set (prod_mono Ioc_subset_Icc_self (subset_refl (univ : Set ℝ)))
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h3
  have hinner (t : ℝ) : ∫ θ in Ioc 0 (Real.pi / 2), χ t * rayDivergence E θ t =
      -Complex.I * (χ t * (Complex.I * E (Complex.I * t)) - χ t * E t) := by
    by_cases ht : |t| < η
    · have hcont : Continuous fun θ : ℝ => χ t * rayDivergence E θ t :=
        hD.comp (continuous_id.prodMk continuous_const)
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi / 2)
        (f := fun θ : ℝ => -Complex.I * (χ t * (ray θ * E (ray θ * t))))
        (f' := fun θ => χ t * rayDivergence E θ t) (fun θ _ => by
          refine (((hasDerivAt_angle hE θ ht).const_mul (χ t)).const_mul _).congr_deriv ?_
          linear_combination -(χ t * rayDivergence E θ t) * Complex.I_sq)
        (hcont.intervalIntegrable _ _)
      rw [intervalIntegral.integral_of_le hπ] at h1
      have h2 : ray (Real.pi / 2) = Complex.I := by
        rw [ray]
        push_cast
        exact Complex.exp_pi_div_two_mul_I
      have h3 : ray 0 = 1 := by simp [ray]
      rw [h1, h2, h3]
      simp only [one_mul]
      ring
    · simp [hzero t ht]
  have houter (θ : ℝ) : ∫ t : ℝ, χ t * rayDivergence E θ t =
      -∫ t : ℝ, deriv χ t * ((t : ℂ) * (ray θ * E (ray θ * t))) := by
    have hχd (t : ℝ) : HasDerivAt χ (deriv χ t) t :=
      (hχ.differentiable (by simp) t).hasDerivAt
    have hχc : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
    have hds : tsupport (deriv χ) ⊆ tsupport χ := tsupport_deriv_subset
    have c1 : Continuous fun t : ℝ => χ t * rayDivergence E θ t :=
      hD.comp (continuous_const.prodMk continuous_id)
    have hB (z : ℝ × ℝ) (hz : |z.2| < η) :
        ContinuousAt (fun z : ℝ × ℝ => (z.2 : ℂ) * (ray z.1 * E (ray z.1 * z.2))) z :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt.mul
        (hr.continuousAt.mul (hEc z hz))
    have c2 : Continuous fun t : ℝ => deriv χ t * ((t : ℂ) * (ray θ * E (ray θ * t))) :=
      (continuous_cutoff_mul hχc (hds.trans hs) hB).comp (continuous_const.prodMk continuous_id)
    have c3 : Continuous fun t : ℝ => χ t * ((t : ℂ) * (ray θ * E (ray θ * t))) :=
      (continuous_cutoff_mul hχ.continuous hs hB).comp (continuous_const.prodMk continuous_id)
    have i1 := c1.integrable_of_hasCompactSupport (μ := volume) hc.mul_right
    have i2 := c2.integrable_of_hasCompactSupport (μ := volume) hc.deriv.mul_right
    have i3 := c3.integrable_of_hasCompactSupport (μ := volume) hc.mul_right
    have hder (t : ℝ) : HasDerivAt (fun t : ℝ => χ t * ((t : ℂ) * (ray θ * E (ray θ * t))))
        (deriv χ t * ((t : ℂ) * (ray θ * E (ray θ * t))) + χ t * rayDivergence E θ t) t := by
      by_cases ht : t ∈ tsupport χ
      · exact (hχd t).mul (hasDerivAt_radial hE θ (abs_lt.mpr (hs ht)))
      · have h1 := notMem_tsupport_iff_eventuallyEq.mp ht
        have h2 : (fun t : ℝ => χ t * ((t : ℂ) * (ray θ * E (ray θ * t)))) =ᶠ[𝓝 t]
            fun _ => 0 := by
          filter_upwards [h1] with y hy
          rw [hy]
          simp
        rw [h1.deriv_eq, h1.self_of_nhds]
        simpa using (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h2
    have h := integral_eq_zero_of_hasDerivAt_of_integrable hder (i2.add i1) i3
    rw [integral_add i2 i1] at h
    exact eq_neg_of_add_eq_zero_right h
  have hswap := integral_integral_swap (f := fun θ t => χ t * rayDivergence E θ t) hint
  simp only [houter, hinner] at hswap
  have i4 : Integrable fun t : ℝ => χ t * (Complex.I * E (Complex.I * t)) := by
    have h1 : Continuous fun t : ℝ => χ t * (Complex.I * E (Complex.I * t)) := by
      have h2 := (continuous_cutoff_mul (B := fun z => ray z.1 * E (ray z.1 * z.2))
        hχ.continuous hs fun z hz => hr.continuousAt.mul (hEc z hz)).comp
          (continuous_const (y := Real.pi / 2) |>.prodMk continuous_id)
      have h3 : ray (Real.pi / 2) = Complex.I := by
        rw [ray]
        push_cast
        exact Complex.exp_pi_div_two_mul_I
      simpa only [Function.comp_def, h3, id] using h2
    exact h1.integrable_of_hasCompactSupport hc.mul_right
  have i5 : Integrable fun t : ℝ => χ t * E t := by
    have h1 : Continuous fun t : ℝ => χ t * E t := by
      have h2 := (continuous_cutoff_mul (B := fun z => ray z.1 * E (ray z.1 * z.2))
        hχ.continuous hs fun z hz => hr.continuousAt.mul (hEc z hz)).comp
          (continuous_const (y := (0 : ℝ)) |>.prodMk continuous_id)
      have h3 : ray 0 = 1 := by simp [ray]
      simpa only [Function.comp_def, h3, id, one_mul] using h2
    exact h1.integrable_of_hasCompactSupport hc.mul_right
  rw [integral_const_mul, integral_sub i4 i5, integral_neg] at hswap
  rw [intervalIntegral.integral_of_le hπ]
  linear_combination -Complex.I * hswap + ((∫ t : ℝ, χ t * (Complex.I * E (Complex.I * t))) -
    ∫ t : ℝ, χ t * E t) * Complex.I_sq

end HearingTetrahedra.Wave.WedgeFrontKernel
