import HearingTetrahedra.Wave.WedgeFrontKernel.ContourRotation
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Rotation of a half line under a cutoff

For a function that is holomorphic near the origin and a cutoff in the radial variable, the
integrals along the positive real and the positive imaginary axis differ by an integral that
only contains the derivative of the cutoff. No parity of the function is used.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

variable {E : ℂ → ℂ} {η : ℝ}

/-- The points of a rotated half line near the origin. -/
theorem ray_mem_ball (θ : ℝ) {t : ℝ} (ht : |t| < η) : ray θ * t ∈ Metric.ball (0 : ℂ) η := by
  rw [mem_ball_zero_iff, norm_mul, norm_ray, one_mul, Complex.norm_real]
  exact ht

/-- The rotated values of a holomorphic function are continuous. -/
theorem continuousOn_rotated (hE : DifferentiableOn ℂ E (Metric.ball 0 η)) :
    ContinuousOn (fun z : ℝ × ℝ => E (ray z.1 * (z.2 : ℂ))) {z | |z.2| < η} := by
  have h1 : Continuous fun z : ℝ × ℝ => ray z.1 * (z.2 : ℂ) :=
    (contDiff_ray.continuous.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp continuous_snd)
  exact hE.continuousOn.comp h1.continuousOn fun z hz => ray_mem_ball z.1 hz

variable {χ : ℝ → ℂ} {a : ℝ}

/-- Integration by parts along a rotated half line, for a primitive that vanishes at the
origin. -/
theorem integral_ray_primitive (hE : DifferentiableOn ℂ E (Metric.ball 0 η)) {G : ℂ → ℂ}
    (hG0 : G 0 = 0) (hG : ∀ z ∈ Metric.ball 0 η, HasDerivAt G (E z) z) (hχ : ContDiff ℝ ∞ χ)
    (ha : 0 < a) (haη : a < η) (h0 : χ a = 0) (θ : ℝ) :
    ∫ t in (0 : ℝ)..a, χ t * (ray θ * E (ray θ * t)) =
      -∫ t in (0 : ℝ)..a, deriv χ t * G (ray θ * t) := by
  have hmem (t : ℝ) (ht : t ∈ uIcc 0 a) : |t| < η := by
    rw [uIcc_of_le ha.le] at ht
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans_lt haη
  have hd (t : ℝ) (ht : t ∈ uIcc 0 a) :
      HasDerivAt (fun t : ℝ => G (ray θ * t)) (ray θ * E (ray θ * t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => ray θ * (t : ℂ)) (ray θ * 1) t :=
      ((hasDerivAt_id t).ofReal_comp).const_mul _
    have h2 := HasDerivAt.comp t (hG _ (ray_mem_ball θ (hmem t ht))) h1
    refine h2.congr_deriv ?_
    ring
  have hc : ContinuousOn (fun t : ℝ => ray θ * E (ray θ * t)) (uIcc 0 a) :=
    continuousOn_const.mul ((continuousOn_rotated hE).comp
      (continuous_const.prodMk continuous_id).continuousOn hmem)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := χ) (u' := deriv χ)
    (fun t _ => (hχ.differentiable (by simp) t).hasDerivAt) hd
    ((hχ.continuous_deriv (by simp)).intervalIntegrable _ _) hc.intervalIntegrable
  rw [h, h0, Complex.ofReal_zero, mul_zero, hG0]
  ring

/-- The rotation of a half line from the real to the imaginary axis. -/
theorem rotate_half_line (hE : DifferentiableOn ℂ E (Metric.ball 0 η)) (hχ : ContDiff ℝ ∞ χ)
    (ha : 0 < a) (haη : a < η) (h0 : χ a = 0) :
    (∫ t in (0 : ℝ)..a, χ t * (Complex.I * E (Complex.I * t))) -
        ∫ t in (0 : ℝ)..a, χ t * E t =
      -(Complex.I * ∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ t in (0 : ℝ)..a,
        deriv χ t * ((t : ℂ) * (ray θ * E (ray θ * t)))) := by
  have hπ : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  obtain ⟨G, hG0, hG⟩ := hE.isExactOn_ball.with_val_at 0 0
  have h1 := integral_ray_primitive hE hG0 hG hχ ha haη h0 (Real.pi / 2)
  have h2 := integral_ray_primitive hE hG0 hG hχ ha haη h0 0
  have r1 : ray (Real.pi / 2) = Complex.I := by
    rw [ray]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have r0 : ray 0 = 1 := by simp [ray]
  have hmem (t : ℝ) (ht : t ∈ uIcc 0 a) : |t| < η := by
    rw [uIcc_of_le ha.le] at ht
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans_lt haη
  have hχ' : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hr : Continuous fun z : ℝ × ℝ => ray z.1 := contDiff_ray.continuous.comp continuous_fst
  have hcont : ContinuousOn (fun z : ℝ × ℝ => deriv χ z.2 *
      ((z.2 : ℂ) * (ray z.1 * E (ray z.1 * z.2)))) {z | |z.2| < η} :=
    (hχ'.comp continuous_snd).continuousOn.mul
      ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul
        (hr.continuousOn.mul (continuousOn_rotated hE)))
  -- The derivative of the primitive in the angle.
  have hangle (t : ℝ) (ht : t ∈ uIcc 0 a) : G (ray (Real.pi / 2) * t) - G (ray 0 * t) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Complex.I * ((t : ℂ) * (ray θ * E (ray θ * t))) := by
    have hd (θ : ℝ) : HasDerivAt (fun θ : ℝ => G (ray θ * t))
        (Complex.I * ((t : ℂ) * (ray θ * E (ray θ * t)))) θ := by
      have h3 : HasDerivAt (fun θ : ℝ => ray θ * (t : ℂ)) (ray θ * Complex.I * t) θ :=
        (hasDerivAt_ray θ).mul_const _
      refine (HasDerivAt.comp θ (hG _ (ray_mem_ball θ (hmem t ht))) h3).congr_deriv ?_
      ring
    have hc : Continuous fun θ : ℝ => Complex.I * ((t : ℂ) * (ray θ * E (ray θ * t))) := by
      have h3 : Continuous fun θ : ℝ => E (ray θ * t) := by
        have h4 := (continuousOn_rotated hE).comp
          (f := fun θ : ℝ => (θ, t)) (s := univ)
          (continuous_id.prodMk continuous_const).continuousOn fun θ _ => hmem t ht
        exact continuousOn_univ.mp h4
      exact continuous_const.mul (continuous_const.mul (contDiff_ray.continuous.mul h3))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (hc.intervalIntegrable _ _)).symm
  have hint : Integrable
      (fun z : ℝ × ℝ => deriv χ z.2 * ((z.2 : ℂ) * (ray z.1 * E (ray z.1 * z.2))))
      ((volume.restrict (Ioc 0 (Real.pi / 2))).prod (volume.restrict (Ioc 0 a))) := by
    have h3 : IntegrableOn (fun z : ℝ × ℝ => deriv χ z.2 *
        ((z.2 : ℂ) * (ray z.1 * E (ray z.1 * z.2)))) (Icc 0 (Real.pi / 2) ×ˢ Icc 0 a) := by
      refine (hcont.mono fun z hz => ?_).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact hmem z.2 (by rw [uIcc_of_le ha.le]; exact hz.2)
    have h4 := h3.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h4
  have hswap := integral_integral_swap (f := fun θ t : ℝ => deriv χ t *
    ((t : ℂ) * (ray θ * E (ray θ * t)))) hint
  have hGc (θ : ℝ) : ContinuousOn (fun t : ℝ => deriv χ t * G (ray θ * t)) (uIcc 0 a) := by
    have h3 : ContinuousOn G (Metric.ball 0 η) := fun z hz =>
      (hG z hz).continuousAt.continuousWithinAt
    have h4 : Continuous fun t : ℝ => ray θ * (t : ℂ) :=
      continuous_const.mul Complex.continuous_ofReal
    exact hχ'.continuousOn.mul (h3.comp h4.continuousOn fun t ht => ray_mem_ball θ (hmem t ht))
  have h5 : (∫ t in (0 : ℝ)..a, χ t * (Complex.I * E (Complex.I * t))) -
      ∫ t in (0 : ℝ)..a, χ t * E t = -∫ t in (0 : ℝ)..a, deriv χ t *
        (G (ray (Real.pi / 2) * t) - G (ray 0 * t)) := by
    simp only [r0, one_mul] at h2
    rw [r1] at h1
    rw [h1, h2]
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (hGc _).intervalIntegrable (hGc _).intervalIntegrable, r1, r0]
    simp only [one_mul]
    ring
  rw [h5, neg_inj, intervalIntegral.integral_of_le hπ]
  simp only [intervalIntegral.integral_of_le ha.le]
  rw [hswap, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [hangle t (by rw [uIcc_of_le ha.le]; exact Ioc_subset_Icc_self ht),
    intervalIntegral.integral_of_le hπ, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  beta_reduce
  ring

end HearingTetrahedra.Wave.WedgeFrontPole
