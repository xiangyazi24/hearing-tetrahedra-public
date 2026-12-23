import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! # Scalar Gaussian transform of the retarded sine kernel

The heat time is for the generator Δ, not Δ/2. The spectral identity
uses positive frequencies, as appropriate for the bounded Dirichlet
problem. The auxiliary uniqueness lemma is for the *damped*, pushed
forward, positive scalar measures (use the two Jordan parts for a real
signed measure), not an assertion about evaluating a distribution at a point.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace HearingTetrahedra.Wave.WedgeKernel

private def phaseGaussian (b q x : ℝ) : ℂ :=
  Complex.exp (((q*x : ℝ) : ℂ) * Complex.I) * (Real.exp (-b*x^2) : ℝ)

private theorem phaseGaussian_integrable {b : ℝ} (hb : 0 < b) (q : ℝ) :
    Integrable (phaseGaussian b q) := by
  refine (integrable_exp_neg_mul_sq hb).mono' (by unfold phaseGaussian; fun_prop) ?_
  filter_upwards with x
  unfold phaseGaussian
  rw [norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_zero, zero_mul, sub_zero]
  norm_num

private theorem phaseGaussian_real (b q x : ℝ) :
    (phaseGaussian b q x).re = Real.cos (q*x) * Real.exp (-b*x^2) := by
  unfold phaseGaussian
  rw [Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]

private theorem integral_phaseGaussian {b : ℝ} (hb : 0 < b) (q : ℝ) :
    (∫ x : ℝ, phaseGaussian b q x) =
      ((Real.pi : ℂ) / b) ^ (1/2 : ℂ) * (Real.exp (-q^2/(4*b)) : ℝ) := by
  have h := fourierIntegral_gaussian (b := (b : ℂ))
    (by simpa only [Complex.ofReal_re] using hb) (q : ℂ)
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with x
    unfold phaseGaussian
    push_cast
    congr 2 ; ring
  · push_cast ; ring

/-- Real Gaussian cosine transform with arbitrary positive precision. -/
theorem gaussianCosineIntegral {b : ℝ} (hb : 0 < b) (q : ℝ) :
    (∫ x : ℝ, Real.cos (q*x) * Real.exp (-b*x^2)) =
      Real.sqrt (Real.pi/b) * Real.exp (-q^2/(4*b)) := by
  have hsqrt : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / b) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  calc
    _ = ∫ x : ℝ, (phaseGaussian b q x).re := by
      simp only [phaseGaussian_real]
    _ = (∫ x : ℝ, phaseGaussian b q x).re :=
      integral_re (phaseGaussian_integrable hb q)
    _ = _ := by
      rw [integral_phaseGaussian hb q, hsqrt]
      norm_cast

/-- Differentiating the real cosine transform gives the first sine moment.
The equality also holds at zero frequency without division by frequency. -/
theorem gaussianSineFirstMoment {b : ℝ} (hb : 0 < b) (q : ℝ) :
    (∫ x in Ioi (0:ℝ), x * Real.sin (q*x) * Real.exp (-b*x^2)) =
      (q/(4*b)) * Real.sqrt (Real.pi/b) * Real.exp (-q^2/(4*b)) := by
  let F := fun (r x : ℝ) => Real.cos (r*x) * Real.exp (-b*x^2)
  let D := fun (r x : ℝ) => -(x * Real.sin (r*x) * Real.exp (-b*x^2))
  have hF : Integrable (F q) := by
    refine (integrable_exp_neg_mul_sq hb).mono' (by dsimp [F]; fun_prop) ?_
    filter_upwards with x
    dsimp [F]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    simp only [neg_mul]
    have he : -(b * x ^ 2) = -b * x ^ 2 := by ring
    rw [he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (q*x))
      (Real.exp_pos (-b*x^2)).le
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun x : ℝ => ‖x * Real.exp (-b*x^2)‖)
    (μ := volume) (x₀ := q) (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun r => by dsimp [F]; fun_prop) hF
    (by dsimp [D]; fun_prop)
    (ae_of_all _ fun x r _ => by
      dsimp [D]
      simp only [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
      have he : -(b * x ^ 2) = -b * x ^ 2 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (r*x)) (abs_nonneg x)))
        (Real.exp_pos (-b*x^2)).le)
    (integrable_mul_exp_neg_mul_sq hb).norm
    (ae_of_all _ fun x r _ => by
      dsimp [F, D]
      apply (((hasDerivAt_id r).mul_const x).cos.mul_const (Real.exp (-b*x^2))).congr_deriv
      simp only [id_eq]
      ring)
  have hg : (fun r : ℝ => ∫ x, F r x) =
      fun r => Real.sqrt (Real.pi/b) * Real.exp (-r^2/(4*b)) :=
    funext (gaussianCosineIntegral hb)
  have hd := hD.2
  rw [hg] at hd
  have hd' : HasDerivAt (fun r : ℝ => Real.sqrt (Real.pi/b) * Real.exp (-r^2/(4*b)))
      (Real.sqrt (Real.pi/b) * (Real.exp (-q^2/(4*b)) * (-(2*q)/(4*b)))) q := by
    apply (((((hasDerivAt_id q).pow 2).neg.div_const (4*b)).exp).const_mul
      (Real.sqrt (Real.pi/b))).congr_deriv
    simp only [id_eq]
    congr 2
    all_goals field_simp [hb.ne'] ; ring
  let g := fun x : ℝ => x * Real.sin (q*x) * Real.exp (-b*x^2)
  have hev (x : ℝ) : g |x| = g x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · simp [g, abs_of_neg hx, mul_neg]
  have hhalf : (∫ x : ℝ, g x) = 2 * ∫ x in Ioi (0:ℝ), g x := by
    simpa only [hev] using (integral_comp_abs (f := g))
  have he := hd.unique hd'
  change (∫ x : ℝ, -(g x)) = _ at he
  rw [integral_neg, hhalf] at he
  change (∫ x in Ioi (0:ℝ), g x) = _
  linear_combination -he / 2

end HearingTetrahedra.Wave.WedgeKernel
