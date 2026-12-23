import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The free heat kernel as a Gaussian density

On a finite-dimensional real inner product space the kernel
`(4 π s)^(-d/2) exp (-|x|² / (4 s))` is a probability density.  This file
records its total mass, its characteristic function, its exponential tilt and
the completion of squares used for closed loops with a common drift.
-/

noncomputable section

open GaussianFourier MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The free heat kernel at time `s`, for the generator given by the Laplacian. -/
def gaussKernel (s : ℝ) (x : V) : ℝ :=
  (4 * Real.pi * s) ^ (-(finrank ℝ V : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * s))

/-- The heat kernel as an extended nonnegative density. -/
def gaussDensity (s : ℝ) (x : V) : ℝ≥0∞ := ENNReal.ofReal (gaussKernel s x)

/-- The kernel is nonnegative at positive times. -/
theorem gaussKernel_nonneg {s : ℝ} (hs : 0 < s) (x : V) : 0 ≤ gaussKernel s x := by
  unfold gaussKernel
  positivity

/-- The kernel is continuous in space. -/
theorem continuous_gaussKernel (s : ℝ) : Continuous (gaussKernel (V := V) s) := by
  unfold gaussKernel
  fun_prop

/-- A time-dependent power factor and its inverse cancel. -/
theorem factor_mul_factor {s : ℝ} (hs : 0 < s) (d : ℝ) :
    (4 * Real.pi * s) ^ (d / 2) * (4 * Real.pi * s) ^ (-d / 2) = 1 := by
  rw [← Real.rpow_add (by positivity)]
  ring_nf
  exact Real.rpow_zero _

/-- An exponential tilt of the kernel is a translate of the kernel. -/
theorem gaussKernel_mul_exp {s : ℝ} (hs : 0 < s) (a x : V) :
    gaussKernel s x * Real.exp ⟪a, x⟫ =
      gaussKernel s (x - (2 * s) • a) * Real.exp (s * ‖a‖ ^ 2) := by
  unfold gaussKernel
  rw [mul_assoc _ (Real.exp _) (Real.exp _), mul_assoc _ (Real.exp _) (Real.exp _),
    ← Real.exp_add, ← Real.exp_add, norm_sub_sq_real, norm_smul,
    real_inner_smul_right, real_inner_comm a x, Real.norm_of_nonneg (by positivity)]
  congr 2
  field_simp
  ring

/-- Completion of squares for increments of a closed loop with a common drift. -/
theorem prod_gaussKernel_drift {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : 0 < s) (u : Fin n → V)
    (hu : ∑ i, u i = 0) (q : V) :
    ∏ i, gaussKernel s (u i + (n : ℝ)⁻¹ • q) =
      (∏ i, gaussKernel s (u i)) * Real.exp (-‖q‖ ^ 2 / (4 * (n * s))) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsum : ∑ i, ‖u i + (n : ℝ)⁻¹ • q‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 + (n : ℝ)⁻¹ * ‖q‖ ^ 2 := by
    simp_rw [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hu]
    rw [inner_zero_left, norm_smul, mul_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  unfold gaussKernel
  simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  simp_rw [← Finset.sum_div, Finset.sum_neg_distrib, hsum]
  field_simp
  ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] in
/-- The density is measurable. -/
@[fun_prop]
theorem measurable_gaussDensity (s : ℝ) : Measurable (gaussDensity (V := V) s) :=
  (continuous_gaussKernel s).measurable.ennreal_ofReal

/-- The Gaussian integral with the normalization of the heat kernel at time `s`. -/
theorem lintegral_exp_sq {s : ℝ} (hs : 0 < s) :
    ∫⁻ x : V, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / (4 * s))) =
      ENNReal.ofReal ((4 * Real.pi * s) ^ ((finrank ℝ V : ℝ) / 2)) := by
  have hb : 0 < 1 / (4 * s) := by positivity
  have he (x : V) : -‖x‖ ^ 2 / (4 * s) = -(1 / (4 * s)) * ‖x‖ ^ 2 := by ring
  have hi := integral_rexp_neg_mul_sq_norm (V := V) hb
  have hp : Real.pi / (1 / (4 * s)) = 4 * Real.pi * s := by
    field_simp
  rw [hp] at hi
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal, hi]
  · refine not_imp_comm.mp integral_undef ?_
    rw [hi]
    positivity
  · exact Filter.Eventually.of_forall fun x => (Real.exp_pos _).le

/-- The heat kernel has total mass one. -/
theorem lintegral_gaussDensity {s : ℝ} (hs : 0 < s) :
    ∫⁻ x : V, gaussDensity s x = 1 := by
  have h0 : 0 ≤ (4 * Real.pi * s) ^ (-(finrank ℝ V : ℝ) / 2) := by positivity
  simp_rw [gaussDensity, gaussKernel, ENNReal.ofReal_mul h0]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_sq hs, ← ENNReal.ofReal_mul h0,
    mul_comm, factor_mul_factor hs, ENNReal.ofReal_one]

/-- The centered Gaussian law with covariance `2 s` times the identity. -/
def gaussMeasure (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (s : ℝ) : Measure V :=
  volume.withDensity (gaussDensity s)

/-- The Gaussian law at a positive time is a probability law. -/
theorem isProbabilityMeasure_gaussMeasure {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (gaussMeasure V s) :=
  ⟨by rw [gaussMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_gaussDensity hs]⟩

/-- The characteristic function of the heat kernel. -/
theorem charFun_gaussMeasure {s : ℝ} (hs : 0 < s) (x : V) :
    charFun (gaussMeasure V s) x = Complex.exp (-(s * ‖x‖ ^ 2 : ℝ)) := by
  have hb : 0 < ((1 / (4 * s) : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have hi := integral_cexp_neg_mul_sq_norm_add (V := V) hb Complex.I x
  have hp : (Real.pi : ℂ) / ((1 / (4 * s) : ℝ) : ℂ) = ((4 * Real.pi * s : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hpow : ((4 * Real.pi * s : ℝ) : ℂ) ^ ((finrank ℝ V : ℂ) / 2) =
      (((4 * Real.pi * s) ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [hp, hpow] at hi
  rw [charFun_apply, gaussMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussDensity s) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he (v : V) : (gaussDensity s v).toReal • Complex.exp (⟪v, x⟫ * Complex.I) =
      (((4 * Real.pi * s) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((1 / (4 * s) : ℝ) : ℂ) * ‖v‖ ^ 2 + Complex.I * ⟪x, v⟫) := by
    rw [gaussDensity, ENNReal.toReal_ofReal (gaussKernel_nonneg hs v), gaussKernel,
      Complex.real_smul, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add,
      real_inner_comm x v]
    congr 2
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul, hi, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (_ ^ (-_ / 2)),
    factor_mul_factor hs, Complex.ofReal_one, one_mul, Complex.I_sq]
  congr 1
  push_cast
  field_simp

end HearingTetrahedra.BridgeLaw
