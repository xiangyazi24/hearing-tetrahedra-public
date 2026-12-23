import HearingTetrahedra.Wave.HalfSeries
import HearingTetrahedra.Dirichlet.MinMax.Eigenvalues
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue

/-! # Scalar Fourier windows at positive energy

Frequency is measured in angular units: `k = 1 / h`. Multiplication by
`k ^ N` on the left records a gain of `h ^ N`. The signed sine quotient is
extended *before* taking absolute values. No sign choice for a square root
of a complex number is involved.
-/

noncomputable section
open Set MeasureTheory
open scoped Topology FourierTransform SchwartzMap ContDiff

namespace HearingTetrahedra.Wave.ForbiddenArc

/-- A finite family of weighted time-domain derivative integrals. This
works for every compactly supported smooth test via its Schwartz lift. -/
def fourierDerivativeBound (η : 𝓢(ℝ, ℂ)) (j p : ℕ) : ℝ :=
  (2 * Real.pi)^j * (2*(j:ℝ)+2)^p *
    ∑ z ∈ Finset.range (j+1) ×ˢ Finset.range (p+1),
      ∫ t : ℝ, ‖t‖^z.1 * ‖iteratedFDeriv ℝ z.2 (η : ℝ → ℂ) t‖

/-- Fourier testing with a *uniform* constant, expressed as its finite
integral seminorm rather than a constant depending arbitrarily on the test.
Frequency in this auxiliary lemma is in cycles, as in mathlib. -/
theorem weightedFourierDerivative (η : 𝓢(ℝ, ℂ)) (j p : ℕ) (w : ℝ) :
    |w|^p * ‖iteratedFDeriv ℝ j (𝓕 (η : ℝ → ℂ)) w‖ ≤ fourierDerivativeBound η j p := by
  simpa [fourierDerivativeBound, Real.norm_eq_abs] using
    (Real.pow_mul_norm_iteratedFDeriv_fourier_le (η.smooth ⊤)
      (fun k n _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv _ η k n)
      (k := j) (n := p) le_top le_top w)

/-- Replace a homogeneous Fourier bound by an inhomogeneous one without
any singularity at frequency zero. -/
theorem inhomogeneousWeight {z C D : ℝ} (p : ℕ) (w : ℝ) (hz : 0 ≤ z)
    (h₀ : z ≤ C) (hp : |w|^p*z ≤ D) :
    (1+|w|)^p*z ≤ 2^p*max C D := by
  by_cases h : |w| ≤ 1
  · calc
      _ ≤ (2:ℝ)^p*z := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₀.trans (le_max_left ..)) (by positivity)
  · have hw : 1+|w| ≤ 2*|w| := by linarith
    calc
      _ ≤ (2*|w|)^p*z := by gcongr
      _ = 2^p*(|w|^p*z) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp.trans (le_max_right ..)) (by positivity)

/-- The uniform inhomogeneous bound for every frequency-space derivative. -/
theorem inhomogeneousFourierDerivative (η : 𝓢(ℝ, ℂ)) (j p : ℕ) (w : ℝ) :
    (1+|w|)^p * ‖iteratedFDeriv ℝ j (𝓕 (η : ℝ → ℂ)) w‖ ≤
      2^p*max (fourierDerivativeBound η j 0) (fourierDerivativeBound η j p) := by
  exact inhomogeneousWeight p w (norm_nonneg _)
    (by simpa using weightedFourierDerivative η j 0 w)
    (weightedFourierDerivative η j p w)

/-- Positive-exponential Fourier transform in angular frequency. -/
def angularWindow (η : 𝓢(ℝ, ℂ)) (s : ℝ) : ℂ :=
  (𝓕 η) (-s/(2*Real.pi))

theorem angularWindow_eq_integral (η : 𝓢(ℝ, ℂ)) (s : ℝ) :
    angularWindow η s =
      ∫ t : ℝ, Complex.exp (Complex.I * ((s*t : ℝ) : ℂ)) * η t := by
  unfold angularWindow
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext t
  have ht : -2 * Real.pi * t * (-s/(2*Real.pi)) = s*t := by
    field_simp [Real.pi_ne_zero]
  rw [ht, mul_comm _ Complex.I]
  rfl

/-- The cost is an explicit finite sum of time-domain derivative integrals,
uniform over all compactly supported smooth tests after their Schwartz lift. -/
def angularBound (η : 𝓢(ℝ, ℂ)) (j p : ℕ) : ℝ :=
  (2*Real.pi)^p * (2^p * max (fourierDerivativeBound η j 0) (fourierDerivativeBound η j p))

private theorem rebaseWeight (s : ℝ) (p : ℕ) :
    (1+|s|)^p ≤ (2*Real.pi)^p * (1+|(-s)/(2*Real.pi)|)^p := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have ht : 0 < 2*Real.pi := by positivity
  have hcancel : (2*Real.pi)*(|s|/(2*Real.pi)) = |s| := by field_simp
  rw [abs_div, abs_neg, abs_of_pos ht, mul_add, mul_one, hcancel]
  linarith [Real.pi_gt_three]

theorem angularWindow_decay (η : 𝓢(ℝ, ℂ)) (p : ℕ) (s : ℝ) :
    (1+|s|)^p * ‖angularWindow η s‖ ≤ angularBound η 0 p := by
  let y := -s/(2*Real.pi)
  have h := inhomogeneousFourierDerivative η 0 p y
  rw [norm_iteratedFDeriv_zero] at h
  calc
    _ ≤ ((2*Real.pi)^p * (1+|y|)^p)*‖angularWindow η s‖ := by
      exact mul_le_mul_of_nonneg_right (rebaseWeight s p) (norm_nonneg _)
    _ = (2*Real.pi)^p*((1+|y|)^p*‖(𝓕 (η : ℝ → ℂ)) y‖) := by
      exact mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end HearingTetrahedra.Wave.ForbiddenArc
