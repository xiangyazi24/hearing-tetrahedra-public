import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Frequency derivatives of a general oscillatory integral

The derivatives of the demodulated integral. The phase is real and has temperate growth
after multiplication by `I`. Each frequency derivative inserts exactly one factor of that phase.
The estimate uses the integral itself, rather than differentiating a value-level bound.
-/

noncomputable section

open Complex Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

namespace HearingTetrahedra.StationaryPhase.Oscillatory

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The imaginary scalar whose real powers mark frequency derivatives. -/
def speed (φ : E → ℝ) (x : E) : ℂ := I * (φ x : ℂ)

/-- The oscillatory integral of a Schwartz amplitude. -/
def integral (φ : E → ℝ) (a : SchwartzMap E ℂ) (k : ℝ) : ℂ :=
  ∫ x : E, Complex.exp ((k : ℂ) * speed φ x) * a x

/-- Multiplication of an amplitude by a fixed power of the phase. -/
def marked (φ : E → ℝ) (r : ℕ) : SchwartzMap E ℂ →L[ℂ] SchwartzMap E ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : E => speed φ x ^ r)

/-- Evaluation of the marked amplitude. -/
theorem marked_apply {φ : E → ℝ}
    (hφ : (speed φ).HasTemperateGrowth) (r : ℕ) (a : SchwartzMap E ℂ) (x : E) :
    marked φ r a x = speed φ x ^ r * a x := by
  exact SchwartzMap.smulLeftCLM_apply_apply (hφ.pow r) a x

/-- The integrand after a fixed number of frequency derivatives. -/
private def physical (φ : E → ℝ) (r : ℕ) (a : SchwartzMap E ℂ) (k : ℝ) (x : E) : ℂ :=
  Complex.exp ((k : ℂ) * speed φ x) * marked φ r a x

/-- The exponential factor has unit norm because the phase is real. -/
private theorem physical_norm (φ : E → ℝ) (r : ℕ) (a : SchwartzMap E ℂ) (k : ℝ) (x : E) :
    ‖physical φ r a k x‖ = ‖marked φ r a x‖ := by
  have hz : ((k : ℂ) * speed φ x).re = 0 := by
    simp [speed, Complex.mul_re, Complex.mul_im]
  simp [physical, Complex.norm_exp, hz]

/-- The differentiated integrand is continuous in the spatial variable. -/
private theorem physical_cont {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (r : ℕ) (a : SchwartzMap E ℂ) (k : ℝ) :
    Continuous (physical φ r a k) := by
  have hs : Continuous (speed φ) := by
    unfold speed
    exact continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous)
  exact (show Continuous (fun x : E => Complex.exp ((k : ℂ) * speed φ x)) by
    exact Complex.continuous_exp.comp (continuous_const.mul hs)).mul (marked φ r a).continuous

/-- One frequency derivative inserts the next power of the phase. -/
private theorem physical_deriv {φ : E → ℝ} (hφt : (speed φ).HasTemperateGrowth)
    (r : ℕ) (a : SchwartzMap E ℂ) (k : ℝ) (x : E) :
    HasDerivAt (fun t => physical φ r a t x) (physical φ (r + 1) a k x) k := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) k := by
    simpa using (hasDerivAt_id k).ofReal_comp
  apply (((h.mul_const (speed φ x)).cexp).mul_const (marked φ r a x)).congr_deriv
  simp only [physical, marked_apply hφt, pow_succ]
  ring_nf

/-- Differentiation under the integral is dominated by the next marked amplitude. -/
private theorem physical_integral_deriv {φ : E → ℝ} (hφt : (speed φ).HasTemperateGrowth)
    (hφ : ContDiff ℝ ∞ φ) (r : ℕ) (a : SchwartzMap E ℂ) (k : ℝ) :
    HasDerivAt (fun t => ∫ x : E, physical φ r a t x)
      (∫ x : E, physical φ (r + 1) a k x) k := by
  have h0 : Integrable (physical φ r a k) := (marked φ r a).integrable.norm.mono'
    (physical_cont hφ r a k).aestronglyMeasurable
    (.of_forall fun x => (physical_norm φ r a k x).le)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := physical φ r a) (F' := physical φ (r + 1) a) (s := Set.univ)
    (bound := fun x : E => ‖marked φ (r + 1) a x‖) (μ := volume) (x₀ := k)
    Filter.univ_mem (.of_forall fun t => (physical_cont hφ r a t).aestronglyMeasurable)
    h0 (physical_cont hφ (r + 1) a k).aestronglyMeasurable
    (.of_forall fun x t _ => (physical_norm φ (r + 1) a t x).le)
    (marked φ (r + 1) a).integrable.norm
    (.of_forall fun x t _ => physical_deriv hφt r a t x)).2

/-- The integral of the differentiated integrand is the marked oscillatory integral. -/
private theorem physical_integral (φ : E → ℝ)
    (r : ℕ) (a : SchwartzMap E ℂ) (k : ℝ) :
    (∫ x : E, physical φ r a k x) = integral φ (marked φ r a) k := by
  unfold physical integral
  apply integral_congr_ae
  exact .of_forall fun _ => rfl

/-- Every fixed frequency derivative of the integral is obtained by marking its amplitude. -/
theorem iterated_integral {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφt : (speed φ).HasTemperateGrowth) (a : SchwartzMap E ℂ) (r : ℕ) :
    iteratedDeriv r (integral φ a) = fun k : ℝ => integral φ (marked φ r a) k := by
  induction r with
  | zero =>
    have hb : marked φ 0 a = a := by
      ext x
      have hg : (fun x : E => speed φ x ^ 0).HasTemperateGrowth := by
        simp only [pow_zero]
        fun_prop
      change marked φ 0 a x = a x
      rw [marked, SchwartzMap.smulLeftCLM_apply_apply hg]
      simp
    simp [hb]
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext k
    simpa only [physical_integral] using (physical_integral_deriv hφt hφ r a k).deriv

/-- The derivative at zero frequency is the corresponding oscillatory moment.
The temperate-growth hypothesis identifies the marked amplitude pointwise. -/
theorem iterated_integral_zero {φ : E → ℝ} (hφc : ContDiff ℝ ∞ φ)
    (hφ : (speed φ).HasTemperateGrowth) (a : SchwartzMap E ℂ) (r : ℕ) :
    iteratedDeriv r (integral φ a) 0 = ∫ x : E, speed φ x ^ r * a x := by
  rw [iterated_integral hφc hφ]
  unfold integral
  simp only [Complex.ofReal_zero, Complex.exp_zero, zero_mul, one_mul]
  apply integral_congr_ae
  exact .of_forall fun x => marked_apply hφ r a x

end HearingTetrahedra.StationaryPhase.Oscillatory
