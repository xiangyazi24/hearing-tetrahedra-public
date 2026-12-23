import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# Gaussian estimates on a finite cyclic grid

Independent scalar innovations have variance two. Subtracting the average
innovation in each spatial coordinate closes the polygon exactly. All
expectations below are finite-dimensional integrals.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace HearingTetrahedra.ContactRate.GridGaussian

/-- Independent, centered innovations of variance two. -/
abbrev law (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 2)

variable {ι : Type*} [Fintype ι]

/-- Linear score in innovation coordinates. -/
def linear (a x : ι → ℝ) : ℝ := ∑ i, a i * x i

/-- The variance divided by two. -/
def energy (a : ι → ℝ) : ℝ := ∑ i, (a i)^2

/-- The positive exponential score. -/
def tilt (a x : ι → ℝ) : ℝ := Real.exp (linear a x)

private lemma tilt_prod (a x : ι → ℝ) : tilt a x = ∏ i, Real.exp (a i * x i) := by
  simp [tilt, linear, Real.exp_sum]

/-- All real exponential tilts are integrable, without a bound on the coefficients. -/
theorem tilt_integrable (a : ι → ℝ) : Integrable (tilt a) (law ι) := by
  rw [show tilt a = (fun x => ∏ i, Real.exp (a i*x i)) from funext (tilt_prod a)]
  exact Integrable.fintype_prod (fun i => integrable_exp_mul_gaussianReal (a i))

private lemma one_moment (t : ℝ) :
    (∫ y : ℝ, Real.exp (t*y) ∂gaussianReal 0 2) = Real.exp (t^2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 2)) t
  convert h using 1 <;> simp [mgf]

/-- The exact one-schedule exponential moment under the product law. -/
theorem tilt_moment (a : ι → ℝ) :
    (∫ x, tilt a x ∂law ι) = Real.exp (energy a) := by
  simp_rw [tilt_prod]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : ι => gaussianReal 0 2) (fun i (y : ℝ) => Real.exp (a i*y))]
  simp_rw [one_moment]
  exact (Real.exp_sum _ _).symm

private def mid (a b : ι → ℝ) (i : ι) : ℝ := (a i + b i)/2

private lemma mid_score (a b x : ι → ℝ) :
    linear (mid a b) x = (linear a x + linear b x)/2 := by
  unfold linear mid
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma mid_energy (a b : ι → ℝ) :
    energy (mid a b) =
    (energy a + energy b)/2 - energy (fun i => a i-b i)/4 := by
  unfold energy mid
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sqrt_exp_half (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t/2) := by
  have h : Real.exp t = (Real.exp (t/2))^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [h, Real.sqrt_sq (Real.exp_pos _).le]

private lemma overlap_point (a b x : ι → ℝ) :
    Real.sqrt (tilt a x)*Real.sqrt (tilt b x) = tilt (mid a b) x := by
  simp only [tilt, sqrt_exp_half, ← Real.exp_add, mid_score]
  congr 1
  ring

/-- The geometric-mean overlap has an integrable majorant on the same space. -/
theorem sqrt_overlap_integrable (a b : ι → ℝ) :
    Integrable (fun x => Real.sqrt (tilt a x) * Real.sqrt (tilt b x)) (law ι) := by
  simp_rw [overlap_point]
  exact tilt_integrable _

/-- Exact geometric-mean overlap; in particular the decrement is one quarter. -/
theorem sqrt_overlap (a b : ι → ℝ) :
    (∫ x, Real.sqrt (tilt a x) * Real.sqrt (tilt b x) ∂law ι) =
    Real.exp ((energy a + energy b)/2 - energy (fun i => a i - b i)/4) := by
  simp_rw [overlap_point]
  rw [tilt_moment, mid_energy]

variable {N d : ℕ}

/-- Mean in time, computed separately for each spatial coordinate. -/
def mean (y : Fin N × Fin d → ℝ) (r : Fin d) : ℝ := (∑ i : Fin N, y (i,r))/N

/-- Subtracting the common temporal mean is the orthogonal projection to
closed increments. Unlike a cyclic trace identification, this is pointwise. -/
def center (y : Fin N × Fin d → ℝ) (j : Fin N × Fin d) : ℝ := y j - mean y j.2

/-- Step coefficients for samples at given grid times. The convention is
tail sum, since the position at time t contains exactly the increments i<t. -/
def step {J : Type*} [Fintype J] (w : J → Fin d → ℝ) (t : J → ℕ)
    (j : Fin N × Fin d) : ℝ := ∑ a, if j.1.val < t a then w a j.2 else 0

end HearingTetrahedra.ContactRate.GridGaussian
