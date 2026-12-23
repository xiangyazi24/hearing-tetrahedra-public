import HearingTetrahedra.HeatTrace.KernelRepresentation
import HearingTetrahedra.Dirichlet.MinMax.Eigenvalues

/-!
# The Dirichlet heat trace as a limit of finite cyclic Gaussian integrals

For a nonempty bounded convex open set `U` of Euclidean space, the integral over `U ^ (2 ^ j)` of
the cyclic product of Gaussian kernels at time `t / 2 ^ j` converges to the Dirichlet heat trace
of `U` at time `t`. The interior of a nondegenerate tetrahedron is such a set, so the heat function
read from the min-max eigenvalues is a limit of finite Gaussian integrals.
-/

noncomputable section
namespace HearingTetrahedra.HeatTrace

open TetraGram hiding volume
open OpenProblems.QEDM009 (E3 tetra)
open MeasureTheory Dirichlet Filter TopologicalSpace
open scoped ENNReal Topology

/-- The integral over `U ^ N` of the product of the Gaussian kernels at time `s` along the closed
polygon through the `N` points, the last point being joined to the first. -/
def cyclicGaussianIntegral (U : Set Point) (s : ℝ) (N : ℕ) : ℝ :=
  ∫ x in Set.univ.pi fun _ : Fin N => U, ∏ i, gaussian s (x i - x (finRotate N i))

/-- The cyclic Gaussian integral in extended nonnegative form. -/
theorem cyclicGaussianIntegral_eq_toReal (U : Set Point) {s : ℝ} (hs : 0 < s) (N : ℕ) :
    cyclicGaussianIntegral U s N =
      (∫⁻ x : Fin N → Point, ∏ i, stepKernel s (x i) (x (finRotate N i))
        ∂(Measure.pi fun _ => volume.restrict U)).toReal := by
  have hc : Continuous fun x : Fin N → Point => ∏ i, gaussian s (x i - x (finRotate N i)) :=
    continuous_finsetProd _ fun i _ => (continuous_gaussian s).comp
      ((continuous_apply i).sub (continuous_apply _))
  rw [cyclicGaussianIntegral, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => (gaussian_pos hs _).le)
    hc.aestronglyMeasurable, volume_pi, Measure.restrict_pi_pi]
  congr 1
  refine lintegral_congr fun x => ?_
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => (gaussian_pos hs _).le

/-- For a nonempty bounded convex open set, the cyclic Gaussian integrals over `2 ^ j` points at
time `t / 2 ^ j` converge to the Dirichlet heat trace at time `t`. -/
theorem tendsto_cyclicGaussianIntegral_heatTrace {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) (hconv : Convex ℝ (U : Set Point))
    (hne : (U : Set Point).Nonempty) (B : DirichletEigenbasis U) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j : ℕ => cyclicGaussianIntegral U (t / 2 ^ j) (2 ^ j)) atTop
      (𝓝 (heatTrace B t)) := by
  have hτ : 0 < t / 2 := by linarith
  obtain ⟨R, hR, hsub⟩ := hU.subset_closedBall_lt 0 0
  have hsum := heatTrace_hasSum hU hR hsub B ht
  have h1 : ∑' n, ENNReal.ofReal (Real.exp (-(2 * (t / 2)) * B.value n)) =
      ENNReal.ofReal (heatTrace B t) := by
    rw [mul_div_cancel₀ t two_ne_zero, ← hsum.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => (Real.exp_pos _).le) hsum.summable]
  have h2 := tendsto_lintegral_refinedKernel_sq hU.measure_lt_top.ne hτ
  rw [lintegral_limitKernel_sq hU hconv hne B hτ, h1] at h2
  have h3 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h2
  rw [ENNReal.toReal_ofReal (hsum.nonneg fun n => (Real.exp_pos _).le)] at h3
  refine (tendsto_add_atTop_iff_nat 1).mp (h3.congr fun j => ?_)
  have hs : t / 2 / 2 ^ j = t / 2 ^ (j + 1) := by rw [pow_succ']; field_simp
  rw [cyclicGaussianIntegral_eq_toReal _ (by positivity), lintegral_cyclic_dyadic]
  simp only [Function.comp_apply, refinedKernel, hs]

/-- For a nondegenerate tetrahedron, the cyclic Gaussian integrals over its interior converge to
the heat function read from the min-max Dirichlet eigenvalues. -/
theorem tendsto_cyclicGaussianIntegral_heat {v : Fin 4 → E3} (hv : AffineIndependent ℝ v) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun j : ℕ => cyclicGaussianIntegral (interior (tetra v)) (t / 2 ^ j) (2 ^ j)) atTop
      (𝓝 (HeatReadings.heat v t)) := by
  have hU := isBounded_tetrahedronInterior v
  obtain ⟨B⟩ := exists_dirichletEigenbasis hU (interior_nonempty hv)
  rw [heat_eq_heatTrace v B ht]
  exact tendsto_cyclicGaussianIntegral_heatTrace hU (convex_convexHull ℝ _).interior
    (interior_nonempty hv) B ht

end HearingTetrahedra.HeatTrace
