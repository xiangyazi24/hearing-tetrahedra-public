import HearingTetrahedra.BridgeGerm.ConfigExpansion
import HearingTetrahedra.InsertionGerm.SummandPair

/-!
# The amplitude as an average of Gaussians

The value of a configuration at a displacement is the average, over the short path, of the records
times a Gaussian.  The Gaussian is centred at half of the total increment at the scale of the mesh
and has a corrected variance.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The total increment of the short path. -/
def pathTotal (P : ℕ) (ω : BridgeSpace V) : V :=
  ∑ c, (√(2 * P : ℝ) * total P ω c) • stdOrthonormalBasis ℝ V c

/-- Coordinates of the total increment. -/
theorem coords_pathTotal (P : ℕ) (ω : BridgeSpace V) (c : Fin (finrank ℝ V)) :
    coords (pathTotal P ω) c = √(2 * P : ℝ) * total P ω c := by
  rw [coords, pathTotal, (stdOrthonormalBasis ℝ V).orthonormal.inner_right_sum _ (mem_univ c)]

/-- The square of the norm of the total increment. -/
theorem norm_sq_pathTotal (P : ℕ) (ω : BridgeSpace V) :
    ‖pathTotal P ω‖ ^ 2 = 2 * P * ∑ c, total P ω c ^ 2 := by
  rw [← sum_sq_coords, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coords_pathTotal, mul_pow, Real.sq_sqrt (by positivity)]

/-- The Gaussian of a displacement for one short path. -/
def pathGauss (P : ℕ) (t : ℝ) (z : V) (ω : BridgeSpace V) : ℝ :=
  (√(1 - P * t ^ 2))⁻¹ ^ finrank ℝ V *
    Real.exp (-‖(√(1 - P * t ^ 2))⁻¹ • (z - (t / 2) • pathTotal P ω)‖ ^ 2)

/-- The exponent in one coordinate. -/
theorem exponent_eq {p r t s z ξ : ℝ} (hr : r ^ 2 * t ^ 2 = 2 * p) (hs : s ^ 2 * (1 - p) = 1) :
    -z ^ 2 + (ξ ^ 2 / 2 - (ξ - r * (t * z)) ^ 2 / (2 * (1 - p))) =
      -(s * (z - t / 2 * (r * ξ))) ^ 2 := by
  have hne : 1 - p ≠ 0 := right_ne_zero_of_mul (hs.symm ▸ one_ne_zero)
  have h1 : (ξ - r * (t * z)) ^ 2 / (2 * (1 - p)) = (ξ - r * (t * z)) ^ 2 * s ^ 2 / 2 := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hne) two_ne_zero]
    linear_combination (-(2 * (ξ - r * (t * z)) ^ 2)) * hs
  rw [h1]
  linear_combination (z ^ 2 - ξ ^ 2 / 2) * hs + (s ^ 2 * ξ ^ 2 / 4 - z ^ 2 * s ^ 2 / 2) * hr

/-- The density of the short path times the Gaussian of the displacement. -/
theorem exp_mul_pathDensity {P N : ℕ} (hPN : P * mesh N ^ 2 ≤ 1 / 2) (z : V)
    (ω : BridgeSpace V) :
    Real.exp (-‖z‖ ^ 2) * pathDensity P N (mesh N • z) ω = pathGauss P (mesh N) z ω := by
  set t := mesh N
  have hpos : 0 < 1 - P * t ^ 2 := by linarith
  have hs : (√(1 - P * t ^ 2))⁻¹ ^ 2 * (1 - P * t ^ 2) = 1 := normFactor_sq hPN
  have hl : (P / N : ℝ) = P * t ^ 2 := by rw [mesh_sq, div_eq_mul_inv]
  have hr : √(2 * P : ℝ) ^ 2 * t ^ 2 = 2 * (P * t ^ 2) := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [pathGauss, ← sum_sq_coords z, ← sum_sq_coords ((√(1 - P * t ^ 2))⁻¹ • _), pathDensity]
  simp only [tiltDensity, hl]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, mul_left_comm, ← Real.exp_add]
  congr 2
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : ⟪stdOrthonormalBasis ℝ V c, t • z⟫ = t * coords z c := real_inner_smul_right _ _ _
  have h2 : coords ((√(1 - P * t ^ 2))⁻¹ • (z - (t / 2) • pathTotal P ω)) c =
      (√(1 - P * t ^ 2))⁻¹ * (coords z c - t / 2 * (√(2 * P : ℝ) * total P ω c)) := by
    rw [← coords_pathTotal]
    simp only [coords, real_inner_smul_right, inner_sub_right]
  rw [h1, h2]
  exact exponent_eq hr hs

/-- **The value of a configuration as an average of Gaussians.** -/
theorem configValue_eq_integral {K P N : ℕ} (a : I → V) (S : I → ℕ) (θ : V)
    (hPN : P * mesh N ^ 2 ≤ 1 / 2)
    (hfin : ∀ᵐ ω ∂bridgeProb V, shortRecord K a S θ ω < ⊤) (z : V) :
    configValue K a S θ P N z =
      ∫ ω, (shortRecord K a S θ ω).toReal * pathGauss P (mesh N) z ω ∂bridgeProb V := by
  have hd : Measurable (pathDensity (V := V) P N (mesh N • z)) := by
    unfold pathDensity
    exact Finset.measurable_fun_prod _ fun c _ =>
      (measurable_tiltDensity _ _).comp (measurable_noise _ _)
  have hd0 (ω) : 0 ≤ pathDensity (V := V) P N (mesh N • z) ω :=
    Finset.prod_nonneg fun c _ => tiltDensity_nonneg _ _ _
  have hp : Measurable fun ω => ENNReal.ofReal (pathDensity P N (mesh N • z) ω) *
      shortRecord K a S θ ω := hd.ennreal_ofReal.mul (measurable_shortRecord K a S θ)
  rw [configValue, shortAmplitude, ← integral_toReal hp.aemeasurable, ← integral_const_mul]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [← exp_mul_pathDensity hPN, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hd0 ω)]
    ring
  · filter_upwards [hfin] with ω hω
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω

end HearingTetrahedra.InsertionGerm
