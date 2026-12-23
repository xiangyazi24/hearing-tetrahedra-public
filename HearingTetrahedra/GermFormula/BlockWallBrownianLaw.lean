import HearingTetrahedra.GermFormula.PlanarFrame
import HearingTetrahedra.GermFormula.BlockBrownianPolarLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.BrownianMotion.Basic

/-! # The two wall coordinates have the full paired Brownian law

Only the law on the product cylinder sigma algebra is asserted. In
particular this proof does not silently ascribe pathwise continuity to
an arbitrary pointwise representative of an L²-valued Gaussian isometry.
Rational tests and the terminal evaluation factor through this law.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory ProbabilityTheory Real Set
open BridgeLaw
open scoped RealInnerProductSpace NNReal BigOperators ProbabilityTheory

/-- The threshold displacement has the minus sign of x-motion: divide by
the square root of two to obtain unit-variance Brownian coordinates. -/
def blockWallMotion (D : PlanarBlock) (i : Fin 2) (t : ℝ≥0)
    (w : BridgeSpace BlockPlane) : ℝ :=
  -(sqrt 2)⁻¹ * wallCoords D (motion t w) i

private def wallNoiseIndex (D : PlanarBlock) (i : Fin 2) (t : ℝ≥0) : TimeSpace BlockPlane :=
  (-(sqrt 2)⁻¹) • increment t 0 (wallFrameVec D i)

private theorem blockWall_noise (D : PlanarBlock) (i : Fin 2) (t : ℝ≥0) :
    (fun w => noise (timeBasis BlockPlane) (wallNoiseIndex D i t) w)
      =ᵐ[bridgeProb BlockPlane] blockWallMotion D i t := by
  let v := increment (t:ℝ) 0 (wallFrameVec D i)
  let c : ℝ := -(sqrt 2)⁻¹
  have hc := Lp.coeFn_smul c (noise (timeBasis BlockPlane) v)
  have hi := inner_motion_sub (t:ℝ) 0 (wallFrameVec D i)
  filter_upwards [hc,hi] with w hw hx
  change noise (timeBasis BlockPlane) (c • v) w = c * wallCoords D (motion t w) i
  rw [map_smul,hw,Pi.smul_apply,smul_eq_mul,wallCoords_inner,real_inner_comm]
  rw [motion_zero,sub_zero] at hx
  rw [hx]

theorem measurable_blockWallMotion (D : PlanarBlock) (i : Fin 2) (t : ℝ≥0) :
    Measurable (blockWallMotion D i t) :=
  measurable_const.mul ((measurable_pi_apply i).comp ((wallCoords D).measurable.comp (measurable_motion _)))

theorem blockWall_jointGaussian (D : PlanarBlock) :
    IsGaussianProcess (fun (p : (_i : Fin 2) × ℝ≥0) => blockWallMotion D p.1 p.2)
      (bridgeProb BlockPlane) := by
  exact ((isGaussianProcess_noise (timeBasis BlockPlane)).comp_right
    (fun (p : (i : Fin 2) × ℝ≥0) => wallNoiseIndex D p.1 p.2)).congr
      (fun p => blockWall_noise D p.1 p.2)

theorem blockWall_mean (D : PlanarBlock) (i : Fin 2) (t : ℝ≥0) :
    (∫ w, blockWallMotion D i t w ∂bridgeProb BlockPlane) = 0 := by
  let f := noise (timeBasis BlockPlane) (wallNoiseIndex D i t)
  have hL : HasLaw (fun w => f w) (gaussianReal 0 (‖wallNoiseIndex D i t‖₊^2))
      (bridgeProb BlockPlane) := ⟨(Lp.aestronglyMeasurable _).aemeasurable,map_noise _ _⟩
  rw [← integral_congr_ae (blockWall_noise D i t),hL.integral_eq,integral_id_gaussianReal]

theorem blockWall_cov (D : PlanarBlock) (i j : Fin 2) (s t : ℝ≥0) :
    cov[blockWallMotion D i s,blockWallMotion D j t;bridgeProb BlockPlane] =
        min (s:ℝ) (t:ℝ) * (if i=j then 1 else 0) := by
  rw [covariance,blockWall_mean,blockWall_mean]
  simp only [sub_zero]
  calc
    _ = ∫ w, noise (timeBasis BlockPlane) (wallNoiseIndex D i s) w *
            noise (timeBasis BlockPlane) (wallNoiseIndex D j t) w ∂bridgeProb BlockPlane :=
      integral_congr_ae ((blockWall_noise D i s).symm.mul (blockWall_noise D j t).symm)
    _ = _ := by
      rw [integral_noise_mul,wallNoiseIndex,wallNoiseIndex,real_inner_smul_left,
        real_inner_smul_right,inner_increment s.coe_nonneg le_rfl t.coe_nonneg le_rfl]
      rw [orthonormal_iff_ite.mp (wallFrame_orthonormal D) i j]
      simp only [min_eq_right s.coe_nonneg,min_eq_left t.coe_nonneg,min_self,
        sub_zero]
      have hs : sqrt 2 ≠ 0 := (sqrt_pos.2 (by norm_num)).ne'
      have h2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
      have hn : (-(sqrt 2)⁻¹)*(-(sqrt 2)⁻¹)*2 = 1 := by
        field_simp [hs]; nlinarith
      linear_combination (min (s:ℝ) (t:ℝ) * (if i=j then 1 else 0)) * hn
      
/-- Each coordinate is pre-Brownian, and the pair consists of
independent *processes*, not only independent values at each time. -/
theorem blockWall_preBrownian (D : PlanarBlock) (i : Fin 2) :
    IsPreBrownianReal (blockWallMotion D i) (bridgeProb BlockPlane) := by
  have hg := (blockWall_jointGaussian D).comp_right (fun t : ℝ≥0 => Sigma.mk i t)
  exact hg.isPreBrownianReal_of_covariance (blockWall_mean D i) (fun s t h =>
    by simpa [min_eq_left (show (s:ℝ)≤t from h)] using blockWall_cov D i i s t)

theorem blockWall_independent (D : PlanarBlock) :
    iIndepFun (fun i w t => blockWallMotion D i t w) (bridgeProb BlockPlane) :=
  (blockWall_jointGaussian D).iIndepFun_of_covariance_eq_zero
    (fun i s => (measurable_blockWallMotion D i s).aemeasurable)
    (fun i j hij s t => by simpa [hij] using blockWall_cov D i j s t)

private theorem preBrownian_path_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {mu : Measure Ω} {nu : Measure Ξ} {A : ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ξ → ℝ}
    (ha : IsPreBrownianReal A mu) (hb : IsPreBrownianReal B nu)
    (hA : ∀ t, Measurable (A t)) (hB : ∀ t, Measurable (B t)) :
    mu.map (fun w t => A t w) = nu.map (fun w t => B t w) := by
  apply IsProjectiveLimit.unique (P:=BrownianReal.projectiveFamily)
  · intro s
    rw [Measure.map_map (Finset.measurable_restrict _) (measurable_pi_lambda _ hA)]
    exact (ha.hasLaw s).map_eq
  · intro s
    rw [Measure.map_map (Finset.measurable_restrict _) (measurable_pi_lambda _ hB)]
    exact (hb.hasLaw s).map_eq

/-- The isonormal realization restricted to the two wall coordinates
has the product path law of two copies of any standard real Brownian motion.
This is a cylinder-law identity on paths, not just a covariance
calculation at the terminal time. -/
theorem blockWall_productLaw {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B mu) (hBm : ∀ t, Measurable (B t))
    (D : PlanarBlock) :
    (bridgeProb BlockPlane).map (fun w i t => blockWallMotion D i t w) =
      Measure.pi (fun _ : Fin 2 => mu.map (fun w t => B t w)) := by
  rw [(blockWall_independent D).map_fun_eq_pi_map (fun i =>
    (measurable_pi_lambda _ (measurable_blockWallMotion D i)).aemeasurable)]
  have eqn (i : Fin 2) := preBrownian_path_eq (blockWall_preBrownian D i) hB
    (measurable_blockWallMotion D i) hBm
  simp_rw [eqn]

end HearingTetrahedra.GermFormula.BlockAmplitude
