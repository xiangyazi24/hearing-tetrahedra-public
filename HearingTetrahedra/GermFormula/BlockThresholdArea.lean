import HearingTetrahedra.GermFormula.BlockPlanarCrossing
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Joint coordinates for the two physical thresholds

Lebesgue measure in the plane is mapped to the product threshold
plane with Jacobian the reciprocal Gram area. The exponential integral on
a half-line is then scalar. These are spatial changes of variables.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set WithLp MeasureTheory BridgeLaw
open scoped InnerProductSpace ENNReal BigOperators Matrix

def thresholdMatrix (D : PlanarBlock) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![D.a 0, D.a 1; D.b 0, D.b 1]

private theorem inner_coords (a x : BlockPlane) :
    ⟪a,x⟫_ℝ = a 0*x 0 + a 1*x 1 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp only [HearingTetrahedra.BridgeLaw.inner_real]

theorem abs_det_thresholdMatrix (D : PlanarBlock) : |(thresholdMatrix D).det| = D.area := by
  rw [PlanarBlock.area,← real_inner_self_eq_norm_sq D.a,← real_inner_self_eq_norm_sq D.b,
    inner_coords,inner_coords,inner_coords]
  rw [thresholdMatrix,Matrix.det_fin_two_of]
  rw [show (D.a 0 * D.a 0 + D.a 1 * D.a 1) * (D.b 0 * D.b 0 + D.b 1 * D.b 1) -
      (D.a 0*D.b 0+D.a 1*D.b 1)^2 = (D.a 0*D.b 1-D.a 1*D.b 0)^2 by ring,
    Real.sqrt_sq_eq_abs]

theorem thresholdMatrix_ne_zero (D : PlanarBlock) : (thresholdMatrix D).det ≠ 0 := by
  have h : 0 < |(thresholdMatrix D).det| := by
    rw [abs_det_thresholdMatrix]
    exact Real.sqrt_pos.2 D.area_pos
  exact abs_pos.mp h

/-- The joint projection (a·x,b·x) has the reciprocal area as
pushforward volume density. -/
theorem map_joint_thresholds (D : PlanarBlock) :
    Measure.map (fun z : BlockPlane => (⟪D.a,z⟫_ℝ,⟪D.b,z⟫_ℝ)) volume =
      ENNReal.ofReal D.area⁻¹ • (volume : Measure (ℝ × ℝ)) := by
  let L := Matrix.toLin' (thresholdMatrix D)
  let C := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hL : Measurable L := (LinearMap.continuous_on_pi L).measurable
  have he (x : BlockPlane) :
      (⟪D.a,x⟫_ℝ,⟪D.b,x⟫_ℝ) = C (L (ofLp x)) := by
    ext <;> simp [C,L,MeasurableEquiv.piFinTwo_apply,Matrix.toLin'_apply,
      dotProduct,thresholdMatrix,Fin.sum_univ_two,inner_coords]
  have hc : (volume : Measure (Fin 2 → ℝ)).map C = volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).map_eq
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi (thresholdMatrix_ne_zero D)
  rw [abs_inv,abs_det_thresholdMatrix] at hmap
  simp_rw [he]
  change (volume : Measure BlockPlane).map ((C ∘ L) ∘ ofLp) = _
  rw [← Measure.map_map (C.measurable.comp hL) (PiLp.volume_preserving_ofLp (Fin 2)).measurable,
    (PiLp.volume_preserving_ofLp (Fin 2)).map_eq, ← Measure.map_map C.measurable hL,
    show (volume : Measure (Fin 2 → ℝ)).map L = _ from hmap,Measure.map_smul,hc]

/-- Scalar weighted threshold integral at one finite upper level. -/
theorem threshold_halfline {lam : ℝ} (hl : 0 < lam) (u : ℝ) :
    (∫⁻ z : ℝ in Iic u, ENNReal.ofReal (exp (lam*z))) =
      ENNReal.ofReal (exp (lam*u)/lam) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hl u)
    (Filter.Eventually.of_forall fun _ => exp_nonneg _),integral_exp_mul_Iic hl]

/-- The product test factors only *after* pushing forward the threshold
measure; no randomness is detached from its shared sample. -/
theorem joint_threshold_integral (D : PlanarBlock) {F G : ℝ → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ z : BlockPlane, F ⟪D.a,z⟫_ℝ * G ⟪D.b,z⟫_ℝ) =
      ENNReal.ofReal D.area⁻¹ * ((∫⁻ x, F x) * ∫⁻ y, G y) := by
  let T := fun z : BlockPlane => (⟪D.a,z⟫_ℝ,⟪D.b,z⟫_ℝ)
  let K := fun w : ℝ × ℝ => F w.1 * G w.2
  have hK : Measurable K := (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  have hT : Measurable T := by dsimp [T]; fun_prop
  change (∫⁻ z, K (T z)) = _
  rw [← lintegral_map hK hT,show (volume : Measure BlockPlane).map T = _ from map_joint_thresholds D,
    lintegral_smul_measure]
  change ENNReal.ofReal D.area⁻¹ * (∫⁻ w, F w.1 * G w.2 ∂volume.prod volume) = _
  rw [lintegral_prod_mul hF.aemeasurable hG.aemeasurable]

end HearingTetrahedra.GermFormula.BlockAmplitude
