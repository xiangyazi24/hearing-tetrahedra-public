import HearingTetrahedra.GermFormula.BlockEndpointShape
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The exact constant-drift tilt of the planar path

Translating a finite-horizon path by t*v changes only its terminal Gaussian,
not its independent centered residual. This proves a path-space identity
for every nonnegative measurable observation, with no cylinder truncation.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory ProbabilityTheory Real Set
open BridgeLaw
open scoped NNReal ENNReal

def scalarDriftWeight (N : ℝ≥0) (v z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (v*z-(N:ℝ)*v^2/2))

theorem gaussian_translate_endpoint {N : ℝ≥0} (hN : 0<N) (v : ℝ) :
    (gaussianReal 0 N).map (fun z => z+(N:ℝ)*v) =
      (gaussianReal 0 N).withDensity (scalarDriftWeight N v) := by
  rw [gaussianReal_map_add_const,zero_add,gaussianReal_of_var_ne_zero _ hN.ne',
    gaussianReal_of_var_ne_zero _ hN.ne']
  have hm : Measurable (scalarDriftWeight N v) := by unfold scalarDriftWeight; fun_prop
  rw [← withDensity_mul volume (measurable_gaussianPDF 0 N) hm]
  congr 1
  funext z
  have hpoly : -(z-(N:ℝ)*v)^2/(2*(N:ℝ)) =
      -(z-0)^2/(2*(N:ℝ))+(v*z-(N:ℝ)*v^2/2) := by
    field_simp [(show (N:ℝ) ≠ 0 from (show 0<(N:ℝ) from hN).ne')]; ring
  change ENNReal.ofReal (gaussianPDFReal ((N:ℝ)*v) N z) =
    ENNReal.ofReal (gaussianPDFReal 0 N z) * ENNReal.ofReal (exp _)
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold gaussianPDFReal
  rw [hpoly,exp_add]; ring

def endpointTilt (N : ℝ≥0) (v z : Fin 2 → ℝ) : ℝ≥0∞ :=
  scalarDriftWeight N (v 0) (z 0) * scalarDriftWeight N (v 1) (z 1)

theorem endpointTilt_measurable (N : ℝ≥0) (v : Fin 2 → ℝ) :
    Measurable (endpointTilt N v) := by unfold endpointTilt scalarDriftWeight; fun_prop

theorem pair_drift_lintegral {N : ℝ≥0} (hN : 0<N) (v : Fin 2 → ℝ)
    (F : (Fin 2 → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F (fun i => z i+(N:ℝ)*v i) ∂Measure.pi (fun _ : Fin 2 => gaussianReal 0 N)) =
    ∫⁻ z, endpointTilt N v z * F z ∂Measure.pi (fun _ : Fin 2 => gaussianReal 0 N) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  let M := gaussianReal 0 N
  let f := fun z : ℝ => z+(N:ℝ)*v 0
  let g := fun z : ℝ => z+(N:ℝ)*v 1
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have ht := measurePreserving_piFinTwo (fun _ : Fin 2 => M)
  have hF' : Measurable (fun z : ℝ × ℝ => F (e.symm z)) := hF.comp e.symm.measurable
  have hh (z : Fin 2 → ℝ) :
      e.symm ((Prod.map f g) (e z)) = fun i => z i+(N:ℝ)*v i := by
    funext i; fin_cases i <;> rfl
  have hw (i : Fin 2) : Measurable (scalarDriftWeight N (v i)) := by
    unfold scalarDriftWeight; fun_prop
  calc
    _ = ∫⁻ z : ℝ × ℝ, F (e.symm (Prod.map f g z)) ∂M.prod M := by
      refine Eq.trans (lintegral_congr fun z => ?_) (ht.lintegral_comp (hF'.comp (hf.prodMap hg)))
      change _ = F (e.symm (Prod.map f g (e z)))
      rw [hh]
    _ = ∫⁻ z : ℝ × ℝ, F (e.symm z) ∂(M.map f).prod (M.map g) := by
      rw [Measure.map_prod_map M M hf hg,lintegral_map hF' (hf.prodMap hg)]
    _ = ∫⁻ z : ℝ × ℝ,
          (scalarDriftWeight N (v 0) z.1 * scalarDriftWeight N (v 1) z.2) *
          F (e.symm z) ∂M.prod M := by
      rw [show M.map f = M.withDensity (scalarDriftWeight N (v 0)) by exact gaussian_translate_endpoint hN _,
        show M.map g = M.withDensity (scalarDriftWeight N (v 1)) by exact gaussian_translate_endpoint hN _,
        prod_withDensity (hw 0) (hw 1)]
      exact lintegral_withDensity_eq_lintegral_mul _
        (((hw 0).comp measurable_fst).mul ((hw 1).comp measurable_snd)) hF'
    _ = _ := by
      have hm : Measurable (fun z : ℝ × ℝ => scalarDriftWeight N (v 0) z.1 *
          scalarDriftWeight N (v 1) z.2 * F (e.symm z)) :=
        (((hw 0).comp measurable_fst).mul ((hw 1).comp measurable_snd)).mul hF'
      refine (ht.lintegral_comp hm).symm.trans (lintegral_congr fun z => ?_)
      change _ * F (e.symm (e z)) = _
      rw [e.symm_apply_apply]
      rfl

/-- Every nonnegative measurable functional of all normalized
coordinates up to N obeys the same endpoint tilt. Thus even simultaneous
two-wall hits carry one terminal tilt, not two marginal tilts. -/
theorem blockPath_constantDrift (D : PlanarBlock) {N : ℝ≥0} (hN : 0<N)
    (v : Fin 2 → ℝ) (H : (ShapeIndex N → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ w, H (fun u => blockWallMotion D u.1 u.2.1 w + (u.2.1:ℝ)*v u.1)
      ∂bridgeProb BlockPlane) =
    ∫⁻ w, endpointTilt N v (fun i => blockWallMotion D i N w) *
      H (fun u => blockWallMotion D u.1 u.2.1 w) ∂bridgeProb BlockPlane := by
  let S := fun w u => blockShape D N u w
  let Z := fun w i => blockWallMotion D i N w
  let J := fun w => (S w,Z w)
  let G := fun (s : ShapeIndex N → ℝ) (z : Fin 2 → ℝ) =>
    H (fun u => s u+((u.2.1:ℝ)/N)*z u.1)
  let add := fun z : Fin 2 → ℝ => fun i => z i+(N:ℝ)*v i
  have hSm : Measurable S := measurable_pi_lambda _ (measurable_blockShape D N)
  have hZm : Measurable Z := measurable_pi_lambda _ (fun i => measurable_blockWallMotion D i N)
  have hJ : Measurable J := hSm.prodMk hZm
  have hG : Measurable (fun z : (ShapeIndex N → ℝ) × (Fin 2 → ℝ) => G z.1 z.2) := by
    dsimp only [G]; exact hH.comp (measurable_pi_lambda _ (fun i => by fun_prop))
  have hadd : Measurable add := by dsimp only [add]; fun_prop
  have hGadd : Measurable (fun z : (ShapeIndex N → ℝ) × (Fin 2 → ℝ) => G z.1 (add z.2)) :=
    hG.comp (measurable_fst.prodMk (hadd.comp measurable_snd))
  have hGW : Measurable (fun z : (ShapeIndex N → ℝ) × (Fin 2 → ℝ) =>
    endpointTilt N v z.2 * G z.1 z.2) := ((endpointTilt_measurable N v).comp measurable_snd).mul hG
  have hrec (w : BridgeSpace BlockPlane) :
      G (S w) (Z w) = H (fun u => blockWallMotion D u.1 u.2.1 w) := by
    change H (fun u => S w u+((u.2.1:ℝ)/N)*Z w u.1) = _
    congr 1; funext u
    dsimp only [S,Z,blockShape]; ring
  have hrec' (w : BridgeSpace BlockPlane) :
      G (S w) (add (Z w)) =
        H (fun u => blockWallMotion D u.1 u.2.1 w + (u.2.1:ℝ)*v u.1) := by
    change H (fun u => S w u+((u.2.1:ℝ)/N)*add (Z w) u.1) = _
    congr 1; funext u
    exact blockShape_reconstruct_shift D hN v u w
  calc
    _ = ∫⁻ z : (ShapeIndex N → ℝ) × (Fin 2 → ℝ), G z.1 (add z.2)
        ∂(bridgeProb BlockPlane).map J := by rw [lintegral_map hGadd hJ]; simp only [J,hrec']
    _ = ∫⁻ z : (ShapeIndex N → ℝ) × (Fin 2 → ℝ), endpointTilt N v z.2 * G z.1 z.2
        ∂(bridgeProb BlockPlane).map J := by
      change (∫⁻ z, _ ∂(bridgeProb BlockPlane).map (fun w => (S w,Z w))) = _
      rw [show (bridgeProb BlockPlane).map (fun w => (S w,Z w)) =
        ((bridgeProb BlockPlane).map S).prod (Measure.pi (fun _ : Fin 2 => gaussianReal 0 N)) by
          exact blockShape_end_law D hN]
      rw [lintegral_prod _ hGadd.aemeasurable,lintegral_prod _ hGW.aemeasurable]
      apply lintegral_congr
      intro s
      exact pair_drift_lintegral hN v _ (hG.comp (measurable_const.prodMk measurable_id))
    _ = _ := by
      rw [lintegral_map hGW hJ]
      exact lintegral_congr fun w => congrArg (fun t => endpointTilt N v (Z w) * t) (hrec w)

end HearingTetrahedra.GermFormula.BlockAmplitude
