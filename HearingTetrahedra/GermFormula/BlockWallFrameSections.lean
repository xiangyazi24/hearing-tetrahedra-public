import HearingTetrahedra.GermFormula.BlockScalarWallSections
import HearingTetrahedra.GermFormula.BlockWallBrownianLaw

/-! # Simultaneous normal history and tangent endpoint on an arbitrary wall

The normal and tangent come from one planar path. Joint Gaussianity and
orthogonality make the full normal history independent of the tangent endpoint.
One basis with its first vector equal to the inward unit normal works for either
physical wall. Tests may depend on both endpoint coordinates.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set Filter MeasureTheory ProbabilityTheory BridgeLaw
open scoped ENNReal Topology InnerProductSpace NNReal ProbabilityTheory

private def normalObservation (v : Fin 2 → BlockPlane) (i : Fin 2)
    (t : ℝ≥0) (w : BridgeSpace BlockPlane) : ℝ := ⟪motion (t:ℝ) w,v i⟫_ℝ

private lemma obs_meas (v : Fin 2 → BlockPlane) (i : Fin 2) (t : ℝ≥0) :
    Measurable (normalObservation v i t) := by unfold normalObservation; fun_prop

private lemma obs_noise (v : Fin 2 → BlockPlane) (i : Fin 2) (t : ℝ≥0) :
    (fun w => noise (timeBasis BlockPlane) (increment t 0 (v i)) w)
      =ᵐ[bridgeProb BlockPlane] normalObservation v i t := by
  filter_upwards [inner_motion_sub (t:ℝ) 0 (v i)] with w hw
  rw [motion_zero,sub_zero] at hw
  exact hw.symm

private lemma obs_zero (v : Fin 2 → BlockPlane) (i : Fin 2) (t : ℝ≥0) :
    (∫ w, normalObservation v i t w ∂bridgeProb BlockPlane)=0 := by
  let j := increment (t:ℝ) 0 (v i)
  have hL : HasLaw (fun w => noise (timeBasis BlockPlane) j w)
      (gaussianReal 0 (‖j‖₊^2)) (bridgeProb BlockPlane) :=
    ⟨(Lp.aestronglyMeasurable _).aemeasurable,map_noise _ _⟩
  rw [← integral_congr_ae (obs_noise v i t),hL.integral_eq,integral_id_gaussianReal]

private theorem wall_axes_independent (v : Fin 2 → BlockPlane) (hv : Orthonormal ℝ v) :
    iIndepFun (fun i w t => normalObservation v i t w) (bridgeProb BlockPlane) := by
  have hg : IsGaussianProcess
      (fun (i : (j:Fin 2) × ℝ≥0) => normalObservation v i.1 i.2) (bridgeProb BlockPlane) :=
    ((isGaussianProcess_noise (timeBasis BlockPlane)).comp_right
      (fun (i : (j:Fin 2) × ℝ≥0) => increment (i.2:ℝ) 0 (v i.1))).congr
        (fun i => obs_noise v i.1 i.2)
  apply hg.iIndepFun_of_covariance_eq_zero (fun i t => (obs_meas v i t).aemeasurable)
  intro i j hij s t
  rw [covariance,obs_zero,obs_zero]
  simp only [sub_zero]
  calc
    _ = ∫ w, noise (timeBasis BlockPlane) (increment s 0 (v i)) w *
        noise (timeBasis BlockPlane) (increment t 0 (v j)) w ∂bridgeProb BlockPlane :=
      integral_congr_ae ((obs_noise v i s).symm.mul (obs_noise v j t).symm)
    _ = _ := by rw [integral_noise_mul,inner_increment s.coe_nonneg le_rfl t.coe_nonneg le_rfl,
      orthonormal_iff_ite.mp hv i j,if_neg hij,mul_zero]

def scalarEndpointPath (w : BridgeSpace ℝ) (t : ℝ≥0) : ℝ := motion (t:ℝ) w

theorem measurable_scalarEndpointPath : Measurable scalarEndpointPath :=
  measurable_pi_lambda _ (fun _ => measurable_motion _)

private theorem map_normal_path (v : Fin 2 → BlockPlane) (hv : Orthonormal ℝ v) (i : Fin 2) :
    (bridgeProb BlockPlane).map (fun w t => normalObservation v i t w) =
      (bridgeProb ℝ).map scalarEndpointPath := by
  have h := projected_sampling_law (v i) (fun t : ℝ≥0 => (t:ℝ)) (fun t => t.coe_nonneg)
      (m:=1) (by norm_num)
  have e1 : (fun w t => normalObservation v i t w) =
      projectedObs (v i) (fun t : ℝ≥0 => (1:ℝ)*(t:ℝ)) := by
    funext w t
    simp only [normalObservation,projectedObs,one_mul]
  have e2 : scalarEndpointPath = projectedObs (Real.sqrt 1*‖v i‖) (fun t : ℝ≥0 => (t:ℝ)) := by
    funext w t
    rw [projectedObs,Real.sqrt_one,one_mul,hv.1 i,HearingTetrahedra.BridgeLaw.inner_real,mul_one]
    rfl
  rw [e1,e2]
  exact h

/-- Joint law of the complete normal path and the terminal
tangent component in any physical orthonormal frame. -/
theorem normal_path_tangent_law (v : Fin 2 → BlockPlane) (hv : Orthonormal ℝ v)
    {T : ℝ≥0} (hT : 0<T) :
    (bridgeProb BlockPlane).map (fun w =>
      ((fun s : ℝ≥0 => ⟪motion (s:ℝ) w,v 0⟫_ℝ),⟪motion (T:ℝ) w,v 1⟫_ℝ)) =
      ((bridgeProb ℝ).map scalarEndpointPath).prod (gaussMeasure ℝ (T:ℝ)) := by
  let P := fun (i : Fin 2) w t => normalObservation v i t w
  have hP (i : Fin 2) : Measurable (P i) := measurable_pi_lambda _ (obs_meas v i)
  have hi := (wall_axes_independent v hv).indepFun (show (0:Fin 2)≠1 by decide)
  have hev : Measurable (Function.eval T : (ℝ≥0→ℝ)→ℝ) := measurable_pi_apply T
  have hj := hi.comp (φ:=id) (ψ:=Function.eval T) measurable_id hev
  have hM := hj.map_prod_eq_prod_map_map (hP 0).aemeasurable (obs_meas v 1 T).aemeasurable
  change (bridgeProb BlockPlane).map (fun w => (P 0 w, P 1 w T)) = _
  calc
    _ = ((bridgeProb BlockPlane).map (P 0)).prod ((bridgeProb BlockPlane).map (fun w => P 1 w T)) :=
      hM
    _ = _ := by
      rw [show (fun w => P 1 w T)=(Function.eval T) ∘ P 1 from rfl,
        ← Measure.map_map hev (hP 1),map_normal_path v hv 0,map_normal_path v hv 1,
        Measure.map_map hev measurable_scalarEndpointPath]
      exact congrArg (fun m => ((bridgeProb ℝ).map scalarEndpointPath).prod m)
        (scalar_endpoint_heatLaw (show 0<(T:ℝ) from hT))

def wallPathBelow (N : ℕ) (b : ℝ) (p : ℝ≥0→ℝ) : Prop :=
  ∀ q : ℚ, q∈Icc 0 (N:ℚ) → p (q:ℝ).toNNReal < b

private theorem wallPathBelow_meas (N : ℕ) (b : ℝ) :
    MeasurableSet {p : ℝ≥0→ℝ | wallPathBelow N b p} := by
  simp only [wallPathBelow,ofPred_forall]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply _) measurable_const

private theorem scalarEndpointPath_marked (N : ℕ) (b : ℝ) (w : BridgeSpace ℝ) :
    wallPathBelow N b (scalarEndpointPath w) ↔ rationalWallBelow N b w := by
  constructor <;> intro h q hq
  · have h := h q hq
    simpa [scalarEndpointPath,Real.coe_toNNReal _ (show 0≤(q:ℝ) by exact_mod_cast hq.1)] using h
  · simpa [scalarEndpointPath,Real.coe_toNNReal _ (show 0≤(q:ℝ) by exact_mod_cast hq.1)] using h q hq

open scoped Classical in
/-- Arbitrary joint endpoint tests bounded by one. Both coordinates here
are *increments*, not physical endpoints. The physical endpoint is the
starting point minus that increment in this orthonormal frame. -/
theorem normal_tangent_wall_section (v : Fin 2 → BlockPlane) (hv : Orthonormal ℝ v)
    {N : ℕ} (hN : 0<N) {b : ℝ} (hb : 0<b) {G : ℝ×ℝ→ℝ≥0∞}
    (hG : Measurable G) (hG1 : ∀ z, G z≤1) :
    (∫⁻ w, if wallPathBelow N b (fun s => ⟪motion (s:ℝ) w,v 0⟫_ℝ) then
      G (⟪motion (N:ℝ) w,v 0⟫_ℝ,⟪motion (N:ℝ) w,v 1⟫_ℝ) else 0 ∂bridgeProb BlockPlane) =
    ∫⁻ x in Iic b, ENNReal.ofReal (gaussKernel (N:ℝ) x-gaussKernel (N:ℝ) (2*b-x))*
      ∫⁻ y, G (x,y) ∂gaussMeasure ℝ (N:ℝ) := by
  classical
  let T : ℝ≥0 := N
  have hT : 0<T := Nat.cast_pos.mpr hN
  have := isProbabilityMeasure_gaussMeasure (V:=ℝ) (Nat.cast_pos.mpr hN)
  have : IsProbabilityMeasure (gaussMeasure ℝ (T:ℝ)) := isProbabilityMeasure_gaussMeasure hT
  let H (z : (ℝ≥0→ℝ)×ℝ) := if wallPathBelow N b z.1 then G (z.1 T,z.2) else 0
  have hH : Measurable H := Measurable.ite ((wallPathBelow_meas N b).preimage measurable_fst)
    (hG.comp (((measurable_pi_apply T).comp measurable_fst).prodMk measurable_snd)) measurable_const
  let P := fun w => ((fun s : ℝ≥0 => ⟪motion (s:ℝ) w,v 0⟫_ℝ),⟪motion (T:ℝ) w,v 1⟫_ℝ)
  have hP : Measurable P := (measurable_pi_lambda _ (obs_meas v 0)).prodMk (obs_meas v 1 T)
  let G' := fun x : ℝ => ∫⁻ z, G (x,z) ∂gaussMeasure ℝ (N:ℝ)
  have hG' : Measurable G' := hG.lintegral_prod_right'
  have hG1' (x : ℝ) : G' x≤1 := by
    calc _ ≤ ∫⁻ _z : ℝ, (1:ℝ≥0∞) ∂gaussMeasure ℝ (N:ℝ) := lintegral_mono (fun z => hG1 (x,z))
         _ = 1 := by simp
  change (∫⁻ w, H (P w) ∂bridgeProb BlockPlane) = _
  rw [← lintegral_map hH hP,normal_path_tangent_law v hv hT,lintegral_prod _ hH.aemeasurable,
    lintegral_map hH.lintegral_prod_right' measurable_scalarEndpointPath]
  calc
    _ = ∫⁻ w, if rationalWallBelow N b w then G' (motion N w) else 0 ∂bridgeProb ℝ := by
      apply lintegral_congr
      intro w
      by_cases h : rationalWallBelow N b w <;> simp [H,scalarEndpointPath_marked,h,G',T,scalarEndpointPath]
    _ = _ := scalar_wall_endpoint_section hN hb hG' hG1'

end HearingTetrahedra.GermFormula.BlockAmplitude
