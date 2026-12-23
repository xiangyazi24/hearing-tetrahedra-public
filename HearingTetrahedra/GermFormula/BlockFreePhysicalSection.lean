import HearingTetrahedra.GermFormula.BlockOpticalWallDistances
import HearingTetrahedra.GermFormula.BlockWallFrameSections

/-! # The free planar endpoint section in the physical optical normalization -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory Module InnerProductGeometry BridgeLaw
open scoped ENNReal InnerProductSpace

/-- Endpoint law before translating by the physical starting point. -/
theorem plane_endpoint_heatLaw {T : ℝ} (hT : 0<T) :
    (bridgeProb BlockPlane).map (motion T) = gaussMeasure BlockPlane T := by
  have := isProbabilityMeasure_gaussMeasure (V:=BlockPlane) hT
  have eqf : motion (V:=BlockPlane) T = (Function.eval (0:Fin 1)) ∘ elapsedIncrement T 1 := by
    funext w
    simp [elapsedIncrement,Function.eval,motion_zero]
  rw [eqf,← Measure.map_map (measurable_pi_apply _) (measurable_elapsedIncrement _ _),
    map_elapsedIncrement hT, (measurePreserving_eval (fun _ : Fin 1 => gaussMeasure BlockPlane T) 0).map_eq]

/-- The translated terminal variable is the physical endpoint. -/
theorem plane_endpoint_section {T : ℝ} (hT : 0<T) (x : BlockPlane)
    {F : BlockPlane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, F (x-motion T w) ∂bridgeProb BlockPlane) =
      ∫⁻ y, gaussDensity T (x-y)*F y := by
  let G := fun z : BlockPlane => F (x-z)
  have hG : Measurable G := hF.comp (measurable_const.sub measurable_id)
  change (∫⁻ w, G (motion T w) ∂bridgeProb BlockPlane) = _
  rw [← lintegral_map hG (measurable_motion _),plane_endpoint_heatLaw hT,
    gaussMeasure,lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussDensity _) hG]
  let K := fun y : BlockPlane => gaussDensity T (x-y)*F y
  have hK : Measurable K :=
    ((measurable_gaussDensity T).comp (measurable_const.sub measurable_id)).mul hF
  have he : MeasurableEmbedding (fun y : BlockPlane => x-y) :=
    (Homeomorph.subLeft x).isClosedEmbedding.measurableEmbedding
  have hp := (Measure.measurePreserving_sub_left volume x).lintegral_comp_emb he K
  simpa [K,G] using hp

/-- The unreflected angular image is the Cartesian free kernel on the
marked half-space, including the physical 1/(4 pi t) prefactor. -/
theorem physicalFreeImage_eq_gauss (D : PlanarBlock) (n : ℕ) {x y : BlockPlane}
    (hx : 0<⟪D.a,x⟫_ℝ) (hy : 0<⟪D.a,y⟫_ℝ) :
    physicalFreeImage D n x y = gaussKernel (n:ℝ) (x-y) := by
  obtain ⟨hx₀,hx₁⟩ := wallCoords_angle D x hx
  obtain ⟨hy₀,hy₁⟩ := wallCoords_angle D y hy
  have hfin : Module.finrank ℝ BlockPlane=2 := by simp [BlockPlane,Coordinates]
  unfold physicalFreeImage physicalAngularImage gaussKernel
  rw [hfin,norm_sub_sq_real,wallCoords_dot D,hx₀,hx₁,hy₀,hy₁,cos_sub]
  norm_num only [Nat.cast_ofNat,show (-(2:ℝ)/2)= -1 by norm_num,Real.rpow_neg_one]
  rw [mul_assoc,← exp_add,one_div]
  congr 2; ring

/-- This is the exact free field required by `BlockFourEndpointLaws`.
Tests need only be supported on the named local endpoint window. -/
theorem block_free_optical_section (D : PlanarBlock) (U : OpticalWindows D)
    {n : ℕ} (hn : 0<n) (x : BlockPlane) {g : BlockPlane→ℝ≥0∞}
    (hg : Measurable g) (hg0 : ∀ y, y∉localEndpoints D U n x → g y=0) :
    (∫⁻ w, zeroFreeTest D n x (fun z => g z.2) w ∂bridgeProb BlockPlane) =
      ∫⁻ y, ENNReal.ofReal (physicalFreeImage D n x y)*g y := by
  rw [show (fun w => zeroFreeTest D n x (fun z => g z.2) w)=
    (fun w => g (x-motion (n:ℝ) w)) from rfl,plane_endpoint_section (Nat.cast_pos.mpr hn) x hg]
  apply lintegral_congr
  intro y
  by_cases hc : y ∈ localEndpoints D U n x
  · have h : crossingCut D U n x y := hc
    rcases h with ⟨_,_,_,_,hxa,_,hya,_,_,_⟩
    rw [physicalFreeImage_eq_gauss D n hxa hya]
    rfl
  · simp [hg0 y hc]

end HearingTetrahedra.GermFormula.BlockAmplitude
