import HearingTetrahedra.GermFormula.PlanarFrame
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Physical radius and angle in the orthonormal wedge chart
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set Filter InnerProductGeometry
open CrossMoment
open scoped InnerProductSpace ENNReal

/-- The point with radius and angle (rather than squared
radius divided by two). -/
def blockRadiusChart (D : PlanarBlock) (r p : ℝ) : BlockPlane :=
  blockPlaneChart D (r^2/2,p)

theorem blockRadiusChart_coords (D : PlanarBlock) {r : ℝ} (hr : 0≤r) (p : ℝ) :
    wallCoords D (blockRadiusChart D r p) 0 = r*sin p ∧
      wallCoords D (blockRadiusChart D r p) 1 = r*cos p := by
  unfold blockRadiusChart blockPlaneChart
  rw [MeasurableEquiv.apply_symm_apply]
  change sqrt (2*(r^2/2))*sin p = _ ∧ sqrt (2*(r^2/2))*cos p = _
  rw [show 2*(r^2/2)=r^2 by ring,sqrt_sq hr]
  exact ⟨rfl,rfl⟩

theorem blockRadiusChart_norm (D : PlanarBlock) {r : ℝ} (hr : 0≤r) (p : ℝ) :
    ‖blockRadiusChart D r p‖ = r := by
  obtain ⟨h₀,h₁⟩ := blockRadiusChart_coords D hr p
  apply (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).mp
  rw [wallCoords_norm_sq D,h₀,h₁,mul_pow,mul_pow]
  nlinarith [congrArg (fun u : ℝ => r^2*u) (sin_sq_add_cos_sq p)]

theorem blockRadiusChart_angle (D : PlanarBlock) {r p : ℝ} (hr : 0<r)
    (hp : 0≤p) (hpπ : p≤π) :
    angle D.wall (blockRadiusChart D r p) = p := by
  have h₁ := (blockRadiusChart_coords D hr.le p).2
  rw [InnerProductGeometry.angle,D.wall_unit,one_mul,blockRadiusChart_norm D hr.le,
    ← wallCoords_one D,h₁, mul_comm r, mul_div_cancel_right₀ _ hr.ne']
  exact arccos_cos hp hpπ

/-- The polar coordinates recover both physical radii and both angles
when the chart is used. -/
theorem endpointPolar_chart (D : PlanarBlock) {r s p q : ℝ}
    (hr : 0<r) (hs : 0<s) (hp : 0≤p) (hpπ : p≤π)
    (hq : 0≤q) (hqπ : q≤π) :
    endpointPolar D (blockRadiusChart D r p,blockRadiusChart D s q) = (r,s,p,q) := by
  simp only [endpointPolar,blockRadiusChart_norm D hr.le,blockRadiusChart_norm D hs.le,
    blockRadiusChart_angle D hr hp hpπ,blockRadiusChart_angle D hs hq hqπ]

/-- The first coordinate is positive in the physical first
half-space, so the sine of the unsigned wall angle has the correct sign. -/
theorem wallCoords_angle (D : PlanarBlock) (v : BlockPlane) (hv : 0<⟪D.a,v⟫_ℝ) :
    wallCoords D v 0 = ‖v‖*sin (angle D.wall v) ∧
      wallCoords D v 1 = ‖v‖*cos (angle D.wall v) := by
  have hv₀ := (first_wall_iff D v).mp hv
  have hn : 0<‖v‖ := by
    apply norm_pos_iff.mpr
    intro hz
    rw [hz,inner_zero_right] at hv
    exact (lt_irrefl (0:ℝ)) hv
  have hcos := cos_angle_mul_norm_mul_norm D.wall v
  rw [D.wall_unit,one_mul,← wallCoords_one D] at hcos
  have h₁ : wallCoords D v 1 = ‖v‖*cos (angle D.wall v) := by rw [← hcos]; ring
  have hsq := wallCoords_norm_sq D v
  rw [h₁,mul_pow] at hsq
  have hsin : 0≤ sin (angle D.wall v) :=
    sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)
  refine ⟨(pow_left_inj₀ hv₀.le (mul_nonneg hn.le hsin) two_ne_zero).mp ?_,h₁⟩
  rw [mul_pow]
  nlinarith [congrArg (fun u : ℝ => ‖v‖^2*u) (sin_sq_add_cos_sq (angle D.wall v))]

/-- The ordinary cosine expression of the longitudinal tilt, with the
correct physical angular branch. -/
theorem dot_blockRadiusChart (D : PlanarBlock) (v : BlockPlane)
    (hv : 0<⟪D.a,v⟫_ℝ) {r : ℝ} (hr : 0≤r) (p : ℝ) :
    ⟪v,blockRadiusChart D r p⟫_ℝ =
      ‖v‖*r*cos (p-angle D.wall v) := by
  obtain ⟨h₀,h₁⟩ := wallCoords_angle D v hv
  obtain ⟨hx,hy⟩ := blockRadiusChart_coords D hr p
  rw [wallCoords_dot D,h₀,h₁,hx,hy,cos_sub]
  ring

/-- The radius-square change's volume derivative. -/
private def radiusDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.toSpanSingleton ℝ p.1).prodMap (ContinuousLinearMap.id ℝ ℝ)

private theorem radiusSquare_deriv (p : ℝ × ℝ) :
    HasFDerivAt OUPhysicalTransport.radialSquare (radiusDerivative p) p := by
  have h : HasDerivAt (fun r : ℝ => r^2/2) p.1 p.1 := by
    refine HasDerivAt.congr_deriv (f := fun r:ℝ => r^2/2) ((hasDerivAt_pow 2 p.1).div_const 2) ?_
    norm_num
  have e : ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp
  have H := h.hasFDerivAt.prodMap p (hasDerivAt_id p.2).hasFDerivAt
  rw [e] at H
  exact H

private theorem radiusDerivative_det (p : ℝ × ℝ) : (radiusDerivative p).det = p.1 := by
  change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℝ p.1).toLinearMap.prodMap
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = p.1
  rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]
  exact ContinuousLinearMap.det_toSpanSingleton p.1

private theorem radiusSquare_inj (θ : ℝ) :
    InjOn OUPhysicalTransport.radialSquare (OUPhysicalTransport.strip θ) := by
  intro p hp q hq he
  have h₁ : p.1^2/2 = q.1^2/2 := (congrArg Prod.fst he :)
  have h₂ : p.2=q.2 := (congrArg Prod.snd he :)
  have hs : p.1^2 = q.1^2 := by linarith
  exact Prod.ext ((sqrt_sq hp.1.le).symm.trans
    ((congrArg sqrt hs).trans (sqrt_sq hq.1.le))) h₂

private theorem radiusSquare_image (θ : ℝ) :
    OUPhysicalTransport.radialSquare '' OUPhysicalTransport.strip θ = OUPhysicalTransport.strip θ := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨show (0:ℝ) < q.1^2/2 from half_pos (sq_pos_of_pos hq.1),hq.2⟩
  · intro hp
    have h : 0<2*p.1 := mul_pos (by norm_num) hp.1
    refine ⟨(sqrt (2*p.1),p.2),⟨sqrt_pos.2 h,hp.2⟩,Prod.ext ?_ rfl⟩
    change (sqrt (2*p.1))^2/2=p.1
    rw [sq_sqrt h.le]; ring

/-- The physical wedge Lebesgue integral in actual-radius coordinates.
The radius factor is present even though the killed mode kernel uses
the squared-radius coordinates internally. -/
theorem blockRadius_lintegral (D : PlanarBlock) (U : OpticalWindows D)
    (g : BlockPlane → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in {x : BlockPlane | 0 < ⟪D.a,x⟫_ℝ ∧ 0 < ⟪D.b,x⟫_ℝ}, g x) =
      ∫⁻ p in OUPhysicalTransport.strip D.theta,
        ENNReal.ofReal p.1 * g (blockRadiusChart D p.1 p.2) := by
  have hpres := blockPlaneChart_preserving D U
  rw [← hpres.map_eq,lintegral_map hg hpres.measurable]
  have hm : MeasurableSet (OUPhysicalTransport.strip D.theta) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have harea : OUHalfStepTrace.polarArea D.theta =
      volume.restrict (OUPhysicalTransport.strip D.theta) := by
    unfold OUHalfStepTrace.polarArea OUProductDensity.angle OUPhysicalTransport.strip
    rw [Measure.prod_restrict]
    rfl
  rw [harea]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun p _ => (radiusSquare_deriv p).hasFDerivWithinAt) (radiusSquare_inj D.theta)
    (fun p => g (blockPlaneChart D p))
  rw [radiusSquare_image] at h
  refine h.trans (setLIntegral_congr_fun hm fun p hp => ?_)
  rw [radiusDerivative_det,abs_of_pos hp.1]
  rfl

end HearingTetrahedra.GermFormula.BlockAmplitude
