import HearingTetrahedra.CrossMoment.BridgeDurationMaxima
import HearingTetrahedra.CrossMoment.OUBridgeClosedGuard
import HearingTetrahedra.CrossMoment.CanonicalBrownian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Unit-duration readout of the physical killed return
The physical bridge is chosen on the canonical probability space. The only
spatial substitution is x = sqrt(sinh τ) y in dimension two. Its Jacobian
cancels the pinned free-kernel denominator before the regulator is removed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace HearingTetrahedra.CrossMoment.OUDiagonalReading
open OUGaussianKernel BridgeDurationMaxima BridgeReadingTransport BridgeLaw
open OUBridgeCylinder

private def reading (θ : ℝ) := OUBridgeMoment.surv panelLaw (high (direction 0))
  (high (direction (Real.pi-θ))) θ

private def profile (θ τ : ℝ) (z : ℝ×ℝ) := (OUPhysicalTransport.wedge θ).indicator
  (fun y : ℝ×ℝ => Real.exp (-BridgeCorner.regulator τ*(y.1^2+y.2^2))*reading θ y) z

private theorem profile_meas (θ τ : ℝ) : Measurable (profile θ τ) := by
  have hw : MeasurableSet (OUPhysicalTransport.wedge θ) := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt (f := fun _ : ℝ×ℝ => (0:ℝ))
      (g := fun z : ℝ×ℝ => Real.sin θ*z.2-Real.cos θ*z.1) measurable_const (by fun_prop))
  exact ((show Measurable (fun z : ℝ×ℝ => Real.exp (-BridgeCorner.regulator τ*(z.1^2+z.2^2)))
    by fun_prop).mul (OUBridgeMoment.surv_meas (high_meas _) (high_meas _) θ)).indicator hw

private theorem duration_pos {τ : ℝ} (hτ : 0<τ) : 0<Real.sinh τ := by
  rw [← OUBridge.loopTime_exp]; exact div_pos (OUBridge.brownTime_pos (Real.one_lt_exp_iff.mpr hτ)) (Real.exp_pos _)

private theorem exponent_ratio {τ : ℝ} (hτ : 0<τ) :
    (Real.exp τ-1)^2/(4*OUBridge.brownTime (Real.exp τ)) =
      BridgeCorner.regulator τ/Real.sinh τ := by
  let c := Real.exp τ
  let U := OUBridge.brownTime c
  have hc : 0<c := Real.exp_pos _
  have hU : 0<U := OUBridge.brownTime_pos (Real.one_lt_exp_iff.mpr hτ)
  have hT : U/c=Real.sinh τ := OUBridge.loopTime_exp τ
  have hreg : (c-1)^2/(4*c)=BridgeCorner.regulator τ := by
    have h := OUBridge.abelParam_exp τ
    change (c-1)^2/(2*c)=Real.cosh τ-1 at h
    unfold BridgeCorner.regulator
    rw [← h]; field_simp [hc.ne']; ring
  change (c-1)^2/(4*U)=_
  rw [← hT,← hreg]; field_simp [hc.ne',hU.ne']

private theorem prob_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {θ τ : ℝ} (hτ : 0<τ)
    (x : OUGaussianKernel.Plane) (hx : x ∈ OUKilledDyadic.wedge θ) :
    ((Measure.pi fun _ : Fin 2 => P) (OUBridgeClosedGuard.stay (OUBridgeClosedGuard.closedWedge θ) B x τ)).toReal =
      reading θ (x 0/Real.sqrt (Real.sinh τ),x 1/Real.sqrt (Real.sinh τ)) := by
  let T := finish τ
  have eT : (T:ℝ)=Real.sinh τ := finish_val hτ
  have hp : (0:ℝ)<T := eT.symm ▸ duration_pos hτ
  have hT : (0:ℝ≥0)<T := by exact_mod_cast hp
  have hr : 0<Real.sqrt (Real.sinh τ) := Real.sqrt_pos.2 (duration_pos hτ)
  have H := stay_probability hB hT true θ x
  have he : OUBridgeClosedGuard.stay (OUBridgeClosedGuard.closedWedge θ) B x τ =
      BridgeDurationMaxima.stay true B θ x T := by
    ext w
    change (∀ t ∈ Icc (0:ℝ) (Real.sinh τ), _) ↔ ∀ t ∈ Icc (0:ℝ) (T:ℝ), _
    rw [←eT]
    exact Iff.rfl
  rw [he,H,eT]
  let r := Real.sqrt (Real.sinh τ)
  have hw : (x 0/r,x 1/r) ∈ OUPhysicalTransport.wedge θ := by
    refine ⟨div_pos hx.1 hr,?_⟩
    change 0<Real.sin θ*(x 1/r)-Real.cos θ*(x 0/r)
    rw [show Real.sin θ*(x 1/r)-Real.cos θ*(x 0/r)=(Real.sin θ*x 1-Real.cos θ*x 0)/r by ring]
    exact div_pos hx.2 hr
  rw [weak_eq_strict hw]; rfl

/-- Pointwise at all physical positions, including the excluded rays and apex. -/
theorem physical_point {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {θ τ : ℝ} (hθ : 0<θ) (hπ : θ<Real.pi)
    (hτ : 0<τ) (x : OUGaussianKernel.Plane) :
    (OUKilledDyadic.limit θ τ x x).toReal / Real.exp τ = (1/(4*Real.pi*Real.sinh τ))*
      profile θ τ (MeasurableEquiv.finTwoArrow ((Real.sqrt (Real.sinh τ))⁻¹ • x)) := by
  let T := Real.sinh τ
  let r := Real.sqrt T
  have hT : 0<T := duration_pos hτ
  have hr : 0<r := Real.sqrt_pos.2 hT
  have hr2 : r^2=T := Real.sq_sqrt hT.le
  have hw : MeasurableEquiv.finTwoArrow (r⁻¹ • x) ∈ OUPhysicalTransport.wedge θ ↔ x∈OUKilledDyadic.wedge θ :=
    OUWarpedGrid.smul_wedge (inv_pos.mpr hr) θ x
  by_cases hx : x ∈ OUKilledDyadic.wedge θ
  · have hd := OUBridgeClosedGuard.limit_diagonal (Real.sin_pos_of_pos_of_lt_pi hθ hπ) hτ hB x hx
    have hheat : BridgeChainDensity.heat (finish τ) x x=1/(4*Real.pi*T) := by
      simp [BridgeChainDensity.heat,OUBridge.planarDensity,OUGaussianKernel.sq,finish_val hτ,T]
    have hheat0 : 0≤BridgeChainDensity.heat (finish τ) x x := by rw [hheat]; positivity
    have eg : -((Real.exp τ-1)^2)*OUGaussianKernel.sq x/(4*OUBridge.brownTime (Real.exp τ)) =
        -BridgeCorner.regulator τ*((r⁻¹*x 0)^2+(r⁻¹*x 1)^2) := by
      calc
        _ = -((Real.exp τ-1)^2/(4*OUBridge.brownTime (Real.exp τ)))*OUGaussianKernel.sq x := by ring
        _ = _ := by rw [exponent_ratio hτ]; change -(BridgeCorner.regulator τ/T)*OUGaussianKernel.sq x=_
                    rw [←hr2]; unfold OUGaussianKernel.sq; rw [Fin.sum_univ_two]; field_simp [hr.ne']
    rw [hd,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le,
      ENNReal.toReal_ofReal hheat0,hheat,prob_closed hB hτ x hx]
    change _ = (1/(4*Real.pi*T))*profile θ τ (MeasurableEquiv.finTwoArrow (r⁻¹ • x))
    rw [profile,Set.indicator_of_mem (hw.mpr hx),eg]
    change _ = (1/(4*Real.pi*T))*(Real.exp _ * reading θ (r⁻¹*x 0,r⁻¹*x 1))
    rw [show (x 0/Real.sqrt (Real.sinh τ),x 1/Real.sqrt (Real.sinh τ))=(r⁻¹*x 0,r⁻¹*x 1) by
      apply Prod.ext <;> dsimp [r,T] <;> ring]
    have e1 : (MeasurableEquiv.finTwoArrow (r⁻¹ • x)).1 = r⁻¹*x 0 := rfl
    have e2 : (MeasurableEquiv.finTwoArrow (r⁻¹ • x)).2 = r⁻¹*x 1 := rfl
    rw [e1,e2]
    field_simp [(Real.exp_pos τ).ne',hT.ne',Real.pi_pos.ne']
  · have h0 : OUKilledDyadic.limit θ τ x x=0 := by
      unfold OUKilledDyadic.limit; simp only [OUKilledDyadic.killed_left_out hx,iInf_const]
    rw [h0]; change _ = (1/(4*Real.pi*T))*profile θ τ (MeasurableEquiv.finTwoArrow (r⁻¹ • x))
    rw [profile,Set.indicator_of_notMem (fun h => hx (hw.mp h))]; simp

/-- The diagonal value at every positive time, for the fixed canonical joint law of the maxima. -/
theorem diagonal {θ τ : ℝ} (hθ : 0<θ) (hπ : θ<Real.pi) (hτ : 0<τ) :
    (∫ x : OUGaussianKernel.Plane, (OUKilledDyadic.limit θ τ x x).toReal)/Real.exp τ =
      (1/(4*Real.pi))*(∫ z in OUPhysicalTransport.wedge θ, Real.exp
        (-BridgeCorner.regulator τ*(z.1^2+z.2^2))*OUBridgeMoment.surv panelLaw
          (high (direction 0)) (high (direction (Real.pi-θ))) θ z) := by
  obtain ⟨B,hB,_,_,_⟩ := CanonicalBrownian.wiener
  let T := Real.sinh τ
  let r := Real.sqrt T
  let G := fun x : OUGaussianKernel.Plane => profile θ τ (MeasurableEquiv.finTwoArrow x)
  have hT : 0<T := duration_pos hτ
  have hr : 0<r := Real.sqrt_pos.2 hT
  have scale : (∫ x : OUGaussianKernel.Plane, G (r⁻¹ • x)) = T*∫ x : OUGaussianKernel.Plane, G x := by
    have H := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure OUGaussianKernel.Plane) G hr.le
    simpa only [Module.finrank_fin_fun,smul_eq_mul,Real.sq_sqrt hT.le,r] using H
  have changeArea : (∫ x : OUGaussianKernel.Plane, G x) = ∫ z : ℝ×ℝ, profile θ τ z := by
    have H := volume_preserving_finTwoArrow ℝ
    rw [← H.map_eq,integral_map H.measurable.aemeasurable (profile_meas θ τ).aestronglyMeasurable]
  have hw : MeasurableSet (OUPhysicalTransport.wedge θ) := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt (f := fun _ : ℝ×ℝ => (0:ℝ))
      (g := fun z : ℝ×ℝ => Real.sin θ*z.2-Real.cos θ*z.1) measurable_const (by fun_prop))
  calc
    _ = ∫ x : OUGaussianKernel.Plane, (OUKilledDyadic.limit θ τ x x).toReal/Real.exp τ := (integral_div _ _).symm
    _ = ∫ x : OUGaussianKernel.Plane, (1/(4*Real.pi*T))*G (r⁻¹ • x) := integral_congr_ae (ae_of_all _ (physical_point hB hθ hπ hτ))
    _ = (1/(4*Real.pi*T))*(T*∫ z : ℝ×ℝ, profile θ τ z) := by rw [integral_const_mul,scale,changeArea]
    _ = _ := by
      have H : (∫ z : ℝ×ℝ, profile θ τ z) = ∫ z in OUPhysicalTransport.wedge θ,
          Real.exp (-BridgeCorner.regulator τ*(z.1^2+z.2^2))*reading θ z := integral_indicator hw
      rw [H]; change (1/(4*Real.pi*T))*(T*_)= (1/(4*Real.pi))*_
      rw [← mul_assoc]
      congr 1
      field_simp [Real.pi_pos.ne',hT.ne']

end HearingTetrahedra.CrossMoment.OUDiagonalReading
