import HearingTetrahedra.GermFormula.BlockRationalSurvivalGrid
import HearingTetrahedra.CrossMoment.CanonicalBrownian

/-! # Nonnegative endpoint sections and the killed kernel

Unlike an equality of traces, this gives arbitrary observable endpoint
payoffs at almost every starting point. The exceptional starts do not
depend on the observable. The physical clock here has generator Δ. -/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Set Real Filter MeasureTheory ProbabilityTheory
open BridgeLaw hiding Plane
open CrossMoment
open OUGaussianKernel OUCanonicalPaths OUModePath OUKernelSetLaw
open scoped NNReal ENNReal

def brownianWallTime (N : ℕ) : ℝ := log (2*(N:ℝ)+1)/2

theorem brownianWallTime_pos {N : ℕ} (hN : 0<N) : 0<brownianWallTime N := by
  have h : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  exact div_pos (log_pos (by linarith)) (by norm_num)

theorem brownianWallTime_clock (N : ℕ) : OUSupMoment.ouTime (brownianWallTime N)=(N:ℝ≥0) := by
  apply NNReal.eq
  have hN : 0≤(N:ℝ) := Nat.cast_nonneg _
  simp only [OUSupMoment.ouTime,brownianWallTime]
  rw [show 2*(log (2*(N:ℝ)+1)/2)=log (2*(N:ℝ)+1) by ring,exp_log (by positivity)]
  rw [show (2*(N:ℝ)+1-1)/2=(N:ℝ) by ring,Real.coe_toNNReal _ hN]
  rfl

open scoped Classical in
/-- The set-law for nonnegative measurable tests of the *uncontracted*
endpoint, permitting an infinite test value. -/
theorem ou_every_terminal {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    [IsProbabilityMeasure mu] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B mu) (hBm : ∀ t, Measurable (B t))
    {T : ℝ} (hT : 0<T) (th : ℝ) (x : OUGaussianKernel.Plane) (F : OUGaussianKernel.Plane → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, if w ∈ every th (trajectory B x T) then
       F (uncontractedPath B x w (OUSupMoment.ouTime T)) else 0 ∂product mu) =
    ∫⁻ y in OUKilledDyadic.wedge th, OUKilledDyadic.limit th T x y *
      F (fun i => exp T * y i) := by
  classical
  let S := every th (trajectory B x T)
  let E := fun (w : Fin 2 → Ω) => trajectory B x T w 1
  let J := fun y : OUGaussianKernel.Plane => F (fun i => exp T * y i)
  have hJ : Measurable J := hF.comp (measurable_pi_lambda _ (fun i =>
    measurable_const.mul (measurable_pi_apply i)))
  have hS : MeasurableSet S := MeasurableSet.iInter (seen_meas (fun n i =>
    path_meas hBm x T (OUExitLimit.node n i)) th)
  have hE : Measurable E := path_meas hBm x T 1
  have hker : Measurable (OUKilledDyadic.limit th T x) :=
    (OUKilledDyadic.measurable_limit th T).comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ w, S.indicator (fun w => J (E w)) w ∂product mu := by
      apply lintegral_congr; intro w
      by_cases hw : w ∈ S
      · have hw' : w ∈ every th (trajectory B x T) := hw
        simp only [← uncontract_endpoint B x T w,if_pos hw',Set.indicator_of_mem hw,J,E]
      · have hw' : w ∉ every th (trajectory B x T) := hw
        simp only [if_neg hw',Set.indicator_of_notMem hw]
    _ = ∫⁻ w, J (E w) ∂(product mu).restrict S := lintegral_indicator hS _
    _ = ∫⁻ y, J y ∂((product mu).restrict S).map E := (lintegral_map hJ hE).symm
    _ = _ := by
      rw [endpoint_law hB hBm hT th x,lintegral_withDensity_eq_lintegral_mul _ hker hJ]
      rfl

/-- For almost every starting point the endpoint law of the planar motion killed at the walls is given by the kernel. -/
theorem blockWedge_endpoint_sections (D : PlanarBlock) (U : OpticalWindows D)
    {N : ℕ} (hN : 0<N) :
    ∀ᵐ x : BlockPlane ∂volume, ∀ F : OUGaussianKernel.Plane → ℝ≥0∞, Measurable F →
      (∫⁻ w, zeroWedgeSurvival D N x (fun z => F (wallCoords D z.2)) w ∂bridgeProb BlockPlane) =
        ∫⁻ y in OUKilledDyadic.wedge D.theta,
          OUKilledDyadic.limit D.theta (brownianWallTime N) (wallCoords D x) y *
            F (fun i => exp (brownianWallTime N) * y i) := by
  obtain ⟨B,hB,hBm,_,_⟩ := CanonicalBrownian.wiener
  obtain ⟨hθ,_,hπ,_,_⟩ := optical_opening U
  let T := brownianWallTime N
  have hT : 0<T := brownianWallTime_pos hN
  have hclock : OUSupMoment.ouTime T=(N:ℝ≥0) := brownianWallTime_clock N
  have hpaths := rational_iff_ou_grids hB hBm hθ hπ hT hN hclock
  filter_upwards [(wallCoords_preserving D).quasiMeasurePreserving.ae hpaths] with x hx
  intro F hF
  rw [block_rational_survival_lintegral hB.toIsPreBrownianReal hBm D U N x F hF]
  refine Eq.trans (lintegral_congr_ae ?_) (ou_every_terminal hB.toIsPreBrownianReal hBm
    hT D.theta (wallCoords D x) F hF)
  filter_upwards [hx] with w hw
  simp only [hclock]
  classical
  exact if_congr hw rfl rfl

/-- Polar reversible density with the reference Gaussian cancelled only on
the endpoint, not the start. Valid for extended nonnegative observations. -/
theorem polarKernel_lintegral {th T : ℝ} (hθ : 0<th) (hπ : th<π) (hT : 0<T)
    (z : OUHalfStepTrace.PolarPoint) (F : OUGaussianKernel.Plane → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y in OUKilledDyadic.wedge th, OUKilledDyadic.limit th T (OUPhysicalTransport.planeChart z) y *
       F y) =
    ∫⁻ u, ENNReal.ofReal (OUPhysicalTrace.physicalKernel th T (z,u)) *
      F (OUPhysicalTransport.planeChart u) ∂OUProductDensity.wedgeMeasure th := by
  let x := OUPhysicalTransport.planeChart z
  let R := OUKilledTrace.relativeLimit th T x
  have hw : Measurable OUKilledTrace.w := by unfold OUKilledTrace.w weight OUGaussianKernel.sq; fun_prop
  have hlim : Measurable (OUKilledDyadic.limit th T x) :=
    (OUKilledDyadic.measurable_limit th T).comp (measurable_const.prodMk measurable_id)
  have hR : Measurable R := hlim.div hw
  have Rfin (y : OUGaussianKernel.Plane) : R y ≠ ⊤ :=
    ENNReal.div_ne_top (OUKilledDyadic.limit_ne_top th hT x y)
      (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  let hp := OUPhysicalTrace.weighted_chart_preserving hθ hπ
  symm
  calc
    _ = ∫⁻ u, (R (OUPhysicalTransport.planeChart u)) * F (OUPhysicalTransport.planeChart u)
          ∂OUProductDensity.wedgeMeasure th := by
      apply lintegral_congr; intro u
      change ENNReal.ofReal (R _).toReal * _ = _
      rw [ENNReal.ofReal_toReal (Rfin _)]
    _ = ∫⁻ y, R y * F y ∂OUKilledTrace.wedgeWeight th := hp.lintegral_comp (hR.mul hF)
    _ = _ := by
      refine (lintegral_withDensity_eq_lintegral_mul
        (volume.restrict (OUKilledDyadic.wedge th)) hw (hR.mul hF)).trans ?_
      apply lintegral_congr; intro y
      have hy : OUKilledTrace.w y ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
      have hy' : OUKilledTrace.w y ≠ ⊤ := ENNReal.ofReal_ne_top
      dsimp [R,OUKilledTrace.relativeLimit]
      calc
        _ = (OUKilledDyadic.limit th T x y / OUKilledTrace.w y * OUKilledTrace.w y) * F y := by ac_rfl
        _ = _ := by rw [ENNReal.div_mul_cancel hy hy']

end HearingTetrahedra.GermFormula.BlockAmplitude
