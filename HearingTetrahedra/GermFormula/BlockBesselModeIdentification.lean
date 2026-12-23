import HearingTetrahedra.GermFormula.BlockBesselRadialAction

/-! # Off-diagonal identification of the wedge kernel

This is section uniqueness in the complete sine/Laguerre basis. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Set Real Filter MeasureTheory ProbabilityTheory
open BridgeLaw hiding Plane
open CrossMoment
open OUProductDensity OUProductBasis OUHalfStepTrace OUPolynomial OUGaussianKernel
open scoped BigOperators ENNReal

private theorem inner_angle_action {th a b : ℝ} (hth : 0<th) (hπ : th<π)
    (ha : 0<a) (hb : 0<b) (p : PolarPoint) (hp : 0<p.1) (y : ℝ) (hy : 0<y)
    (k j : ℕ) :
    (∫ q, regularOUSection th a b (p,(y,q))*mode th k j (y,q) ∂angle th) =
      (exp (-(a^2*(p.1+y))/b)/b) * regularCoefficient (order th k)
        (2*a*sqrt p.1*sqrt y/b) * radialPart (order th k) j y * angularPart th k p.2 := by
  let z := 2*a*sqrt p.1*sqrt y/b
  let C := 2/(th*b)*exp (-(a^2*(p.1+y))/b)*radialPart (order th k) j y
  have h (q : ℝ) : regularOUSection th a b (p,(y,q))*mode th k j (y,q) =
      C*(regularSineSum (π/th) z p.2 q*angularPart th k q) := by
    dsimp [regularOUSection,C,z,mode];ring
  simp_rw [h,integral_const_mul,regularSineSum_sine_test hth hπ (show 0<z by dsimp [z];positivity)]
  dsimp [C,z]
  field_simp [hth.ne',hb.ne']

private theorem gamma0_integral (F : ℝ→ℝ) :
    (∫ y, F y ∂gammaWeight 0)=∫ y in Ioi (0:ℝ), exp (-y)*F y := by
  unfold gammaWeight
  rw [integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioi;intro y _
  simp only [rpow_zero,one_mul,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]

/-- The Bessel section multiplies each eigenmode by its eigenvalue. -/
theorem regularOUSection_mode {th a b : ℝ} (hth : 0<th) (hπ : th<π)
    (ha : 0<a) (hb : 0<b) (hbc : b+a^2=1) (k j : ℕ) :
    ∀ᵐ p ∂wedgeMeasure th,
    (∫ q, regularOUSection th a b (p,q)*mode th k j q ∂wedgeMeasure th) =
      a^(order th k)*(a^2)^j*mode th k j p := by
  have : IsFiniteMeasure (gammaWeight 0) := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ)≠0)).mp
    simpa using gammaWeight_exp (m:=0) (t:=0) (by norm_num) (by norm_num)
  have : IsFiniteMeasure (angle th) :=
    ⟨by rw [Measure.restrict_apply_univ];exact measure_Ioo_lt_top⟩
  filter_upwards [regularOUSection_memLp hth hπ ha hb,wedgeMeasure_radial_pos th] with p hL hp
  have HM : Integrable (fun q : ℝ×ℝ => regularOUSection th a b (p,q)*mode th k j q)
      ((gammaWeight 0).prod (angle th)) := hL.integrable_mul (mode_memLp hth k j)
  change (∫ q : ℝ×ℝ, regularOUSection th a b (p,q)*mode th k j q ∂(gammaWeight 0).prod (angle th))=_
  rw [integral_prod _ HM,gamma0_integral]
  let m := order th k
  let r := fun y => (exp (-(a^2*p.1)/b)/b)*exp (-y/b) *
      regularCoefficient m (2*a*sqrt p.1*sqrt y/b)*radialPart m j y
  calc
    _ = ∫ y in Ioi (0:ℝ), angularPart th k p.2*r y := by
      apply setIntegral_congr_fun measurableSet_Ioi;intro y hy
      beta_reduce
      rw [inner_angle_action hth hπ ha hb p hp y hy k j]
      have hphase : -y + -(a^2*(p.1+y))/b= -(a^2*p.1)/b + -y/b := by
        field_simp [hb.ne']
        nlinarith [congrArg (fun t:ℝ => t*y) hbc]
      have he := congrArg exp hphase
      simp only [exp_add] at he
      dsimp [r,m]
      linear_combination (regularCoefficient (order th k) (2*a*sqrt p.1*sqrt y/b) *
        radialPart (order th k) j y * angularPart th k p.2/b)*he
    _ = _ := by
      rw [integral_const_mul]
      have he := radialMode_action ha hb hp (order_admissible hth k) hbc j
      change angularPart th k p.2*(∫ y in Ioi (0:ℝ),r y)=_
      rw [show (∫ y in Ioi (0:ℝ),r y)=a^m*(a^2)^j*radialPart m j p.1 from he]
      dsimp [mode,m];ring

/-- The contraction factor of the Ornstein--Uhlenbeck motion. -/
def ouContraction (T : ℝ) := exp (-T)
/-- One minus the square of the contraction factor. -/
def ouVariance (T : ℝ) := 1-(ouContraction T)^2

/-- The variance is positive at positive times. -/
theorem ouVariance_pos {T : ℝ} (hT : 0<T) : 0<ouVariance T := by
  have h := exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
  exact OUGaussianKernel.variance_pos (exp_pos _) h

/-- The action on a mode is an expectation over the paths. A single canonical real Brownian realization gives the action on the eigenmodes. -/
theorem regularOUSection_eq_physicalKernel {th T : ℝ} (ht : 0<th) (hπ : th<π)
    (hT : 0<T) :
    ∀ᵐ p ∂wedgeMeasure th, (fun q => regularOUSection th (ouContraction T) (ouVariance T) (p,q))
      =ᵐ[wedgeMeasure th] fun q => OUPhysicalTrace.physicalKernel th T (p,q) := by
  obtain ⟨B,hB,hBm,_,_⟩ := CanonicalBrownian.wiener
  have ha : 0<ouContraction T := exp_pos _
  have hb := ouVariance_pos hT
  apply kernelSection_eq_of_mode_integrals hB hBm ht hπ hT _
    (regularOUSection_memLp ht hπ ha hb)
  intro s
  have hbc : ouVariance T+(ouContraction T)^2=1 := by unfold ouVariance;ring
  filter_upwards [regularOUSection_mode ht hπ ha hb hbc s.1 s.2] with p h
  rw [h]
  congr 1
  rw [ouContraction,← Real.exp_mul,←pow_mul,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  unfold modeRate
  push_cast;ring

/-- Survival for arbitrary physical endpoint tests paired with the
explicit off-diagonal Bessel section at almost every unweighted polar start. -/
theorem blockWedge_regularOU_pairing (D : PlanarBlock) (U : OpticalWindows D)
    {N : ℕ} (hN : 0<N) :
    let T := brownianWallTime N
    ∀ᵐ p ∂polarArea D.theta, ∀ F : OUGaussianKernel.Plane → ℝ≥0∞, Measurable F →
      (∫⁻ w, zeroWedgeSurvival D N (blockPlaneChart D p)
        (fun z => F (wallCoords D z.2)) w ∂bridgeProb BlockPlane) =
       ∫⁻ q, ENNReal.ofReal (regularOUSection D.theta (ouContraction T) (ouVariance T) (p,q)) *
          F (fun i => exp T * OUPhysicalTransport.planeChart q i) ∂wedgeMeasure D.theta := by
  dsimp only
  let T := brownianWallTime N
  obtain ⟨ht,_,hπ,_,_⟩ := optical_opening U
  have hT := brownianWallTime_pos hN
  have hac : polarArea D.theta ≪ wedgeMeasure D.theta := by
    rw [wedgeMeasure_eq_density]
    exact withDensity_absolutelyContinuous' (by fun_prop) (.of_forall
      (fun z => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'))
  have hn := blockWedge_endpoint_sections D U hN
  have hn' := (blockPlaneChart_preserving D U).quasiMeasurePreserving.ae
    ((Measure.restrict_le_self : volume.restrict _ ≤ (volume : Measure BlockPlane)).absolutelyContinuous.ae_le hn)
  filter_upwards [hn',hac.ae_le (regularOUSection_eq_physicalKernel ht hπ hT)] with p hp he
  intro F hF
  let G := fun y : OUGaussianKernel.Plane => F (fun i => exp T*y i)
  have hG : Measurable G := hF.comp (measurable_pi_lambda _ (fun i =>
    measurable_const.mul (measurable_pi_apply i)))
  rw [hp F hF]
  change (∫⁻ y in OUKilledDyadic.wedge D.theta,
      OUKilledDyadic.limit D.theta T (wallCoords D (blockPlaneChart D p)) y * G y)=_
  rw [show wallCoords D (blockPlaneChart D p)=OUPhysicalTransport.planeChart p from
    (wallCoords D).apply_symm_apply _,polarKernel_lintegral ht hπ hT p G hG]
  apply lintegral_congr_ae
  filter_upwards [he] with q hq
  rw [←hq]

end HearingTetrahedra.GermFormula.BlockAmplitude
