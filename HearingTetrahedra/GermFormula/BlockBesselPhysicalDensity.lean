import HearingTetrahedra.GermFormula.BlockBesselModeIdentification
import HearingTetrahedra.GermFormula.BlockAngularMeasurable
import HearingTetrahedra.GermFormula.PlanarPolar

/-! # From the killed OU section to the Brownian density in area coordinates

The end radius variable is squared radius divided by two. Its Jacobian is
the square of the OU contraction, not the contraction. The full kernel
identity is only asserted off a null set of angles. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Filter Set MeasureTheory InnerProductGeometry
open CrossMoment
open OUProductDensity OUHalfStepTrace
open scoped ENNReal RealInnerProductSpace

/-- Multiplication of the first polar coordinate by a constant. -/
def radialScale (c : ℝ) (q : PolarPoint) : PolarPoint := (c*q.1,q.2)

/-- Polar area is Lebesgue measure restricted to the strip of the wedge. -/
theorem polarArea_as_restrict (th : ℝ) :
    polarArea th = volume.restrict (OUPhysicalTransport.strip th) := by
  unfold polarArea OUProductDensity.angle OUPhysicalTransport.strip
  rw [Measure.prod_restrict]
  rfl

/-- The change of variables for a radial dilation. -/
theorem radialScale_lintegral {c : ℝ} (hc : 0<c) (th : ℝ) (F : PolarPoint → ℝ≥0∞) :
    (∫⁻ u,F u ∂polarArea th) =
      ∫⁻ q, ENNReal.ofReal c*F (radialScale c q) ∂polarArea th := by
  let A : PolarPoint →L[ℝ] PolarPoint :=
    (ContinuousLinearMap.toSpanSingleton ℝ c).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hd : A.det=c := by
    change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℝ c).toLinearMap.prodMap
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ))=_
    rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]
    exact ContinuousLinearMap.det_toSpanSingleton c
  have H (q : PolarPoint) : HasFDerivAt (radialScale c) A q := by
    have HR : HasDerivAt (fun u : ℝ => c*u) c q.1 := by
      simpa using (hasDerivAt_id q.1).const_mul c
    exact HR.hasFDerivAt.prodMap q (hasFDerivAt_id q.2)
  have hij : InjOn (radialScale c) (OUPhysicalTransport.strip th) := by
    intro q _ u _ h
    have h₁ : c*q.1=c*u.1 := (congrArg Prod.fst h :)
    have h₂ : q.2=u.2 := (congrArg Prod.snd h :)
    exact Prod.ext (mul_left_cancel₀ hc.ne' h₁) h₂
  have him : radialScale c '' OUPhysicalTransport.strip th=OUPhysicalTransport.strip th := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩;exact ⟨mul_pos hc hq.1,hq.2⟩
    · intro hp;exact ⟨(p.1/c,p.2),⟨div_pos hp.1 hc,hp.2⟩,
        Prod.ext (by change c*(p.1/c)=p.1;field_simp) rfl⟩
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (show MeasurableSet (OUPhysicalTransport.strip th) from measurableSet_Ioi.prod measurableSet_Ioo)
    (fun p _ => (H p).hasFDerivWithinAt) hij F
  simpa only [polarArea_as_restrict,him,hd,abs_of_pos hc] using h

/-- A radial dilation preserves properties that hold almost everywhere. -/
theorem radialScale_ae {th c : ℝ} (hc : 0<c) {P : PolarPoint → Prop}
    (_hP : MeasurableSet {u | P u}) (h : ∀ᵐ u ∂polarArea th,P u) :
    ∀ᵐ q ∂polarArea th,P (radialScale c q) := by
  let μ := polarArea th
  have hm : Measurable (radialScale c) := (measurable_const.mul measurable_fst).prodMk measurable_snd
  have hp : MeasurePreserving (radialScale c) (ENNReal.ofReal c • μ) μ := by
    refine ⟨hm,Measure.ext_of_lintegral _ fun g hg => ?_⟩
    rw [lintegral_map hg hm,lintegral_smul_measure,smul_eq_mul,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (radialScale_lintegral hc th g).symm
  have h' := hp.quasiMeasurePreserving.ae h
  simpa [ae_iff,Measure.smul_apply,ENNReal.ofReal_pos.mpr hc |>.ne',smul_eq_mul] using h'

/-- The variance at the time that corresponds to the Brownian time `N`. -/
theorem brownianClock_variance {N : ℕ} (hN : 0<N) :
    ouVariance (brownianWallTime N)=2*(N:ℝ)*(ouContraction (brownianWallTime N))^2 := by
  have e : (ouContraction (brownianWallTime N))^2=(2*(N:ℝ)+1)⁻¹ := by
    unfold ouContraction brownianWallTime
    rw [sq,←exp_add,show -(log (2*(N:ℝ)+1)/2)+ -(log (2*(N:ℝ)+1)/2)= -log (2*(N:ℝ)+1) by ring,
      exp_neg,exp_log (by positivity)]
  unfold ouVariance
  rw [e];field_simp [show 2*(N:ℝ)+1≠0 by positivity];ring

/-- The norm and the angle of a point in the polar chart. -/
theorem chart_norm_angle (D : PlanarBlock) {th : ℝ} (hπ : th<π) {p : PolarPoint}
    (hp : p∈OUPhysicalTransport.strip th) :
    ‖blockPlaneChart D p‖=sqrt (2*p.1) ∧ angle D.wall (blockPlaneChart D p)=p.2 := by
  have hpos : 0<2*p.1 := mul_pos (by norm_num) hp.1
  have e : blockPlaneChart D p=blockRadiusChart D (sqrt (2*p.1)) p.2 := by
    unfold blockRadiusChart;rw [sq_sqrt hpos.le,show 2*p.1/2=p.1 by ring]
  rw [e]
  exact ⟨blockRadiusChart_norm D (sqrt_nonneg _) _,blockRadiusChart_angle D
    (sqrt_pos.mpr hpos) hp.2.1.le (hp.2.2.trans hπ).le⟩

private theorem scalar_section {th x y a b n p q : ℝ}
    (ht : 0<th) (hx : 0<x) (hy : 0<y) (ha : 0<a) (hb : 0<b)
    (hn : 0<n) (hbc : b+a^2=1) (hbn : b=2*n*a^2)
    (hang : blockAngularKernel th (sqrt (2*x)*sqrt (2*y)/(2*n)) p q =
      (4*π/th)*regularSineSum (π/th) (sqrt (2*x)*sqrt (2*y)/(2*n)) p q) :
    a^2*exp (-(a^2*y))*regularOUSection th a b ((x,p),radialScale (a^2) (y,q)) =
      (1/(4*π*n))*exp (-((sqrt (2*x))^2+(sqrt (2*y))^2)/(4*n)) *
       blockAngularKernel th (sqrt (2*x)*sqrt (2*y)/(2*n)) p q := by
  have ex : - (a^2*y)+ -(a^2*(x+a^2*y))/b= -(2*x+2*y)/(4*n) := by
    calc
      _ = -(a^2*x+a^2*y*(b+a^2))/b := by field_simp [hb.ne'];ring
      _ = -(2*x+2*y)/(4*n) := by rw [hbc,hbn];field_simp [ha.ne',hn.ne'];ring
  have ea : 2*a*sqrt x*sqrt (a^2*y)/b=sqrt (2*x)*sqrt (2*y)/(2*n) := by
    rw [sqrt_mul (sq_nonneg _),sqrt_sq ha.le,sqrt_mul (by norm_num : (0:ℝ)≤2),
      sqrt_mul (by norm_num : (0:ℝ)≤2),hbn]
    field_simp [ha.ne',hn.ne']
    ring_nf
    norm_num
  have ep : a^2*(2/(th*b))=(1/(4*π*n))*(4*π/th) := by
    rw [hbn];field_simp [ht.ne',ha.ne',hn.ne',pi_ne_zero]
  unfold regularOUSection radialScale
  dsimp only
  rw [ea,hang,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have he := congrArg exp ex
  rw [exp_add] at he
  calc
    _ = (a^2*(2/(th*b)))*(exp (-(a^2*y))*exp (-(a^2*(x+a^2*y))/b))*
      regularSineSum _ _ _ _ := by ring
    _ = _ := by rw [he,ep];ring

/-- At a positive radius the angular kernel is its sine series at almost every angle. -/
theorem blockAngularKernel_ae_regular (hcoeff : BlockAngularCoefficientIdentity)
    {th z p : ℝ} (ht : 0<th) (ht' : π<2*th) (hπ : th<π) (hz : 0<z) (hp : 0≤p) (hp' : p≤th) :
    ∀ᵐ q ∂OUProductDensity.angle th, blockAngularKernel th z p q =
      (4*π/th)*regularSineSum (π/th) z p q := by
  have hv : Measurable (fun q : ℝ => ((z,p,q) : ℝ×ℝ×ℝ)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm := (blockAngularKernel_joint_measurable th).comp hv
  simp only [Function.comp_def] at hm
  have : IsFiniteMeasure (OUProductDensity.angle th) :=
    ⟨by rw [Measure.restrict_apply_univ];exact measure_Ioo_lt_top⟩
  have hL : MemLp (fun q => blockAngularKernel th z p q) 2 (OUProductDensity.angle th) :=
    MemLp.of_bound hm.aestronglyMeasurable _ (.of_forall (blockAngularKernel_bound ht hz.le p))
  exact angularSection_eq_regular ht hπ hz p _ hL (fun k => by
    simpa only [angularPart_order] using blockAngularKernel_sine_test hcoeff ht' hπ hz hp hp' k)

/-- The density comparison at one end point whose angle is not exceptional. -/
theorem regularBrownian_point (D : PlanarBlock) (U : OpticalWindows D) {N : ℕ} (hN : 0<N)
    {p q : PolarPoint} (hp : p∈OUPhysicalTransport.strip D.theta)
    (hq : q∈OUPhysicalTransport.strip D.theta)
    (h : blockAngularKernel D.theta (sqrt (2*p.1)*sqrt (2*q.1)/(2*(N:ℝ))) p.2 q.2 =
      (4*π/D.theta)*regularSineSum (π/D.theta) (sqrt (2*p.1)*sqrt (2*q.1)/(2*(N:ℝ))) p.2 q.2) :
    let T := brownianWallTime N
    let a := ouContraction T
    let b := ouVariance T
    a^2*exp (-(a^2*q.1))*regularOUSection D.theta a b (p,radialScale (a^2) q) =
      physicalWedgeImage D N (blockPlaneChart D p) (blockPlaneChart D q) := by
  intro T a b
  obtain ⟨ht,_,hπ,_,_⟩ := optical_opening U
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  obtain ⟨hr,hp'⟩ := chart_norm_angle D hπ hp
  obtain ⟨hs,hq'⟩ := chart_norm_angle D hπ hq
  unfold physicalWedgeImage brownianWedgeFormula
  rw [hr,hs,hp',hq']
  have hb : b=1-a^2 := rfl
  exact scalar_section ht hp.1 hq.1 (exp_pos _) (ouVariance_pos (brownianWallTime_pos hN)) hN'
    (show b+a^2=1 by rw [hb];ring) (brownianClock_variance hN) h

/-- The set of end points where the two densities agree is measurable. -/
theorem regularBrownian_measurableSet (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ)
    (p : PolarPoint) (a b : ℝ) :
    MeasurableSet {q : PolarPoint |
      a^2*exp (-(a^2*q.1))*regularOUSection D.theta a b (p,radialScale (a^2) q) =
        physicalWedgeImage D N (blockPlaneChart D p) (blockPlaneChart D q)} := by
  have h₁ : Measurable (fun q : PolarPoint => a^2*exp (-(a^2*q.1))) := by fun_prop
  have h₂ : Measurable (fun q : PolarPoint => (p,radialScale (a^2) q)) :=
    measurable_const.prodMk ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have h₃ := (measurable_regularOUSection D.theta a b).comp h₂
  have h₄ : Measurable (fun q : PolarPoint => ((blockPlaneChart D p,blockPlaneChart D q) : EndpointPair)) :=
    measurable_const.prodMk (blockPlaneChart_preserving D U).measurable
  have h₅ := (physicalWedgeImage_measurable D N).comp h₄
  simp only [Function.comp_def] at h₃ h₅
  exact measurableSet_eq_fun (h₁.mul h₃) h₅

/-- The sine tests fix the two-wall kernel at each positive radius and
at almost every final angle. -/
theorem regularBrownian_density (hcoeff : BlockAngularCoefficientIdentity)
    (D : PlanarBlock) (U : OpticalWindows D) {N : ℕ} (hN : 0<N)
    {p : PolarPoint} (hp : p∈OUPhysicalTransport.strip D.theta) :
    let T := brownianWallTime N
    let a := ouContraction T
    let b := ouVariance T
    ∀ᵐ q ∂polarArea D.theta,
      a^2*exp (-(a^2*q.1))*regularOUSection D.theta a b (p,radialScale (a^2) q) =
        physicalWedgeImage D N (blockPlaneChart D p) (blockPlaneChart D q) := by
  intro T a b
  obtain ⟨ht,ht',hπ,_,_⟩ := optical_opening U
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  refine (Measure.ae_prod_iff_ae_ae (regularBrownian_measurableSet D U N p a b)).2 ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  have hz : 0<sqrt (2*p.1)*sqrt (2*y)/(2*(N:ℝ)) := div_pos (mul_pos
    (sqrt_pos.mpr (mul_pos (by norm_num) hp.1)) (sqrt_pos.mpr (mul_pos (by norm_num) hy)))
    (by positivity)
  filter_upwards [blockAngularKernel_ae_regular hcoeff ht (by linarith) hπ hz hp.2.1.le hp.2.2.le,
    ae_restrict_mem (μ:=volume) measurableSet_Ioo] with q hq hqi
  exact regularBrownian_point D U hN hp (q:=(y,q)) ⟨hy,hqi⟩ hq

end HearingTetrahedra.GermFormula.BlockAmplitude
