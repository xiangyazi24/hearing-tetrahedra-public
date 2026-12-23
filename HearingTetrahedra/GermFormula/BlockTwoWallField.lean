import HearingTetrahedra.GermFormula.BlockBesselPhysicalDensity
import HearingTetrahedra.GermFormula.BlockAngularIdentity

/-! # The two-wall endpoint field

Both the positivity and the pairing with every endpoint test come from
the same killed Brownian section. The scalar angular coefficient
identity used here is a theorem and not an input. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Set Filter Real MeasureTheory InnerProductGeometry
open BridgeLaw hiding Plane
open CrossMoment
open OUProductDensity OUHalfStepTrace
open scoped ENNReal RealInnerProductSpace

private theorem strip_full (th : ℝ) :
    ∀ᵐ p ∂polarArea th,p∈OUPhysicalTransport.strip th := by
  rw [polarArea_as_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)

private theorem wedgeChart_preserving (D : PlanarBlock) (U : OpticalWindows D) :
    MeasurePreserving (blockPlaneChart D) (polarArea D.theta) (volume.restrict (blockWedge D)) :=
  blockPlaneChart_preserving D U

private def physPolar (D : PlanarBlock) (x : BlockPlane) : PolarPoint :=
  (‖x‖^2/2,InnerProductGeometry.angle D.wall x)

private theorem physPolar_measurable (D : PlanarBlock) : Measurable (physPolar D) := by
  unfold physPolar InnerProductGeometry.angle;fun_prop

private theorem inverse_section (D : PlanarBlock) (U : OpticalWindows D) :
    (fun p => physPolar D (blockPlaneChart D p)) =ᵐ[polarArea D.theta] id := by
  filter_upwards [strip_full D.theta] with p hp
  have hπ := (optical_opening U).2.2.1
  obtain ⟨hr,ha⟩ := chart_norm_angle D hπ hp
  apply Prod.ext
  · change ‖blockPlaneChart D p‖^2/2=p.1
    rw [hr,sq_sqrt (mul_nonneg (by norm_num) hp.1.le)];ring
  · exact ha

private theorem physPolar_preserving (D : PlanarBlock) (U : OpticalWindows D) :
    MeasurePreserving (physPolar D) (volume.restrict (blockWedge D)) (polarArea D.theta) := by
  have hc := wedgeChart_preserving D U
  refine ⟨physPolar_measurable D,?_⟩
  have he : physPolar D ∘ blockPlaneChart D =ᵐ[polarArea D.theta] id := inverse_section D U
  rw [←hc.map_eq,Measure.map_map (physPolar_measurable D) hc.measurable,
    Measure.map_congr he,Measure.map_id]

private theorem inverse_section' (D : PlanarBlock) (U : OpticalWindows D) :
    (fun x => blockPlaneChart D (physPolar D x)) =ᵐ[volume.restrict (blockWedge D)] id := by
  have hc := wedgeChart_preserving D U
  have hm : MeasurableSet {x | blockPlaneChart D (physPolar D x)=x} :=
    measurableSet_eq_fun (hc.measurable.comp (physPolar_measurable D)) measurable_id
  rw [←hc.map_eq]
  refine (ae_map_iff hc.measurable.aemeasurable hm).2 ?_
  filter_upwards [inverse_section D U] with p hp
  exact congrArg (blockPlaneChart D) hp

private theorem endpoint_dilation {T : ℝ} (q : PolarPoint) :
    (fun i => exp T*OUPhysicalTransport.planeChart (radialScale ((ouContraction T)^2) q) i) =
      OUPhysicalTransport.planeChart q := by
  have h : 2*((ouContraction T)^2*q.1) = (ouContraction T)^2*(2*q.1) := by ring
  have ha : 0<ouContraction T := exp_pos _
  have h₁ : exp T * ouContraction T = 1 := by
    unfold ouContraction;rw [←exp_add];simp
  have h₂ : exp T*sqrt (2*((ouContraction T)^2*q.1))=sqrt (2*q.1) := by
    rw [h,sqrt_mul (sq_nonneg _),sqrt_sq ha.le,←mul_assoc,h₁,one_mul]
  funext i
  fin_cases i
  · change exp T*(sqrt (2*((ouContraction T)^2*q.1))*sin q.2)=sqrt (2*q.1)*sin q.2
    rw [←mul_assoc,h₂]
  · change exp T*(sqrt (2*((ouContraction T)^2*q.1))*cos q.2)=sqrt (2*q.1)*cos q.2
    rw [←mul_assoc,h₂]

/-- Purely polar version of the physical test identity and the
signed density's inherited almost-everywhere positivity. Both conclusions
hold on one single full-measure set of starts. -/
theorem blockPolar_wedge_pairing (D : PlanarBlock) (U : OpticalWindows D) {N : ℕ} (hN : 0<N) :
    ∀ᵐ p ∂polarArea D.theta,
      (∀ᵐ y ∂(volume.restrict (blockWedge D)),0≤physicalWedgeImage D N (blockPlaneChart D p) y) ∧
      ∀ g : BlockPlane → ℝ≥0∞, Measurable g →
      (∫⁻ w,zeroWedgeSurvival D N (blockPlaneChart D p) (fun z => g z.2) w ∂bridgeProb BlockPlane) =
        ∫⁻ y in blockWedge D,ENNReal.ofReal (physicalWedgeImage D N (blockPlaneChart D p) y)*g y := by
  let T := brownianWallTime N
  let a := ouContraction T
  let b := ouVariance T
  have ha : 0<a := exp_pos _
  have hc : 0<a^2 := sq_pos_of_pos ha
  obtain ⟨ht,_,hπ,_,_⟩ := optical_opening U
  have hT : 0<T := brownianWallTime_pos hN
  have ac : polarArea D.theta ≪ wedgeMeasure D.theta := by
    rw [wedgeMeasure_eq_density]
    exact withDensity_absolutelyContinuous' (by fun_prop)
      (.of_forall (fun z => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'))
  have hsec := ac.ae_le (regularOUSection_eq_physicalKernel ht hπ hT)
  have hchart := wedgeChart_preserving D U
  filter_upwards [strip_full D.theta,hsec,blockWedge_regularOU_pairing D U hN] with p hp hsec hpairs
  let x := blockPlaneChart D p
  let S := fun q : PolarPoint => regularOUSection D.theta a b (p,q)
  let H := fun y => physicalWedgeImage D N x y
  have hS : Measurable S := (measurable_regularOUSection D.theta a b).comp
    (measurable_const.prodMk measurable_id)
  have hxy : Measurable (fun y : BlockPlane => ((x,y) : EndpointPair)) :=
    measurable_const.prodMk measurable_id
  have hH := (physicalWedgeImage_measurable D N).comp hxy
  simp only [Function.comp_def] at hH
  change Measurable H at hH
  have hpos : ∀ᵐ q ∂polarArea D.theta,0≤S q := by
    filter_upwards [ac.ae_le hsec] with q hq
    have h : S q=OUPhysicalTrace.physicalKernel D.theta T (p,q) := hq
    rw [h]
    exact ENNReal.toReal_nonneg
  have hscl := radialScale_ae hc (measurableSet_le measurable_const hS) hpos
  have heq : ∀ᵐ q ∂polarArea D.theta, a^2*exp (-(a^2*q.1))*S (radialScale (a^2) q)=
      H (blockPlaneChart D q) :=
    regularBrownian_density blockAngularCoefficientIdentity D U hN hp
  constructor
  · rw [←hchart.map_eq,ae_map_iff hchart.measurable.aemeasurable
      (measurableSet_le measurable_const hH)]
    filter_upwards [heq,hscl] with q he hq
    rw [←he]
    exact mul_nonneg (mul_nonneg hc.le (exp_pos _).le) hq
  · intro g hg
    let F : OUGaussianKernel.Plane → ℝ≥0∞ := fun z => g ((wallCoords D).symm z)
    have hF : Measurable F := hg.comp (wallCoords D).symm.measurable
    have hh := hpairs F hF
    simp only [F,MeasurableEquiv.symm_apply_apply] at hh
    rw [hh,wedgeMeasure_eq_density]
    let J := fun q : PolarPoint => ENNReal.ofReal (S q)*
      F (fun i => exp T*OUPhysicalTransport.planeChart q i)
    have hJ : Measurable J := hS.ennreal_ofReal.mul (hF.comp
      (measurable_pi_lambda _ (fun i => measurable_const.mul
        ((measurable_pi_apply i).comp (OUPhysicalTransport.planeChart_preserving ht hπ).measurable))))
    change (∫⁻ q,J q ∂(polarArea D.theta).withDensity (fun u=>ENNReal.ofReal (exp (-u.1))))=_
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hJ,
      radialScale_lintegral hc D.theta]
    refine Eq.trans ?_ (hchart.lintegral_comp (f:=fun y => ENNReal.ofReal (H y)*g y)
      (hH.ennreal_ofReal.mul hg))
    apply lintegral_congr_ae
    filter_upwards [heq] with q he
    have harg : F (fun i => exp T*OUPhysicalTransport.planeChart (radialScale (a^2) q) i)=
        g (blockPlaneChart D q) :=
      congrArg (fun z => g ((wallCoords D).symm z)) (endpoint_dilation (T:=T) q)
    change ENNReal.ofReal (a^2)*(ENNReal.ofReal (exp (-(a^2*q.1)))*
      (ENNReal.ofReal (S (radialScale (a^2) q))*
        F (fun i => exp T*OUPhysicalTransport.planeChart (radialScale (a^2) q) i)))=
      ENNReal.ofReal (H (blockPlaneChart D q))*g (blockPlaneChart D q)
    rw [harg]
    rw [← mul_assoc,← mul_assoc,←ENNReal.ofReal_mul hc.le,←ENNReal.ofReal_mul
      (mul_nonneg hc.le (exp_pos _).le),he]

private theorem local_wedge_mem (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ)
    {x y : BlockPlane} (h : y∈localEndpoints D U N x) :
    x∈blockWedge D ∧ y∈blockWedge D := by
  rcases h with ⟨_,_,_,_,hax,hbx,hay,hby,_,_⟩
  exact ⟨⟨hax,hbx⟩,⟨hay,hby⟩⟩

/-- The endpoint law for the motion killed at both walls. No branch, chart,
mode, or integral identity remains as a hypothesis. -/
theorem block_physical_wedge_field (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ) (hN : 0<N) :
    ∀ᵐ x : BlockPlane ∂volume,
      (∀ᵐ y ∂(volume.restrict (localEndpoints D U N x)),0≤physicalWedgeImage D N x y) ∧
      ∀ g : BlockPlane → ℝ≥0∞, Measurable g →
        (∀ y,y∉localEndpoints D U N x → g y=0) →
        (∫⁻ w,zeroWedgeSurvival D N x (fun z=>g z.2) w ∂bridgeProb BlockPlane)=
          ∫⁻ y,ENNReal.ofReal (physicalWedgeImage D N x y)*g y := by
  have ha := (physPolar_preserving D U).quasiMeasurePreserving.ae (blockPolar_wedge_pairing D U hN)
  have hW : ∀ᵐ x ∂volume.restrict (blockWedge D),
      (∀ᵐ y ∂volume.restrict (blockWedge D),0≤physicalWedgeImage D N x y) ∧
      ∀ g : BlockPlane → ℝ≥0∞, Measurable g →
       (∫⁻ w,zeroWedgeSurvival D N x (fun z=>g z.2) w ∂bridgeProb BlockPlane)=
         ∫⁻ y in blockWedge D,ENNReal.ofReal (physicalWedgeImage D N x y)*g y := by
    filter_upwards [ha,inverse_section' D U] with x hx hi
    simpa only [hi,id_eq] using hx
  filter_upwards [(ae_restrict_iff' (blockWedge_measurable D)).mp hW] with x hx
  by_cases hin : x∈blockWedge D
  · have hs : localEndpoints D U N x⊆blockWedge D := fun _ h => (local_wedge_mem D U N h).2
    refine ⟨(Measure.restrict_mono_set volume hs).absolutelyContinuous.ae_le (hx hin).1,?_⟩
    intro g hg hloc
    rw [(hx hin).2 g hg]
    apply setLIntegral_eq_of_support_subset
    intro y hy
    by_contra h
    have he := hloc y (fun hloc' => h (hs hloc'))
    exact hy (by simp [he])
  · have hem : localEndpoints D U N x=∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun y h => hin (local_wedge_mem D U N h).1)
    constructor
    · simp [hem]
    · intro g _ hloc
      have h0 : g=0 := funext (fun y=>hloc y (by simp [hem]))
      simp [h0,zeroWedgeSurvival,zeroFreeTest]

end HearingTetrahedra.GermFormula.BlockAmplitude
