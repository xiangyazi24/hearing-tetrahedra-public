import HearingTetrahedra.CrossMoment.OUHalfStepTrace
import HearingTetrahedra.CrossMoment.BridgeCorner
import HearingTetrahedra.CrossMoment.OUKilledDyadic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Physical coordinates for the wedge return
In Cartesian order (u,v) the inward distances are u and sin θ v − cos θ u.
The angle is measured from the positive v-axis towards the positive u-axis,
so the chart reverses orientation. All measures below are unsigned. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace HearingTetrahedra.CrossMoment.OUPhysicalTransport
open OUHalfStepTrace

/-- Positive radial coordinate (r or x=r²/2) and interior polar angle. -/
def strip (θ : ℝ) : Set PolarPoint := Ioi 0 ×ˢ Ioo 0 θ

/-- The Cartesian wedge of the area and double-exit calculations. -/
def wedge (θ : ℝ) : Set PolarPoint :=
  {z | 0 < z.1 ∧ 0 < Real.sin θ*z.2-Real.cos θ*z.1}

/-- Inward normals (1,0) and (−cos θ,sin θ), including obtuse wedges. -/
theorem wedge_mem_above {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (z : PolarPoint) :
    z ∈ wedge θ ↔ 0 < z.1 ∧ z.1*(Real.cos θ/Real.sin θ) < z.2 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hπ
  change (0 < z.1 ∧ 0 < Real.sin θ*z.2-Real.cos θ*z.1) ↔ _
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨hx,?_⟩
    rw [← mul_div_assoc,div_lt_iff₀ hs]
    linarith only [hy, mul_comm (Real.sin θ) z.2,mul_comm (Real.cos θ) z.1]
  · rintro ⟨hx,hy⟩
    rw [← mul_div_assoc,div_lt_iff₀ hs] at hy
    exact ⟨hx,by linarith only [hy,mul_comm (Real.sin θ) z.2,mul_comm (Real.cos θ) z.1]⟩

/-- Cartesian position of the Gaussian coordinate pair (r²/2,φ). -/
def chart (p : PolarPoint) : PolarPoint :=
  (Real.sqrt (2*p.1)*Real.sin p.2,Real.sqrt (2*p.1)*Real.cos p.2)

def radialSquare (p : PolarPoint) : PolarPoint := (p.1^2/2,p.2)

private theorem chart_square (p : PolarPoint) (hr : 0 ≤ p.1) :
    chart (radialSquare p) = Prod.swap (polarCoord.symm p) := by
  change (Real.sqrt (2*(p.1^2/2))*Real.sin p.2,Real.sqrt (2*(p.1^2/2))*Real.cos p.2) = _
  rw [show 2*(p.1^2/2)=p.1^2 by ring,Real.sqrt_sq hr]
  rfl

private theorem positive_of_sin {a : ℝ} (ha : -Real.pi ≤ a) (hs : 0 < Real.sin a) : 0 < a := by
  by_contra hn
  exact (not_lt_of_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt hn) ha)) hs

private theorem polar_wedge_iff {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi)
    {p : PolarPoint} (hp : p ∈ polarCoord.target) :
    Prod.swap (polarCoord.symm p) ∈ wedge θ ↔ p ∈ strip θ := by
  have hr : 0 < p.1 := hp.1
  have hpang : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
  have e : Real.sin θ*(p.1*Real.cos p.2) - Real.cos θ*(p.1*Real.sin p.2) =
      p.1*Real.sin (θ-p.2) := by rw [Real.sin_sub]; ring
  change (0 < p.1*Real.sin p.2 ∧ 0 < Real.sin θ*(p.1*Real.cos p.2) - Real.cos θ*(p.1*Real.sin p.2)) ↔ _
  rw [e,mul_pos_iff_of_pos_left hr,mul_pos_iff_of_pos_left hr]
  constructor
  · rintro ⟨ha,hb⟩
    have h0 := positive_of_sin hpang.1.le ha
    have h1 := positive_of_sin (show -Real.pi ≤ θ-p.2 by linarith only [hθ,hpang.2]) hb
    exact ⟨hr,h0,sub_pos.mp h1⟩
  · rintro ⟨_,h0,h1⟩
    exact ⟨Real.sin_pos_of_pos_of_lt_pi h0 (h1.trans hπ),
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (by linarith only [hπ,h0])⟩

private theorem strip_target {θ : ℝ} (hπ : θ < Real.pi) : strip θ ⊆ polarCoord.target := by
  intro p hp
  exact ⟨hp.1, lt_trans (neg_lt_zero.mpr Real.pi_pos) hp.2.1, hp.2.2.trans hπ⟩

private theorem polar_image {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) :
    polarCoord.symm '' strip θ = Prod.swap ⁻¹' wedge θ := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (polar_wedge_iff hθ hπ (strip_target hπ hp)).2 hp
  · intro hz
    have hs : z ∈ polarCoord.source := Or.inr (show z.2 ≠ 0 from (show 0 < z.2 from hz.1).ne')
    have hi := polarCoord.left_inv hs
    refine ⟨polarCoord z,(polar_wedge_iff hθ hπ (polarCoord.map_source hs)).1 ?_,hi⟩
    rw [hi]
    exact hz

private def dr (p : PolarPoint) : PolarPoint →L[ℝ] PolarPoint :=
  (ContinuousLinearMap.toSpanSingleton ℝ p.1).prodMap (ContinuousLinearMap.id ℝ ℝ)

private theorem radial_deriv (p : PolarPoint) : HasFDerivAt radialSquare (dr p) p := by
  have h : HasDerivAt (fun r : ℝ => r^2/2) p.1 p.1 := by
    refine ((hasDerivAt_pow 2 p.1).div_const 2).congr_deriv ?_
    push_cast
    ring
  exact h.hasFDerivAt.prodMap p (hasFDerivAt_id p.2)

private theorem radial_det (p : PolarPoint) : (dr p).det = p.1 := by
  change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℝ p.1).toLinearMap.prodMap
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = p.1
  rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]
  exact ContinuousLinearMap.det_toSpanSingleton p.1

private theorem radial_inj (θ : ℝ) : InjOn radialSquare (strip θ) := by
  intro p hp q hq he
  have h1 : p.1^2/2 = q.1^2/2 := congrArg Prod.fst he
  have h2 : p.2=q.2 := by simpa only [radialSquare] using congrArg Prod.snd he
  have hs : p.1^2 = q.1^2 := by linarith only [h1]
  exact Prod.ext ((Real.sqrt_sq hp.1.le).symm.trans
    ((congrArg Real.sqrt hs).trans (Real.sqrt_sq hq.1.le))) h2

private theorem radial_image (θ : ℝ) : radialSquare '' strip θ = strip θ := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨show 0 < q.1^2/2 from half_pos (sq_pos_of_pos hq.1),hq.2⟩
  · intro hp
    have h : 0 < 2*p.1 := by exact mul_pos (by norm_num) hp.1
    refine ⟨(Real.sqrt (2*p.1),p.2),⟨Real.sqrt_pos.2 h,hp.2⟩,Prod.ext ?_ rfl⟩
    change (Real.sqrt (2*p.1))^2/2=p.1
    rw [Real.sq_sqrt h.le]; ring

private theorem polarArea_eq (θ : ℝ) : polarArea θ = volume.restrict (strip θ) := by
  unfold polarArea OUProductDensity.angle strip
  rw [Measure.prod_restrict]
  rfl

/-- The two radial Jacobians are equal pointwise. This includes the exact
angular restriction without assuming any transformed set is a wedge. -/
theorem lintegral_chart {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (g : PolarPoint → ℝ≥0∞) :
    (∫⁻ p, g (chart p) ∂polarArea θ) = ∫⁻ y in wedge θ, g y := by
  have hm : MeasurableSet (strip θ) := measurableSet_Ioi.prod measurableSet_Ioo
  have a := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun p _ => (radial_deriv p).hasFDerivWithinAt) (radial_inj θ) (fun p => g (chart p))
  have b := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono (strip_target hπ)) (fun p => g p.swap)
  rw [radial_image] at a
  rw [polar_image hθ hπ] at b
  have hswap : MeasurePreserving (Prod.swap : PolarPoint → PolarPoint) volume volume :=
    Measure.measurePreserving_swap
  rw [polarArea_eq]
  refine a.trans ((setLIntegral_congr_fun hm ?_).trans (b.symm.trans ?_))
  · intro p hp
    dsimp only
    rw [radial_det,det_fderivPolarCoordSymm,chart_square p hp.1.le]
  · exact (hswap.restrict_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding (wedge θ)).lintegral_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding g

/-- True area pushforward for measurable integrands. -/
theorem chart_preserving {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) :
    MeasurePreserving chart (polarArea θ) (volume.restrict (wedge θ)) := by
  have hm : Measurable chart := by unfold chart; fun_prop
  refine ⟨hm,Measure.ext_of_lintegral _ fun g hg => ?_⟩
  rw [lintegral_map hg hm]
  exact lintegral_chart hθ hπ g

/-- Keeper of the concrete dyadic kernel uses two coordinate functions. -/
def planeChart (p : PolarPoint) : OUGaussianKernel.Plane :=
  MeasurableEquiv.finTwoArrow.symm (chart p)

private theorem wedge_preimage (θ : ℝ) :
    (MeasurableEquiv.finTwoArrow.symm : PolarPoint → OUGaussianKernel.Plane) ⁻¹' OUKilledDyadic.wedge θ =
      wedge θ := by
  ext z
  rcases z with ⟨u,v⟩
  rfl

/-- Exact measure in the physical kernel's Fin 2 coordinates. -/
theorem planeChart_preserving {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) :
    MeasurePreserving planeChart (polarArea θ) (volume.restrict (OUKilledDyadic.wedge θ)) := by
  have he := (volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow
  have hR := he.restrict_preimage_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding
    (OUKilledDyadic.wedge θ)
  rw [wedge_preimage] at hR
  exact hR.comp (chart_preserving hθ hπ)

/-- Squared Cartesian distance for the radial Gaussian, on its full measure support. -/
theorem chart_sq {p : PolarPoint} (hp : 0 ≤ p.1) :
    (chart p).1^2+(chart p).2^2 = 2*p.1 := by
  change (Real.sqrt (2*p.1)*Real.sin p.2)^2+(Real.sqrt (2*p.1)*Real.cos p.2)^2 = _
  rw [mul_pow,mul_pow,← mul_add,Real.sin_sq_add_cos_sq,mul_one,Real.sq_sqrt (by linarith)]

end HearingTetrahedra.CrossMoment.OUPhysicalTransport
