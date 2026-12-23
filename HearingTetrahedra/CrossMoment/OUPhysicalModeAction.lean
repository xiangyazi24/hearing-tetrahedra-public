import HearingTetrahedra.CrossMoment.OUPhysicalTrace
import HearingTetrahedra.CrossMoment.OUWedgeGenerator
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The Cartesian killed-kernel action in polar coordinates
The radial coordinate is half the squared physical radius. Normalization of a
mode is constant in space and cancels in the action. Only the second endpoint
of the relative transition kernel is divided by the reversible density. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace HearingTetrahedra.CrossMoment.OUPhysicalModeAction
open OUGaussianKernel OUProductDensity OUProductBasis OUPhysicalTransport OUHalfStepTrace

/-- The two raw mode representatives differ by exactly this radial power of two. -/
theorem cartesianMode_chart {θ : ℝ} (hπ : θ < Real.pi) (k j : ℕ) {p : PolarPoint}
    (hp : p ∈ strip θ) :
    OUWedgeGenerator.mode (order θ k) j (planeChart p) =
      (2:ℝ)^((order θ k)/2) * OUProductDensity.mode θ k j p := by
  let m := order θ k
  let r := Real.sqrt (2*p.1)
  have hx : 0 < p.1 := hp.1
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (by norm_num) hx)
  have ha : p.2 ∈ Ioc (-Real.pi) Real.pi :=
    ⟨lt_trans (neg_lt_zero.mpr Real.pi_pos) hp.2.1,(hp.2.2.trans hπ).le⟩
  have hc : OUWedgeGenerator.coord (planeChart p) =
      (r:ℂ)*(Complex.cos (p.2:ℂ)+Complex.sin (p.2:ℂ)*Complex.I) := by
    change ((r*Real.cos p.2:ℝ):ℂ)+((r*Real.sin p.2:ℝ):ℂ)*Complex.I = _
    push_cast
    ring
  have hn : ‖OUWedgeGenerator.coord (planeChart p)‖=r := by
    rw [hc,norm_mul,Complex.norm_of_nonneg hr.le,Complex.norm_cos_add_sin_mul_I,mul_one]
  have hang : (OUWedgeGenerator.coord (planeChart p)).arg=p.2 := by
    rw [hc]; exact Complex.arg_mul_cos_add_sin_mul_I hr ha
  have hrv : OUWedgeGenerator.radiusVar (planeChart p)=p.1 := by
    change ((OUPhysicalTransport.chart p).1^2+(OUPhysicalTransport.chart p).2^2)/2=p.1
    rw [chart_sq hx.le]; ring
  have hpow : r^m = (2:ℝ)^(m/2)*p.1^(m/2) := by
    dsimp only [r]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (mul_nonneg (by norm_num) hx.le),
      show (1/(2:ℝ))*m=m/2 by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le]
  change OUWedgeGenerator.mode m j (planeChart p) = (2:ℝ)^(m/2)*OUProductDensity.mode θ k j p
  rw [OUWedgeGenerator.mode_polar,hn,hang,hrv,hpow]
  have ha' : Real.sin (p.2*m) = angularPart θ k p.2 := by
    unfold angularPart; congr 1; dsimp only [m,order]; ring
  rw [ha']; unfold OUProductDensity.mode radialPart; dsimp only [m]; ring

private theorem mode_measurable (m : ℝ) (j : ℕ) : Measurable (OUWedgeGenerator.mode m j) := by
  have hpoly : ContDiff ℝ 3 (fun u : ℝ => (OUPolynomial.eigenpoly m j).eval u) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      ((OUPolynomial.eigenpoly m j).contDiff_aeval (𝕜:=ℝ) 3)
  have hrv : Measurable OUWedgeGenerator.radiusVar := by unfold OUWedgeGenerator.radiusVar; fun_prop
  have hA : Measurable (fun x : Plane => OUAngularLine.A (m:ℂ) (OUWedgeGenerator.coord x)) := by
    unfold OUAngularLine.A OUWedgeGenerator.coord; fun_prop
  exact hA.mul (hpoly.continuous.measurable.comp hrv)

private theorem reference_ac (θ : ℝ) : wedgeMeasure θ ≪ polarArea θ := by
  rw [wedgeMeasure_eq_density]; exact withDensity_absolutelyContinuous _ _

private theorem ae_strip (θ : ℝ) : ∀ᵐ p ∂wedgeMeasure θ, p ∈ strip θ := by
  apply (reference_ac θ).ae_le
  have he : polarArea θ = volume.restrict (strip θ) := by
    unfold polarArea OUProductDensity.angle strip; rw [Measure.prod_restrict]; rfl
  rw [he]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)

/-- Pullback of a physical payoff, with its sign. No extraneous integrability
hypothesis is needed for this equality of total Bochner integrals. -/
theorem pair_physical {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (t : ℝ)
    (z : PolarPoint) (F : Plane → ℝ) (hF : Measurable F) :
    (∫ u, OUPhysicalTrace.physicalKernel θ t (z,u)*F (planeChart u) ∂wedgeMeasure θ) =
      ∫ y in OUKilledDyadic.wedge θ, (OUKilledDyadic.limit θ t (planeChart z) y).toReal*F y := by
  let G (y : Plane) := (OUKilledTrace.relativeLimit θ t (planeChart z) y).toReal * F y
  have hw : Measurable OUKilledTrace.w := by unfold OUKilledTrace.w weight OUGaussianKernel.sq; fun_prop
  have hG : Measurable G := (((OUKilledDyadic.measurable_limit θ t).comp
    (measurable_const.prodMk measurable_id)).div hw).ennreal_toReal.mul hF
  have H := OUPhysicalTrace.weighted_chart_preserving hθ hπ
  calc
    _ = ∫ y, G y ∂OUKilledTrace.wedgeWeight θ := by
      change (∫ u, G (planeChart u) ∂wedgeMeasure θ) = _
      rw [← H.map_eq,integral_map H.measurable.aemeasurable hG.aestronglyMeasurable]
    _ = _ := by
      rw [OUKilledTrace.wedgeWeight,integral_withDensity_eq_integral_toReal_smul hw
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hy : 0 < OUGaussianKernel.weight y := Real.exp_pos _
      dsimp only [G,OUKilledTrace.relativeLimit,OUKilledTrace.w]
      rw [smul_eq_mul,ENNReal.toReal_div,ENNReal.toReal_ofReal hy.le]
      field_simp [hy.ne']

/-- The action in area measure on Cartesian modes implies the exact
polar action requested for the trace, on the same times and the same labels. -/
theorem polar_action {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (t : ℝ)
    (hcart : ∀ s : ℕ × ℕ, ∀ᵐ x ∂volume.restrict (OUKilledDyadic.wedge θ),
      (∫ y in OUKilledDyadic.wedge θ, (OUKilledDyadic.limit θ t x y).toReal *
        OUWedgeGenerator.mode (order θ s.1) s.2 y) =
        Real.exp (-t*modeRate θ s) * OUWedgeGenerator.mode (order θ s.1) s.2 x) :
    ∀ s : ℕ × ℕ, ∀ᵐ z ∂wedgeMeasure θ,
      (∫ u, OUPhysicalTrace.physicalKernel θ t (z,u) * OUProductDensity.mode θ s.1 s.2 u
        ∂wedgeMeasure θ) = Real.exp (-t*modeRate θ s)*OUProductDensity.mode θ s.1 s.2 z := by
  intro s
  let F := OUWedgeGenerator.mode (order θ s.1) s.2
  let C := (2:ℝ)^((order θ s.1)/2)
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  have hr : ∀ᵐ z ∂wedgeMeasure θ, F (planeChart z) = C*OUProductDensity.mode θ s.1 s.2 z :=
    (ae_strip θ).mono (fun _ hp => cartesianMode_chart hπ s.1 s.2 hp)
  have hc' := (planeChart_preserving hθ hπ).quasiMeasurePreserving.ae (hcart s)
  filter_upwards [(reference_ac θ).ae_le hc',hr] with z hz hzmode
  have hp := pair_physical hθ hπ t z F (mode_measurable _ _)
  have hscale : (∫ u, OUPhysicalTrace.physicalKernel θ t (z,u)*F (planeChart u) ∂wedgeMeasure θ) =
        C * ∫ u, OUPhysicalTrace.physicalKernel θ t (z,u)*OUProductDensity.mode θ s.1 s.2 u
          ∂wedgeMeasure θ := by
    rw [← integral_const_mul]; apply integral_congr_ae
    filter_upwards [hr] with u hu
    rw [hu]; ring
  apply mul_left_cancel₀ hC.ne'
  calc
    _ = ∫ u, OUPhysicalTrace.physicalKernel θ t (z,u)*F (planeChart u) ∂wedgeMeasure θ := hscale.symm
    _ = _ := hp
    _ = Real.exp (-t*modeRate θ s) * F (planeChart z) := hz
    _ = _ := by rw [hzmode]; ring

end HearingTetrahedra.CrossMoment.OUPhysicalModeAction
