import HearingTetrahedra.CrossMoment.OUPhysicalTransport
import HearingTetrahedra.CrossMoment.OUKilledTrace

/-! # The killed-kernel trace on the separated mode space
The only spectral hypothesis is its action on the explicit, unnormalized modes. Gaussian
normalization, midpoint gluing, and Hilbert-Schmidt finiteness are not hypotheses here. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace HearingTetrahedra.CrossMoment.OUPhysicalTrace
open OUGaussianKernel OUProductDensity OUProductBasis OUPhysicalTransport OUHalfStepTrace

private theorem plane_weight {p : PolarPoint} (hp : 0 ≤ p.1) :
    OUKilledTrace.w (planeChart p) = ENNReal.ofReal (Real.exp (-p.1)) := by
  have e : OUGaussianKernel.sq (planeChart p) = 2*p.1 := by
    unfold OUGaussianKernel.sq; rw [Fin.sum_univ_two]; exact chart_sq hp
  unfold OUKilledTrace.w weight
  rw [e,show -(2*p.1)/2 = -p.1 by ring]

/-- The scalar product Gaussian is exactly the physical invariant wedge measure. -/
theorem weighted_chart_preserving {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) :
    MeasurePreserving planeChart (wedgeMeasure θ) (OUKilledTrace.wedgeWeight θ) := by
  have hp := planeChart_preserving hθ hπ
  have hw : Measurable OUKilledTrace.w := by unfold OUKilledTrace.w weight OUGaussianKernel.sq; fun_prop
  have ha : ∀ᵐ p ∂polarArea θ, 0 ≤ p.1 := by
    have he : polarArea θ = volume.restrict (strip θ) := by
      unfold polarArea OUProductDensity.angle strip; rw [Measure.prod_restrict]; rfl
    rw [he]
    exact (ae_restrict_mem (μ := (volume : Measure PolarPoint))
      (measurableSet_Ioi.prod measurableSet_Ioo : MeasurableSet (strip θ))).mono (fun _ h => h.1.le)
  refine ⟨hp.measurable,Measure.ext_of_lintegral _ fun g hg => ?_⟩
  rw [lintegral_map hg hp.measurable,wedgeMeasure_eq_density,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun a => g (planeChart a)) from hg.comp hp.measurable),
    OUKilledTrace.wedgeWeight,lintegral_withDensity_eq_lintegral_mul _ hw hg]
  refine Eq.trans (lintegral_congr_ae ?_) (hp.lintegral_comp (hw.mul hg))
  filter_upwards [ha] with p h
  change ENNReal.ofReal (Real.exp (-p.1))*g (planeChart p) = OUKilledTrace.w (planeChart p)*g (planeChart p)
  rw [plane_weight h]

private theorem relative_meas (θ t : ℝ) :
    Measurable (fun z : Plane × Plane => OUKilledTrace.relativeLimit θ t z.1 z.2) := by
  exact (OUKilledDyadic.measurable_limit θ t).div
    (show Measurable ((fun x : Plane => OUKilledTrace.w x) ∘ Prod.snd) by
      unfold OUKilledTrace.w weight OUGaussianKernel.sq; fun_prop)

private theorem relative_ne_top (θ : ℝ) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    OUKilledTrace.relativeLimit θ t x y ≠ ∞ := by
  apply ENNReal.div_ne_top (OUKilledDyadic.limit_ne_top θ ht x y)
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- The reversible scalar kernel, in polar x coordinates. -/
def physicalKernel (θ t : ℝ) (p : PolarPoint × PolarPoint) : ℝ :=
  (OUKilledTrace.relativeLimit θ t (planeChart p.1) (planeChart p.2)).toReal

private theorem physicalKernel_meas {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (t : ℝ) :
    Measurable (physicalKernel θ t) := by
  have h := (planeChart_preserving hθ hπ).measurable
  exact ((relative_meas θ t).comp ((h.comp measurable_fst).prodMk (h.comp measurable_snd))).ennreal_toReal

/-- Extended-real product energy, identified with the pointwise
returned diagonal (not a diagonal value selected from an L² class). -/
theorem energy_eq_diagonal {θ τ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (hτ : 0 < τ) :
    (∫⁻ p, ENNReal.ofReal ((physicalKernel θ (τ/2) p)^2)
       ∂(wedgeMeasure θ).prod (wedgeMeasure θ)) =
      ∫⁻ x : Plane, OUKilledDyadic.limit θ τ x x := by
  let : SFinite (gammaWeight 0) := by unfold gammaWeight; infer_instance
  have H := weighted_chart_preserving hθ hπ
  have hh : 0 < τ/2 := half_pos hτ
  rw [OUKilledTrace.diagonal_eq_weighted_square θ hτ]
  refine Eq.trans (lintegral_congr ?_) ((H.prod H).lintegral_comp ((relative_meas θ (τ/2)).pow_const 2))
  intro p
  change ENNReal.ofReal ((OUKilledTrace.relativeLimit θ (τ/2) (planeChart p.1) (planeChart p.2)).toReal^2) =
    (OUKilledTrace.relativeLimit θ (τ/2) (planeChart p.1) (planeChart p.2))^2
  rw [pow_two,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (relative_ne_top θ hh _ _),pow_two]

/-- Finiteness follows from the full-plane free diagonal upper bound. -/
theorem half_physical_memLp {θ τ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (hτ : 0 < τ) :
    MemLp (physicalKernel θ (τ/2)) 2 ((wedgeMeasure θ).prod (wedgeMeasure θ)) := by
  have hm := physicalKernel_meas hθ hπ (τ/2)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine ⟨(hm.pow_const 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun p => sq_nonneg (physicalKernel θ (τ/2) p))).mpr ?_⟩
  rw [energy_eq_diagonal hθ hπ hτ]
  exact OUKilledTrace.finite_diagonal θ hτ

/-- Exact killed return, given its half-step action on all polynomial–sine modes. -/
theorem physical_mode_trace {θ τ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (hτ : 0 < τ)
    (hact : ∀ s : ℕ × ℕ, ∀ᵐ z ∂wedgeMeasure θ,
      (∫ u, physicalKernel θ (τ/2) (z,u) * mode θ s.1 s.2 u ∂wedgeMeasure θ) =
        Real.exp (-(τ/2)*modeRate θ s)*mode θ s.1 s.2 z) :
    (∫ x : Plane, (OUKilledDyadic.limit θ τ x x).toReal) = OUSpectralSum.modeTrace (Real.pi/θ) τ := by
  have hm := physicalKernel_meas hθ hπ (τ/2)
  have hd := (OUKilledDyadic.measurable_limit θ τ).comp (measurable_id.prodMk measurable_id)
  calc
    _ = (∫⁻ x : Plane, OUKilledDyadic.limit θ τ x x).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
        (show Measurable (fun x : Plane => (OUKilledDyadic.limit θ τ x x).toReal) from
          hd.ennreal_toReal).aestronglyMeasurable]
      congr 1
      exact lintegral_congr fun x => ENNReal.ofReal_toReal (OUKilledDyadic.limit_ne_top θ hτ x x)
    _ = ∫ p, (physicalKernel θ (τ/2) p)^2 ∂(wedgeMeasure θ).prod (wedgeMeasure θ) := by
      rw [← energy_eq_diagonal hθ hπ hτ,integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun p => sq_nonneg (physicalKernel θ (τ/2) p)) (hm.pow_const 2).aestronglyMeasurable]
    _ = _ := square_eq_modeTrace hθ _ (half_physical_memLp hθ hπ hτ) hact

end HearingTetrahedra.CrossMoment.OUPhysicalTrace
