import HearingTetrahedra.Wave.PeriodicTrace.WaveModels
import HearingTetrahedra.Wave.WedgeFrontKernel.AbelLimit
import HearingTetrahedra.Wave.WedgeFrontKernel.ModeWave

/-!
# The spectral integral of the wedge modes

The spectral integral over the modes of a wedge, evaluated at two points, is an absolutely
convergent sum over the angular orders of the spectral integrals of the angular modes, with
signed cosine weights in the two azimuths.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The third coordinate and the pair of the first two coordinates of a point. -/
def splitPoint (x : Point) : ℝ × (ℝ × ℝ) := (x 2, (x 0, x 1))

/-- The splitting of a point preserves the volume. -/
theorem measurePreserving_splitPoint : MeasurePreserving splitPoint := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 : MeasurePreserving (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

/-- The pair of the first two coordinates of a point. -/
def firstPair (x : Point) : ℝ × ℝ := (x 0, x 1)

/-- The pair of coordinates is measurable. -/
theorem measurable_firstPair : Measurable firstPair := by
  unfold firstPair
  fun_prop

/-- The measure of the frequency vectors in the spectral measure of a wedge. -/
def radialVolume : Measure Point :=
  (volume.restrict (univ ∩ {ξ : Point | 0 < ξ 0 ∧ ξ 2 ∈ Icc 0 1})).withDensity
    fun ξ => ENNReal.ofReal (ξ 0)

/-- The radial measure is sigma-finite. -/
instance : SigmaFinite radialVolume := by
  unfold radialVolume
  infer_instance

/-- The spectral measure of a wedge is a product. -/
theorem radialMeasure_univ : radialMeasure univ = radialVolume.prod Measure.count := rfl

/-- The frequency measure with its radial weight. -/
def weightedModeMeasure : Measure (ℝ × ℝ) :=
  modeMeasure.withDensity fun p => ENNReal.ofReal p.1

/-- The weighted frequency measure is sigma-finite. -/
instance : SigmaFinite weightedModeMeasure := by
  unfold weightedModeMeasure
  infer_instance

/-- The first two frequencies carry the weighted frequency measure. -/
theorem map_radialVolume : radialVolume.map firstPair = weightedModeMeasure := by
  have hm := measurable_firstPair
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hS : MeasurableSet (univ ∩ {ξ : Point | 0 < ξ 0 ∧ ξ 2 ∈ Icc 0 1}) := by
    refine MeasurableSet.univ.inter ?_
    exact (measurableSet_Ioi.preimage (by fun_prop : Measurable fun ξ : Point => ξ 0)).inter
      (measurableSet_Icc.preimage (by fun_prop : Measurable fun ξ : Point => ξ 2))
  have hd : Measurable fun ξ : Point => ENNReal.ofReal (ξ 0) := by fun_prop
  let g : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q => (Icc (0 : ℝ) 1).indicator (fun _ => 1) q.1 *
    (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator (fun p => ENNReal.ofReal p.1 * f p) q.2
  have hg : Measurable g := by
    refine ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul ?_
    exact (Measurable.indicator (by fun_prop) (measurableSet_Ioi.prod MeasurableSet.univ)).comp
      measurable_snd
  have h1 : ∫⁻ p, f p ∂radialVolume.map firstPair =
      ∫⁻ ξ : Point, g (splitPoint ξ) := by
    rw [lintegral_map hf hm, radialVolume]
    refine (lintegral_withDensity_eq_lintegral_mul _ hd (hf.comp hm)).trans ?_
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun ξ => ?_
    simp only [g, splitPoint, firstPair, indicator_apply, mem_inter_iff, mem_univ, true_and,
      mem_ofPred_eq,
      mem_prod, mem_Ioi, and_true, Pi.mul_apply, Function.comp_apply]
    by_cases h2 : 0 < ξ 0 <;> by_cases h3 : ξ 2 ∈ Icc (0 : ℝ) 1 <;> simp [h2, h3]
  rw [h1, measurePreserving_splitPoint.lintegral_comp hg, Measure.volume_eq_prod,
    lintegral_prod_mul ((measurable_const.indicator measurableSet_Icc).aemeasurable)
      ((Measurable.indicator (by fun_prop)
        (measurableSet_Ioi.prod MeasurableSet.univ)).aemeasurable)]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, one_mul,
    lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ), weightedModeMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, modeMeasure, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ]
  simp

/-- The integral over the weighted frequency measure. -/
theorem weightedModeMeasure_integral {f : ℝ × ℝ → ℂ} :
    (Integrable f weightedModeMeasure ↔ Integrable (fun p => (p.1 : ℂ) * f p) modeMeasure) ∧
      ∫ p, f p ∂weightedModeMeasure = ∫ p, (p.1 : ℂ) * f p ∂modeMeasure := by
  have hd : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 := by fun_prop
  have hpos : ∀ᵐ p : ℝ × ℝ ∂modeMeasure, 0 < p.1 := by
    have h : ∀ᵐ p : ℝ × ℝ ∂modeMeasure, p.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    exact h
  have h1 : (fun p : ℝ × ℝ => (ENNReal.ofReal p.1).toReal • f p) =ᵐ[modeMeasure]
      fun p => (p.1 : ℂ) * f p := by
    filter_upwards [hpos] with p hp
    rw [ENNReal.toReal_ofReal hp.le, Complex.real_smul]
  constructor
  · rw [weightedModeMeasure, integrable_withDensity_iff_integrable_smul' hd
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), integrable_congr h1]
  · rw [weightedModeMeasure, integral_withDensity_eq_integral_toReal_smul hd
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), integral_congr_ae h1]

/-- The measurable map of a mode index to its two frequencies and its order. -/
theorem measurable_modeSplit : Measurable (Prod.map firstPair id : ModeIndex → (ℝ × ℝ) × ℕ) :=
  measurable_firstPair.prodMap measurable_id

/-- The two frequencies and the order carry the product measure. -/
theorem map_modeSplit : (radialMeasure univ).map (Prod.map firstPair id) =
    weightedModeMeasure.prod Measure.count := by
  rw [radialMeasure_univ, ← Measure.map_prod_map _ _ measurable_firstPair measurable_id,
    map_radialVolume, Measure.map_id]

/-- Integration over the mode indices by the two frequencies and the order. -/
theorem integral_modeSplit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : (ℝ × ℝ) × ℕ → E}
    (hG : AEStronglyMeasurable G (weightedModeMeasure.prod Measure.count)) :
    ∫ a : ModeIndex, G (Prod.map firstPair id a) ∂radialMeasure univ =
      ∫ q, G q ∂weightedModeMeasure.prod Measure.count := by
  rw [← map_modeSplit, integral_map measurable_modeSplit.aemeasurable (by rwa [map_modeSplit])]

/-- A family of frequency functions over the angular orders with summable norm integrals. -/
theorem integral_radialMeasure {f : ℕ → ℝ × ℝ → ℂ} (hm : ∀ j, Measurable (f j))
    (hf : ∀ j, Integrable (fun p => (p.1 : ℂ) * f j p) modeMeasure) {b : ℕ → ℝ}
    (hb : ∀ j, ∫ p, ‖(p.1 : ℂ) * f j p‖ ∂modeMeasure ≤ b j) (hs : Summable b) :
    Integrable (fun a : ModeIndex => f a.2 (a.1 0, a.1 1)) (radialMeasure univ) ∧
      ∫ a, ‖f a.2 (a.1 0, a.1 1)‖ ∂radialMeasure univ ≤ ∑' j, b j ∧
      ∫ a, f a.2 (a.1 0, a.1 1) ∂radialMeasure univ =
        ∑' j, ∫ p, (p.1 : ℂ) * f j p ∂modeMeasure := by
  let F : (ℝ × ℝ) × ℕ → ℂ := fun q => f q.2 q.1
  have hF : Measurable F := measurable_from_prod_countable_left fun j => hm j
  have hnorm (j : ℕ) : ∫ p, ‖f j p‖ ∂weightedModeMeasure =
      ∫ p, ‖(p.1 : ℂ) * f j p‖ ∂modeMeasure := by
    have h1 := (weightedModeMeasure_integral (f := fun p => ((‖f j p‖ : ℝ) : ℂ))).2
    have hpos : ∀ᵐ p : ℝ × ℝ ∂modeMeasure, 0 < p.1 := by
      have h : ∀ᵐ p : ℝ × ℝ ∂modeMeasure, p.1 ∈ Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      exact h
    have h2 : ∫ p : ℝ × ℝ, (p.1 : ℂ) * ((‖f j p‖ : ℝ) : ℂ) ∂modeMeasure =
        ∫ p, ((‖(p.1 : ℂ) * f j p‖ : ℝ) : ℂ) ∂modeMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hpos] with p hp
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, Complex.ofReal_mul]
    rw [h2, integral_complex_ofReal, integral_complex_ofReal] at h1
    exact_mod_cast h1
  have hs' : Summable fun j => ∫ p, ‖f j p‖ ∂weightedModeMeasure := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun p => norm_nonneg _)
      (fun j => ?_) hs
    rw [hnorm]
    exact hb j
  have hFi : Integrable F (weightedModeMeasure.prod Measure.count) := by
    rw [integrable_prod_iff' hF.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun j => weightedModeMeasure_integral.1.mpr (hf j), ?_⟩
    rw [integrable_count_iff]
    exact hs'.norm
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Integrable F ((radialMeasure univ).map (Prod.map firstPair id)) := by
      rwa [map_modeSplit]
    exact h1.comp_measurable measurable_modeSplit
  · have h1 := integral_modeSplit hFi.norm.aestronglyMeasurable
    refine h1.trans_le ?_
    rw [integral_prod_symm _ hFi.norm, integral_countable (by
      rw [integrable_count_iff]
      exact hs'.norm)]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    exact hs'.tsum_le_tsum (fun j => (hnorm j).trans_le (hb j)) hs
  · have h1 := integral_modeSplit hFi.aestronglyMeasurable
    refine h1.trans ?_
    have h2 := hFi.integral_prod_right
    rw [integral_prod_symm _ hFi, integral_countable h2]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    exact tsum_congr fun j => weightedModeMeasure_integral.2

end HearingTetrahedra.Wave.WedgeFrontKernel
