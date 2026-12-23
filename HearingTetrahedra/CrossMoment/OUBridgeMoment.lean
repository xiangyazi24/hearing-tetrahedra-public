import HearingTetrahedra.CrossMoment.OUPhysicalTrace
import HearingTetrahedra.CrossMoment.HitInclusion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The bridge moment from the returned diagonal

The diagonal of the killed kernel is the survival probability of the bridge, and its integral gives the moment.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace HearingTetrahedra.CrossMoment.OUBridgeMoment
open OUPhysicalTransport OUPhysicalTrace

/-- The joint probability uses the two tests of the same path, not their product. -/
def surv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A B : Ω → ℝ)
    (θ : ℝ) (z : ℝ × ℝ) : ℝ :=
  μ.real {w | A w < z.1 ∧ B w < Real.sin θ*z.2-Real.cos θ*z.1}

/-- The measurable Cartesian survival probability, before applying any
conditional kernel or trace formula. -/
theorem surv_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ} (_hA : Measurable A) (_hB : Measurable B) (θ : ℝ) :
    Measurable (surv μ A B θ) := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => μ {w | A w < p.1 ∧ B w < p.2}
  have hF : LowerSemicontinuous F := by
    refine lowerSemicontinuous_iff_isOpen_preimage.2 fun c => isOpen_iff_mem_nhds.2 fun p hp => ?_
    let E : ℕ → Set Ω := fun n => {w | A w < p.1 - 1/((n:ℝ)+1) ∧ B w < p.2 - 1/((n:ℝ)+1)}
    have hm : Monotone E := by
      intro m n hmn w hw
      have h : 1/((n:ℝ)+1) ≤ 1/((m:ℝ)+1) := Nat.one_div_le_one_div hmn
      exact ⟨lt_of_lt_of_le hw.1 (by linarith), lt_of_lt_of_le hw.2 (by linarith)⟩
    have hu : (⋃ n, E n) = {w | A w < p.1 ∧ B w < p.2} := by
      ext w
      simp only [E,mem_iUnion,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n,h1,h2⟩
        have : 0 ≤ 1/((n:ℝ)+1) := by positivity
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1,h2⟩
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
        have ha := hn.trans_le (min_le_left _ _)
        have hb := hn.trans_le (min_le_right _ _)
        exact ⟨n, by linarith, by linarith⟩
    have hc : c < ⨆ n, μ (E n) := by rw [← hm.measure_iUnion, hu]; exact hp
    obtain ⟨n,hn⟩ := lt_iSup_iff.1 hc
    have hd : 0 < 1/((n:ℝ)+1) := by positivity
    refine Filter.mem_of_superset (prod_mem_nhds (Ioi_mem_nhds (sub_lt_self p.1 hd))
      (Ioi_mem_nhds (sub_lt_self p.2 hd))) fun q hq => ?_
    exact hn.trans_le (measure_mono fun w hw => ⟨hw.1.trans hq.1, hw.2.trans hq.2⟩)
  exact (hF.measurable.comp (show Measurable
    (fun z : ℝ × ℝ => (z.1, Real.sin θ*z.2-Real.cos θ*z.1)) by fun_prop)).ennreal_toReal

/-- The same probability integral as HitInclusion.survival, with the
physical wedge represented by the Cartesian domain rather than slices. -/
theorem area_surv_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    {θ lam : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (hl : 0 < lam) :
    (1/(4*Real.pi)) *
      (∫ z in wedge θ, Real.exp (-lam*(z.1^2+z.2^2))*surv μ A B θ z) =
      HitInclusion.survival μ A B (Real.sin θ) (Real.cos θ) lam := by
  let F : (ℝ × ℝ) → ℝ := fun z => Real.exp (-lam*(z.1^2+z.2^2))*surv μ A B θ z
  have hF : Measurable F := (by dsimp only [F]; exact (show Measurable
    (fun z : ℝ × ℝ => Real.exp (-lam*(z.1^2+z.2^2))) by fun_prop).mul (surv_meas hA hB θ))
  have hG : Integrable (fun z : ℝ × ℝ => Real.exp (-lam*z.1^2)*Real.exp (-lam*z.2^2)) volume :=
    (integrable_exp_neg_mul_sq hl).mul_prod (integrable_exp_neg_mul_sq hl)
  have hf : Integrable F volume := hG.mono' hF.aestronglyMeasurable (.of_forall fun z => by
    have h0 : 0 ≤ surv μ A B θ z := ENNReal.toReal_nonneg
    have h1 : surv μ A B θ z ≤ 1 := by
      unfold surv; exact measureReal_le_one
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h0),← Real.exp_add]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le h1).trans_eq
      (by congr 1; ring))
  have hw : MeasurableSet (wedge θ) := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt (f := fun _ : ℝ × ℝ => (0:ℝ))
      (g := fun z : ℝ × ℝ => Real.sin θ*z.2-Real.cos θ*z.1) measurable_const (by fun_prop))
  rw [← integral_indicator hw]
  change (1/(4*Real.pi))*(∫ z, (wedge θ).indicator F z) = _
  erw [integral_prod _ (hf.indicator hw)]
  unfold HitInclusion.survival
  congr 1
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : 0 < u
  · simp only [indicator_of_mem (show u ∈ Ioi (0:ℝ) from hu)]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with v
    have e := wedge_mem_above hθ hπ (u,v)
    by_cases hv : u*(Real.cos θ/Real.sin θ) < v
    · have hwv : (u,v) ∈ wedge θ := e.mpr ⟨hu,hv⟩
      simp [indicator_of_mem hwv,indicator_of_mem (show v ∈ Ioi _ from hv),F,surv]
    · have hwv : (u,v) ∉ wedge θ := fun h => hv (e.mp h).2
      simp [indicator_of_notMem hwv,indicator_of_notMem (show v ∉ Ioi _ from hv)]
  · simp only [indicator_of_notMem (show u ∉ Ioi (0:ℝ) from hu)]
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun v => indicator_of_notMem
      (fun h : (u,v) ∈ wedge θ => hu ((wedge_mem_above hθ hπ (u,v)).mp h).1) _

/-- The value of the cross moment, given the weighted diagonal identity for the two maxima. -/
theorem crossMoment_of_return {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ᵐ w ∂μ, 0 ≤ A w) (hb : ∀ᵐ w ∂μ, 0 ≤ B w)
    (ha4 : Integrable (fun w => A w ^ 4) μ) (hb4 : Integrable (fun w => B w ^ 4) μ)
    (tA : ∀ u : ℝ, 0 < u → μ.real {w | u ≤ A w} = Real.exp (-u^2))
    (tB : ∀ u : ℝ, 0 < u → μ.real {w | u ≤ B w} = Real.exp (-u^2))
    {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi)
    (hact : ∀ τ > 0, ∀ i : ℕ × ℕ, ∀ᵐ z ∂OUProductDensity.wedgeMeasure θ,
      (∫ u, physicalKernel θ (τ/2) (z,u) * OUProductDensity.mode θ i.1 i.2 u
        ∂OUProductDensity.wedgeMeasure θ) =
        Real.exp (-(τ/2)*OUProductBasis.modeRate θ i)*OUProductDensity.mode θ i.1 i.2 z)
    (hdiag : ∀ τ > 0,
      (∫ x : OUGaussianKernel.Plane, (OUKilledDyadic.limit θ τ x x).toReal)/Real.exp τ =
        (1/(4*Real.pi)) *
          (∫ z in wedge θ, Real.exp (-BridgeCorner.regulator τ*(z.1^2+z.2^2)) * surv μ A B θ z)) :
    (∫ w, A w * B w ∂μ) = (Real.pi^2-θ^2)*Real.sin θ/(6*θ)-Real.cos θ := by
  apply BridgeCorner.crossMoment_of_physical_trace hA hB ha hb ha4 hb4 hθ hπ
  intro τ hτ
  have hreg : 0 < BridgeCorner.regulator τ := by
    unfold BridgeCorner.regulator
    exact div_pos (sub_pos.mpr (Real.one_lt_cosh.mpr hτ.ne')) (by norm_num)
  calc
    _ = (∫ x : OUGaussianKernel.Plane, (OUKilledDyadic.limit θ τ x x).toReal)/Real.exp τ := by
      rw [physical_mode_trace hθ hπ hτ (hact τ hτ)]
    _ = _ := (hdiag τ hτ).trans ((area_surv_eq hA hB hθ hπ hreg).trans
      (HitInclusion.survival_eq hA hB ha hb tA tB hθ hπ hreg))

end HearingTetrahedra.CrossMoment.OUBridgeMoment
