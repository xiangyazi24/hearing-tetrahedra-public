import HearingTetrahedra.CrossMoment.BrownianDyadicPath
import HearingTetrahedra.CrossMoment.BridgeReadingTransport
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! A continuous modification on the isonormal probability space, not
an extra Wiener-law assumption. The deterministic-date null set need not be
simultaneous at uncountably many dates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace HearingTetrahedra.CrossMoment.CanonicalBrownian
open BrownianDyadicPath BrownianDyadicBound
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ}

theorem ae_mesh_good (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ edgeOK (fun t => B t ω) K A := by
  apply ae_all_iff.mpr
  intro K
  exact ae_panel hB K (fun n i => grid n (i+1)) grid (fun n i _ => adjacent_dist n i)

/-- A second sixth-moment panel compares each grid approximation directly
with the original sample at one prescribed date. -/
theorem ae_sample_tendsto (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (sample (fun s => B s ω) t) atTop (𝓝 (B t ω)) := by
  filter_upwards [ae_panel hB 1 (fun n _ => grid n (slot n t)) (fun _ _ => t)
    (fun n _ _ => mesh_error n t)] with ω h
  obtain ⟨A,_,hA⟩ := h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n =>
    show dist (sample (fun s => B s ω) t n) (B t ω) ≤ A*(1/2:ℝ)^n from ?_) ?_
  · rw [Real.dist_eq]
    exact hA n 0 (by positivity)
  · simpa only [mul_zero] using ((tendsto_const_nhds (x := A)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
        (by norm_num : (1/2 : ℝ) < 1)))

/-- Measurability at each deterministic date, with an everywhere-continuous
realization and equality almost surely separately at every original date. -/
theorem modification (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∃ C : ℝ≥0 → Ω → ℝ, IsBrownianReal C P ∧ (∀ t, Measurable (C t)) ∧
      (∀ ω, Continuous (fun t => C t ω)) ∧ (∀ t, B t =ᵐ[P] C t) := by
  classical
  obtain ⟨S,hsub,hSm,hSn⟩ := exists_measurable_superset_of_null (ae_iff.mp (ae_mesh_good hB))
  have hgood (ω : Ω) (ho : ω ∉ S) : ∀ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ edgeOK (fun t => B t ω) K A := by
    by_contra hn
    exact ho (hsub hn)
  have hnot : ∀ᵐ ω ∂P, ω ∉ S := by rw [ae_iff]; simpa using hSn
  let C := fun (t : ℝ≥0) (ω : Ω) => if ω ∈ S then 0 else extendPath (fun s => B s ω) t
  have hcont (ω : Ω) : Continuous (fun t => C t ω) := by
    by_cases hs : ω ∈ S
    · simpa only [C,if_pos hs] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    · simpa only [C,if_neg hs] using continuous_extend (hgood ω hs)
  have hlim (t : ℝ≥0) (ω : Ω) (ho : ω ∉ S) :
      Tendsto (sample (fun s => B s ω) t) atTop (𝓝 (extendPath (fun s => B s ω) t)) := by
    obtain ⟨K,ht⟩ := exists_nat_gt (t : ℝ)
    obtain ⟨A,hA,h⟩ := hgood ω ho K
    exact samples_tendsto hA h ht
  have heq (t : ℝ≥0) : B t =ᵐ[P] C t := by
    filter_upwards [hnot,ae_sample_tendsto hB t] with ω ho h
    simpa only [C,if_neg ho] using tendsto_nhds_unique h (hlim t ω ho)
  have hmeas (t : ℝ≥0) : Measurable (C t) := by
    let F := fun (n : ℕ) (ω : Ω) => if ω ∈ S then (0 : ℝ) else B (grid n (slot n t)) ω
    have hF (n : ℕ) : Measurable (F n) := Measurable.ite hSm measurable_const (hm _)
    refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr ?_)
    intro ω
    by_cases hs : ω ∈ S
    · simpa only [F,C,if_pos hs] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · simp only [F,C,if_neg hs]
      exact hlim t ω hs
  exact ⟨C,⟨hB.congr heq,Eventually.of_forall hcont⟩,hmeas,hcont,heq⟩

/-- The process exists on the canonical measure which defines the tetrahedral bridge readings. -/
theorem wiener : ∃ C : ℝ≥0 → BridgeReadingTransport.Ω₀ → ℝ,
    IsBrownianReal C BridgeReadingTransport.P₀ ∧ (∀ t, Measurable (C t)) ∧
    (∀ ω, Continuous (fun t => C t ω)) ∧
    (∀ t, BridgeReadingTransport.raw (BridgeReadingTransport.axis 0) t =ᵐ[BridgeReadingTransport.P₀] C t) := by
  apply modification (BridgeReadingTransport.raw_pre (BridgeReadingTransport.axis_unit 0))
  intro t
  unfold BridgeReadingTransport.raw
  fun_prop

end HearingTetrahedra.CrossMoment.CanonicalBrownian
