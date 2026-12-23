import HearingTetrahedra.Wave.RowEvaluation.LocalMatching

/-!
# Nonstationary phase with a locally defined phase

An oscillatory integral decays rapidly if the phase is smooth near the support of the amplitude
and has a nonzero derivative in a fixed direction there.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A multiple of a rapidly decaying function decays rapidly. -/
theorem rapidDecay_const_mul (c : ℂ) {f : ℝ → ℂ} (hf : RapidDecay f) :
    RapidDecay fun k => c * f k := by
  intro N
  obtain ⟨C, h⟩ := hf N
  refine ⟨‖c‖ * C, ?_⟩
  filter_upwards [h] with k hk
  rw [norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hk (norm_nonneg c)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Nonstationary phase for a phase that is smooth near the support of the amplitude. -/
theorem rapidDecay_nonstationary {φ : E → ℝ} {g : E → ℂ} {O : Set E} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ ∞ φ O) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ O) (e : E) (hn : ∀ z ∈ tsupport g, fderiv ℝ φ z e ≠ 0) :
    RapidDecay fun k => ∫ z, wave k (φ z) * g z ∂μ := by
  obtain ⟨θ, h1, -, h3, h4⟩ := exists_smooth_selector hc.isCompact hO.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hs)
  have hsθ : tsupport θ ⊆ O := by
    intro z hz
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (h4 z h) hz
  let Ψ : E → ℝ := fun z => θ z * φ z
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_mul_of_support hO h1 hsθ hφ
  have hloc : ∀ z ∈ tsupport g, Ψ =ᶠ[𝓝 z] φ := by
    intro z hz
    filter_upwards [h3 z hz] with y hy
    simp [Ψ, hy]
  let ψ : (Fin 0 → ℝ) × E → ℝ := fun z => Ψ z.2
  let G : (Fin 0 → ℝ) × E → ℂ := fun z => g z.2
  let v : (Fin 0 → ℝ) → E := fun _ => e
  have hψ : ContDiff ℝ ∞ ψ := hΨ.comp contDiff_snd
  have hG : ContDiff ℝ ∞ G := hg.comp contDiff_snd
  have hGs : tsupport G ⊆ Prod.snd ⁻¹' tsupport g :=
    closure_minimal (fun z hz => subset_tsupport g hz)
      ((isClosed_tsupport g).preimage continuous_snd)
  have hGc : HasCompactSupport G := by
    apply HasCompactSupport.intro ((isCompact_univ (X := Fin 0 → ℝ)).prod hc.isCompact)
    intro z hz
    by_contra h
    exact hz ⟨mem_univ _, subset_tsupport g h⟩
  have hd : ∀ z ∈ tsupport G, sliceDeriv v ψ z ≠ 0 := by
    intro z hz
    have h5 := fderiv_slice v hψ z.1 z.2
    change fderiv ℝ Ψ z.2 e = _ at h5
    change sliceDeriv v ψ (z.1, z.2) ≠ 0
    rw [← h5, (hloc _ (hGs hz)).fderiv_eq]
    exact hn _ (hGs hz)
  intro N
  obtain ⟨C, -, h⟩ := exists_uniform_decay μ hψ contDiff_const N hG hGc hd
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  refine (congrArg norm (integral_congr_ae (ae_of_all _ fun z => ?_))).trans_le (h 0 k hk)
  change wave k (φ z) * g z = wave k (Ψ z) * g z
  by_cases hz : z ∈ tsupport g
  · rw [(hloc z hz).self_of_nhds]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

end HearingTetrahedra.Wave.RowEvaluation
