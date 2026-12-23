import HearingTetrahedra.Wave.ImageEvaluation.SectionWeights
import HearingTetrahedra.Wave.Nonstationary
import HearingTetrahedra.Wave.RowEvaluation.LocalNonstationary
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Nonstationary phase in a normed space with a locally defined phase

An oscillatory integral with a smooth amplitude of compact support decays rapidly if the phase is
smooth near the support of the amplitude and has no critical point there. The space is any normed
space of finite dimension, and the measure is any Haar measure.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

/-- Rapid decay is preserved by multiplication by a power of the frequency. -/
theorem rapidDecay_pow_mul (n : ℕ) {f : ℝ → ℂ} (hf : RapidDecay f) :
    RapidDecay fun k => (k : ℂ) ^ n * f k := by
  intro N
  obtain ⟨C, hC⟩ := hf (N + n)
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with k hk hk0
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]
  calc k ^ n * ‖f k‖ ≤ k ^ n * (C / k ^ (N + n)) := by gcongr
    _ = C / k ^ N := by
        rw [pow_add]
        field_simp

private theorem rapidDecay_gradient_euclidean {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (hn : ∀ z ∈ tsupport a, fderiv ℝ φ z ≠ 0) :
    RapidDecay fun k => ∫ z, wave k (φ z) * a z := by
  intro N
  obtain ⟨C, _, hC⟩ := exists_complexOscillatory_decay_of_gradient_ne_zero hc.isCompact
    subset_rfl ha hc hφ hn N
  refine ⟨C, (eventually_ge_atTop 1).mono fun k hk => ?_⟩
  have h1 : ∫ y, wave k (φ y) * a y = complexOscillatory a φ k := by
    rw [complexOscillatory_eq_integral φ k ha hc hφ]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [wave]
    push_cast
    ring_nf
  beta_reduce
  rw [h1]
  exact hC k hk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Nonstationary phase.** An oscillatory integral without critical points in the support of its
amplitude decays rapidly. -/
theorem rapidDecay_of_gradient {φ : E → ℝ} {g : E → ℂ} {O : Set E} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ ∞ φ O) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ O) (hn : ∀ z ∈ tsupport g, fderiv ℝ φ z ≠ 0) :
    RapidDecay fun k => ∫ z, wave k (φ z) * g z ∂μ := by
  obtain ⟨θ, h1, -, h3, h4⟩ := exists_smooth_selector hc.isCompact hO.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hs)
  have hsθ : tsupport θ ⊆ O := by
    intro z hz
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (h4 z h) hz
  let Ψ : E → ℝ := fun z => θ z * φ z
  have hΨ : ContDiff ℝ ∞ Ψ := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ tsupport θ
    · exact h1.contDiffAt.mul (hφ.contDiffAt (hO.mem_nhds (hsθ hz)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp [Ψ, hy]
  have hloc : ∀ z ∈ tsupport g, Ψ =ᶠ[𝓝 z] φ := by
    intro z hz
    filter_upwards [h3 z hz] with y hy
    simp [Ψ, hy]
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let ν : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := μ.map e
  have hν : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let c : NNReal := ν.addHaarScalarFactor volume
  have hνc : ν = c • volume := Measure.isAddLeftInvariant_eq_smul ν volume
  have hφ' : ContDiff ℝ ∞ (Ψ ∘ e.symm) := hΨ.comp e.symm.contDiff
  have hg' : ContDiff ℝ ∞ (g ∘ e.symm) := hg.comp e.symm.contDiff
  have hc' : HasCompactSupport (g ∘ e.symm) := hc.comp_homeomorph e.symm.toHomeomorph
  have hn' : ∀ y ∈ tsupport (g ∘ e.symm), fderiv ℝ (Ψ ∘ e.symm) y ≠ 0 := by
    intro y hy h
    have hz : e.symm y ∈ tsupport g := tsupport_comp_subset_preimage g e.symm.continuous hy
    apply hn _ hz
    rw [← (hloc _ hz).fderiv_eq]
    rw [e.symm.comp_right_fderiv] at h
    ext u
    have h5 := congrArg (fun l => l (e u)) h
    simpa using h5
  have h := rapidDecay_const_mul ((c : ℝ) : ℂ) (rapidDecay_gradient_euclidean hφ' hg' hc' hn')
  refine rapidDecay_of_eq h fun k => ?_
  have h6 : ∫ y, wave k ((Ψ ∘ e.symm) y) * (g ∘ e.symm) y ∂ν = ∫ z, wave k (Ψ z) * g z ∂μ := by
    have h7 := e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
      (fun y => wave k ((Ψ ∘ e.symm) y) * (g ∘ e.symm) y)
    refine h7.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp
  have h8 : ∫ z, wave k (φ z) * g z ∂μ = ∫ z, wave k (Ψ z) * g z ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport g
    · beta_reduce
      rw [(hloc z hz).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [h8, ← h6, hνc, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

end HearingTetrahedra.Wave.ImageEvaluation
