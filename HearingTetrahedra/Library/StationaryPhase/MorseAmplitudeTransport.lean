import HearingTetrahedra.Library.StationaryPhase.ChartTransport
import HearingTetrahedra.Library.StationaryPhase.CompactSmoothFamilies
import HearingTetrahedra.Library.StationaryPhase.ProductFiberChart

/-!
# Compactly supported amplitudes through a product Morse chart

A joint-smooth amplitude supported in a parameter-preserving chart is transported with its
spatial Jacobian. The target-indicator extension is again joint-smooth, has a common compact
support, and depends continuously on the parameter in the Schwartz topology. Its fiber integrals
equal the original integrals. This is the amplitude-transport argument.
-/

noncomputable section

open Set Function Filter Topology MeasureTheory
open scoped ContDiff SchwartzMap

namespace HearingTetrahedra.StationaryPhase

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A joint amplitude transported by a real spatial Jacobian and extended by
zero outside the chart target. -/
def transportedAmplitude (c : OpenPartialHomeomorph (P × E) (P × E))
    (J : P × E → ℝ) (a : P × E → ℂ) (z : P × E) : ℂ := by
  classical
  exact if z ∈ c.target then J z • a (c.symm z) else 0

omit [NormedSpace ℝ P] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The transported amplitude vanishes outside the image of the original support. -/
theorem transportedAmplitude_eq_zero_of_notMem_image
    (c : OpenPartialHomeomorph (P × E) (P × E)) (J : P × E → ℝ)
    {a : P × E → ℂ} {z : P × E} (hz : z ∉ c '' tsupport a) :
    transportedAmplitude c J a z = 0 := by
  by_cases hzt : z ∈ c.target
  · have haz : a (c.symm z) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      apply hz
      exact ⟨c.symm z, hmem, c.right_inv hzt⟩
    simp [transportedAmplitude, hzt, haz]
  · simp [transportedAmplitude, hzt]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Buffering the original support inside the chart makes the zero extension
joint-smooth. -/
theorem contDiff_transportedAmplitude {c : OpenPartialHomeomorph (P × E) (P × E)}
    {J : P × E → ℝ} (hJ : ContDiffOn ℝ ∞ J c.target)
    {a : P × E → ℂ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (haS : tsupport a ⊆ c.source) (hcs : ContDiffOn ℝ ∞ c.symm c.target) :
    ContDiff ℝ ∞ (transportedAmplitude c J a) := by
  let T : Set (P × E) := c '' tsupport a
  have hT : IsCompact T := hac.isCompact.image_of_continuousOn (c.continuousOn.mono haS)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ c.target
  · have hopen : c.target ∈ 𝓝 z := c.open_target.mem_nhds hz
    have hJ' : ContDiffAt ℝ ∞ J z := (hJ z hz).contDiffAt hopen
    have hcs' : ContDiffAt ℝ ∞ c.symm z := (hcs z hz).contDiffAt hopen
    have hmul : ContDiffAt ℝ ∞ (fun w => J w • a (c.symm w)) z :=
      hJ'.smul (ha.contDiffAt.comp z hcs')
    apply hmul.congr_of_eventuallyEq
    filter_upwards [hopen] with w hw
    simp [transportedAmplitude, hw]
  · have hzT : z ∉ T := by
      intro h
      obtain ⟨w, hw, rfl⟩ := h
      exact hz (c.map_source (haS hw))
    have hev : ∀ᶠ w in 𝓝 z, w ∉ T := hT.isClosed.isOpen_compl.mem_nhds hzT
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hev] with w hw
    exact transportedAmplitude_eq_zero_of_notMem_image c J hw

omit [NormedSpace ℝ P] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The transported amplitude has compact support in the image of the original support. -/
theorem hasCompactSupport_transportedAmplitude
    (c : OpenPartialHomeomorph (P × E) (P × E)) (J : P × E → ℝ)
    {a : P × E → ℂ} (hac : HasCompactSupport a) (haS : tsupport a ⊆ c.source) :
    HasCompactSupport (transportedAmplitude c J a) := by
  have hT : IsCompact (c '' tsupport a) :=
    hac.isCompact.image_of_continuousOn (c.continuousOn.mono haS)
  apply hT.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hT.isClosed
  intro z hz
  by_contra h
  exact hz (transportedAmplitude_eq_zero_of_notMem_image c J h)

omit [NormedSpace ℝ P] in
/-- Fiberwise change of variables for the transported amplitude. -/
theorem integral_transportedAmplitude {c : OpenPartialHomeomorph (P × E) (P × E)}
    {hc : ∀ z ∈ c.source, (c z).1 = z.1} {J : P × E → ℝ}
    {D : P × E → E →L[ℝ] E}
    (hJD : ∀ z ∈ c.target, J z = |(D z).det|)
    (hD : ∀ z ∈ c.target, HasFDerivAt (fun y : E => (c.symm (z.1, y)).2) (D z) z.2)
    {a : P × E → ℂ} (ha : tsupport a ⊆ c.source) (p : P) :
    (∫ x, a (p, x)) = ∫ y, transportedAmplitude c J a (p, y) := by
  have hpre : tsupport (fun x => a (p, x)) ⊆ {x | (p, x) ∈ tsupport a} := by
    apply closure_minimal _ ((isClosed_tsupport a).preimage (continuous_const.prodMk continuous_id))
    intro x hx
    exact subset_tsupport a hx
  have hsupp : tsupport (fun x => a (p, x)) ⊆ (fiberChart c hc p).source :=
    fun _ hx => ha (hpre hx)
  have h := integral_transportedIntegrand (fiberChart c hc p)
    (D := fun y => D (p, y))
    (fun y hy => hasFDerivAt_fiberChart_symm
      (c := c) (hc := hc) (D := D) (p := p) (y := y) hD hy) hsupp
  rw [h]
  apply integral_congr_ae
  exact .of_forall fun y => by
    by_cases hy : (p, y) ∈ c.target
    · have hs := c.map_target hy
      have hi := c.right_inv hy
      have hf : (c.symm (p, y)).1 = p := by
        have h := hc _ hs
        rw [hi] at h
        exact h.symm
      have he : c.symm (p, y) = (p, (c.symm (p, y)).2) := Prod.ext hf rfl
      simp [transportedIntegrand, transportedAmplitude, fiberChart, hy, hJD (p, y) hy]
      rw [he]
      simp
    · simp [transportedIntegrand, transportedAmplitude, fiberChart, hy]

/-- Transport produces a continuous Schwartz family with exactly the original
fiber integrals. The chart-wide inverse smoothness, the smooth Jacobian
representative, and its determinant identity are explicit hypotheses here. -/
theorem exists_schwartz_transportedAmplitude {c : OpenPartialHomeomorph (P × E) (P × E)}
    {hc : ∀ z ∈ c.source, (c z).1 = z.1} {J : P × E → ℝ}
    (hJ : ContDiffOn ℝ ∞ J c.target) {D : P × E → E →L[ℝ] E}
    (hJD : ∀ z ∈ c.target, J z = |(D z).det|)
    (hD : ∀ z ∈ c.target, HasFDerivAt (fun y : E => (c.symm (z.1, y)).2) (D z) z.2)
    {a : P × E → ℂ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (haS : tsupport a ⊆ c.source) (hcs : ContDiffOn ℝ ∞ c.symm c.target) :
    ∃ b : P → SchwartzMap E ℂ, Continuous b ∧
      ∀ p, (∫ x, a (p, x)) = ∫ y, b p y := by
  let F : P × E → ℂ := transportedAmplitude c J a
  let T : Set (P × E) := c '' tsupport a
  let K : Set E := Prod.snd '' T
  have hT : IsCompact T := hac.isCompact.image_of_continuousOn (c.continuousOn.mono haS)
  have hK : IsCompact K := hT.image continuous_snd
  have hF : ContDiff ℝ ∞ F := contDiff_transportedAmplitude hJ ha hac haS hcs
  have hFT : tsupport F ⊆ T := by
    apply closure_minimal _ hT.isClosed
    intro z hz
    by_contra h
    exact hz (transportedAmplitude_eq_zero_of_notMem_image c J h)
  have hs (p : P) : tsupport (fun y => F (p, y)) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    exact ⟨(p, y), hFT (subset_tsupport F hy), rfl⟩
  have h := continuous_toSchwartzMap_of_joint hK (fun p y => F (p, y)) hF hs
  let hcF : ∀ p, HasCompactSupport (fun y => F (p, y)) := fun p =>
    hK.of_isClosed_subset (isClosed_tsupport _) (hs p)
  let hFs : ∀ p, ContDiff ℝ ∞ (fun y => F (p, y)) := fun _ =>
    hF.comp (contDiff_const.prodMk contDiff_id)
  let b : P → SchwartzMap E ℂ := fun p => (hcF p).toSchwartzMap (hFs p)
  refine ⟨b, h, fun p => ?_⟩
  have he := integral_transportedAmplitude (hc := hc) hJD hD haS p
  exact he

end HearingTetrahedra.StationaryPhase
