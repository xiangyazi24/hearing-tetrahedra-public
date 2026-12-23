import HearingTetrahedra.Wave.RowEvaluation.PlacedFront
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkFolding
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkOdd

/-!
# The odd modes of the first gap placed at the active edge

The front of a family of modes is transported by an isometry, and the odd wedge modes placed at
the active edge are the difference of the placed wedge modes and their reflections in the face.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The front is transported by an isometry, for any family of modes composed with it. -/
theorem HasFront.comp {F G : GapModes} {κ : ℝ → ℂ} {K : ℝ → Point × Point → ℂ} {y₀ z₀ : Point}
    {δ : ℝ} (h : HasFront F κ K y₀ z₀ δ) (e : Point ≃ᵃⁱ[ℝ] Point) (hm : G.measure = F.measure)
    (hf : G.frequency = F.frequency) (hmode : ∀ a x, G.mode a x = F.mode a (e x)) :
    HasFront G κ (fun l z => K l (e z.1, e z.2)) (e.symm y₀) (e.symm z₀) δ := by
  intro N
  obtain ⟨C, l₀, hC, h1⟩ := h N
  refine ⟨C, l₀, hC, fun l hl W hW hs => ?_⟩
  let E : Point × Point → Point × Point := fun z => (e z.1, e z.2)
  let E' : Point × Point → Point × Point := fun z => (e.symm z.1, e.symm z.2)
  have hsm (f : Point ≃ᵃⁱ[ℝ] Point) : ContDiff ℝ ∞ f := by
    have h2 : (f : Point → Point) = fun z => f.linearIsometryEquiv z + f 0 := by
      funext z
      simpa using f.map_vadd 0 z
    rw [h2]
    exact f.linearIsometryEquiv.contDiff.add contDiff_const
  have hE' : ContDiff ℝ ∞ E' :=
    ((hsm e.symm).comp contDiff_fst).prodMk ((hsm e.symm).comp contDiff_snd)
  have hEE (z : Point × Point) : E' (E z) = z := by simp [E, E']
  have hmp : MeasurePreserving E ((volume : Measure Point).prod volume)
      ((volume : Measure Point).prod volume) :=
    (measurePreserving_affine e).prod (measurePreserving_affine e)
  have hemb : MeasurableEmbedding E :=
    (e.toHomeomorph.prodCongr e.toHomeomorph).measurableEmbedding
  have hint {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : Point × Point → V) :
      ∫ z, G (E z) = ∫ z, G z := hmp.integral_comp hemb G
  let W' : Point × Point → ℂ := fun z => W (E' z)
  have hW' : tsupport W' ⊆ Metric.ball y₀ δ ×ˢ Metric.ball z₀ δ := by
    refine (closure_minimal (t := E' ⁻¹' tsupport W) (fun z hz => subset_tsupport W hz)
      ((isClosed_tsupport W).preimage hE'.continuous)).trans fun z hz => ?_
    obtain ⟨h2, h3⟩ := hs hz
    rw [Metric.mem_ball, e.symm.dist_map] at h2 h3
    exact ⟨h2, h3⟩
  have h2 := h1 l hl W' (hW.comp hE') hW'
  rw [← hint fun z => K l z * W' z, ← hint fun z => ‖W' z‖] at h2
  have h3 (a : ModeIndex) := (hint fun z : Point × Point =>
    F.mode a z.1 * conj (F.mode a z.2) * W' z).symm
  simp only [h3, W', hEE] at h2
  simp only [hmode, hf, hm]
  exact h2

/-- The isometry of space that reads, in the placed coordinates, as the reflection in the face. -/
def faceReflection (e : Point ≃ᵃⁱ[ℝ] Point) : Point ≃ᵃⁱ[ℝ] Point :=
  (e.trans (flipCoord 1).toAffineIsometryEquiv).trans e.symm

/-- The reflection in placed coordinates. -/
theorem apply_faceReflection (e : Point ≃ᵃⁱ[ℝ] Point) (x : Point) :
    e (faceReflection e x) = flipCoord 1 (e x) := by
  simp [faceReflection]

/-- The odd modes of the first gap at the edge placed by `e`. -/
def placedOddModes (β : ℝ) (e : Point ≃ᵃⁱ[ℝ] Point) : GapModes :=
  mirrorDifference ((WaveModel.wedge β).modes e) (faceReflection e)

/-- The placed odd modes are the odd modes in the placed coordinates. -/
theorem placedOddModes_mode (β : ℝ) (e : Point ≃ᵃⁱ[ℝ] Point) (a : ModeIndex) (x : Point) :
    (placedOddModes β e).mode a x = (oddWedgeModes β).mode a (e x) := by
  have h (y : Point) : ((WaveModel.wedge β).modes e).mode a y =
      ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a (e y) := rfl
  change ((WaveModel.wedge β).modes e).mode a x -
      ((WaveModel.wedge β).modes e).mode a (faceReflection e x) = _
  rw [h, h, apply_faceReflection]
  rfl

/-- The placed odd modes are regular. -/
theorem placedOddModes_regular {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) (regular : ModelsRegular)
    (e : Point ≃ᵃⁱ[ℝ] Point) : (placedOddModes β e).Regular :=
  mirrorDifference_regular (regular (.wedge β) hβ e) _

/-- **The front of the placed odd modes** is the front in the placed coordinates. -/
theorem hasFront_placedOdd {β : ℝ} {κ : ℝ → ℂ} {K : ℝ → Point × Point → ℂ} {y₀ z₀ : Point}
    {δ : ℝ} (h : HasFront (oddWedgeModes β) κ K y₀ z₀ δ) (e : Point ≃ᵃⁱ[ℝ] Point) :
    HasFront (placedOddModes β e) κ (fun l z => K l (e z.1, e z.2)) (e.symm y₀) (e.symm z₀) δ :=
  h.comp e rfl rfl (placedOddModes_mode β e)

end HearingTetrahedra.Wave.RowEvaluation
