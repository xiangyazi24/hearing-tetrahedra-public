import HearingTetrahedra.Wave.RowEvaluation.AltitudeApexTieValue
import HearingTetrahedra.Wave.RowEvaluation.AltitudeRowAssembly
import HearingTetrahedra.Wave.RowEvaluation.MirrorEndAltitude
import HearingTetrahedra.Wave.RowEvaluation.MirrorEndEvaluation

/-!
# The end section at the apex of the altitude band with one tie is read at the apex row

The chain at the apex reads every tight end section, the integral at the base point has the
value `endSum`, and this value is read as the glide profile with minus the transverse mass over
`4 π` and the whole circle of the apex row.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A point is determined by its coordinates at an azimuth. -/
private theorem HasParts.eq_azimuthParts {χ ρ α z : ℝ} {x : Point} (h : HasParts χ x ρ α z) :
    x = azimuthParts χ ρ α z := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [radialPart] at h1
  rw [angularPart] at h2
  have hsc := Real.sin_sq_add_cos_sq χ
  ext i
  fin_cases i
  · change x 0 = ρ * Real.cos χ - α * Real.sin χ
    rw [← h1, ← h2]
    linear_combination (-(x 0)) * hsc
  · change x 1 = ρ * Real.sin χ + α * Real.cos χ
    rw [← h1, ← h2]
    linear_combination (-(x 1)) * hsc
  · exact h3

/-- The third vector of the frame at the apex is opposite to the angular direction. -/
theorem apex_frame_two {e G : Point ≃ᵃⁱ[ℝ] Point} {δ a Q X Y : ℝ}
    {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} (hQ : Q ≠ 0)
    (h : MirrorFrame (cutPlace e) δ δ a Q 0 Q X Y o p₀ (apexTurn e G)) :
    o 2 = -e.linearIsometryEquiv.symm (azimuthParts δ 0 1 0) := by
  have h3 := h.third.eq_azimuthParts
  rw [cutPlace_linear, mul_zero, zero_div, div_self hQ] at h3
  have h4 : e.linearIsometryEquiv (o 2) = -azimuthParts δ 0 1 0 := by
    have h5 := congrArg (flipCoord 2) h3
    rw [flipCoord_flipCoord, flipCoord_azimuthParts] at h5
    rw [h5]
    ext i
    fin_cases i <;> simp [azimuthParts]
  apply e.linearIsometryEquiv.injective
  rw [h4, map_neg, LinearIsometryEquiv.apply_symm_apply]

end HearingTetrahedra.Wave.RowEvaluation
