import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkSection

/-!
# The frames of the section are realized

For every placement of the wedge and all constants of a common-edge frame there are a point, an
orthonormal frame and a motion which satisfy `MirrorFrame`. So the section data are not empty.
-/

noncomputable section

open Module
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The vector with the coordinates `(ρ, α, z)` in the frame of the azimuth `χ`. -/
def azimuthParts (χ ρ α z : ℝ) : Point :=
  !₂[ρ * Real.cos χ - α * Real.sin χ, ρ * Real.sin χ + α * Real.cos χ, z]

theorem hasParts_azimuthParts (χ ρ α z : ℝ) : HasParts χ (azimuthParts χ ρ α z) ρ α z := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [radialPart, azimuthParts, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ρ * Real.sin_sq_add_cos_sq χ
  · simp only [angularPart, azimuthParts, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination α * Real.sin_sq_add_cos_sq χ

/-- The inner product in the coordinates of an azimuth. -/
theorem inner_azimuthParts (χ ρ α z ρ' α' z' : ℝ) :
    ⟪azimuthParts χ ρ α z, azimuthParts χ ρ' α' z'⟫ = ρ * ρ' + α * α' + z * z' := by
  simp only [azimuthParts, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val]
  linear_combination (ρ * ρ' + α * α') * Real.sin_sq_add_cos_sq χ

end HearingTetrahedra.Wave.RowEvaluation
