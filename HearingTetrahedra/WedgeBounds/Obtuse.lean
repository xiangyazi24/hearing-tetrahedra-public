import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Triangles meeting the two rays of an obtuse wedge

Translate the apex to zero. The middle chord dominates the norm of the sum of its endpoints.
This gives the perimeter estimate even when the third vertex is outside the wedge.
-/

noncomputable section

namespace HearingTetrahedra.WedgeBounds

open InnerProductGeometry Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaling a direction off the radial line by a positive factor keeps
the resulting point off that line. -/
theorem off_line_smul {u z : E} {s : ℝ} (hs : 0 < s) (hu : ∀ c : ℝ, u ≠ c • z) :
    ∀ c : ℝ, s • u ≠ c • z := by
  intro c h
  apply hu (s⁻¹ * c)
  rw [mul_smul, ← h, inv_smul_smul₀ hs.ne']

end HearingTetrahedra.WedgeBounds
