import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Separation and angle of the pole axis and opposite edge

Two lines have two invariants: their attained Euclidean distance and the cosine of the angle of
their directions. The distance vanishes when the lines meet.
-/

noncomputable section

namespace HearingTetrahedra.SkewLines

open Matrix WithLp InnerProductGeometry

/-- The Euclidean length of a Cartesian vector. -/
def length (x : Fin 3 → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

/-- Cartesian length agrees with the Euclidean-space norm. -/
theorem length_eq_norm (x : Fin 3 → ℝ) : length x = ‖toLp 2 x‖ := by
  rw [length, norm_eq_sqrt_real_inner, EuclideanSpace.inner_toLp_toLp, star_trivial]

end HearingTetrahedra.SkewLines
