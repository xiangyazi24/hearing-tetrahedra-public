import HearingTetrahedra.FirstActive.AcuteSplit
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The altitude first-variation construction

The altitude is compared with the perimeter of a nearby triangle.  Let `‖n‖ = 1` and
`p - q = v`.  If `‖p-q‖ < ⟪n,p+q⟫`, then for every sufficiently small positive scale the
triangle with corners `n`, `ε•p`, and `ε•q` has perimeter below two. The error term `O(ε²)` is
given by an explicit quadratic estimate.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open scoped RealInnerProductSpace

/-- The three distances of the triangle at the normalized altitude and two scaled points. -/
def altitudePerimeter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n p q : E) (ε : ℝ) : ℝ :=
  dist n (ε • p) + dist (ε • p) (ε • q) + dist (ε • q) n

end HearingTetrahedra.FirstActive
