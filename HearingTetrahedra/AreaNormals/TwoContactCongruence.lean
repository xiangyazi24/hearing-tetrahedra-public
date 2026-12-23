import HearingTetrahedra.AreaNormals.TwoContactGram
import HearingTetrahedra.AreaNormals.Volume
import HearingTetrahedra.TetraGram
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases

/-!
# Congruence of tetrahedra of the type `single false`

For two tetrahedra of this type, closure and the two balance relations express the Gram matrix of
the four area vectors in terms of three lengths and one off-diagonal entry.
-/

noncomputable section

namespace HearingTetrahedra.AreaNormals.TwoContactCongruence

open Matrix WithLp TetraGram

open scoped InnerProductSpace

/-- An oriented area vector has dot product equal to one quarter of the inner
product of the corresponding double-area normal. -/
theorem areaVector_inner (v : Face → Point) (i j : Face) :
    AreaNormals.areaVector v i ⬝ᵥ AreaNormals.areaVector v j =
      ⟪normal v i, normal v j⟫_ℝ / 4 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, normal, normal,
    ofLp_toLp, ofLp_toLp, AreaNormals.areaVector, AreaNormals.areaVector,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (faceCross v j) (faceCross v i)]
  ring

end HearingTetrahedra.AreaNormals.TwoContactCongruence
