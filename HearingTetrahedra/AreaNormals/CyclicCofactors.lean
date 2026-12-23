import HearingTetrahedra.PairedAreas.PairedGram
import HearingTetrahedra.AreaNormals.PairedGram
import HearingTetrahedra.AreaNormals.OpenFeet
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Axial area Gram charts and cyclic cofactors

The inverse at equal multiplicity uses a common resultant axis, the heat-edge invariant, and a
sign exclusion for paired transverse Gram entries. This module constructs the axial chart,
calibrates its scalar energy to the heat invariant, realizes nondegenerate charts, and expresses
based-edge Gram entries as cyclic cofactor minors.
-/

noncomputable section
namespace HearingTetrahedra.AreaNormals.Cofactor
open TetraGram Matrix WithLp PairedAreas
open scoped RealInnerProductSpace

/-- Ordinary coordinate vectors underlying the repository's Euclidean points. -/
abbrev Vec := Fin 3 → ℝ

/-- Four-vector dot identity for cofactor minors. -/
theorem lagrange4 (a b c d : Vec) :
    (a ⨯₃ b) ⬝ᵥ (c ⨯₃ d) = (a ⬝ᵥ c)*(b ⬝ᵥ d) - (a ⬝ᵥ d)*(b ⬝ᵥ c) := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_two]; ring

/-- Squared norm of the common resultant from the weighted Gram. -/
def pairResultantSq (v : Face → Point) (hv : AffineIndependent ℝ v)
    (ρ : Equiv.Perm Face) : ℝ :=
  faceArea v (ρ 0)^2+faceArea v (ρ 1)^2+2*(areaGram v hv).gram (ρ 0) (ρ 1)

/-- Outward global orientation does not change the area Gram. -/
theorem outward_dot (v : Face → Point) (hv : AffineIndependent ℝ v) (i j : Face) :
    AreaNormals.outwardAreaVector v i ⬝ᵥ AreaNormals.outwardAreaVector v j =
      (areaGram v hv).gram i j := by
  by_cases h : 0 < signedContent v
  · simp only [AreaNormals.outwardAreaVector,if_pos h,neg_dotProduct,dotProduct_neg,neg_neg]
    exact PairedAreas.areaVector_dot v hv i j
  · simpa only [AreaNormals.outwardAreaVector,if_neg h] using PairedAreas.areaVector_dot v hv i j

end HearingTetrahedra.AreaNormals.Cofactor
