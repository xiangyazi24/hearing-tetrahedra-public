import HearingTetrahedra.HeatPairs.Transition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular data for single-transition geometry

The strict optical inequality follows from two angular bounds for the pair of faces.  The remaining sections instantiate those bounds from tetrahedral
area normals.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open Real Set

/-- On the optical interval centered at `π`, cosine is strictly below its
endpoint value `cos(πν)`. -/
theorem optical_cosine_lt {ν φ : ℝ} (hν : ν < 2)
    (hl : 2 * π - π * ν < 2 * ν * φ) (hu : 2 * ν * φ < π * ν) :
    Real.cos (2 * ν * φ) < Real.cos (π * ν) := by
  have hνπ : π * ν < 2 * π := by nlinarith [Real.pi_pos]
  have hA₀ : π < (2 * ν * φ + π * ν) / 2 := by nlinarith
  have hA₁ : (2 * ν * φ + π * ν) / 2 < 2 * π := by nlinarith
  have hB₀ : -π < (2 * ν * φ - π * ν) / 2 := by nlinarith
  have hB₁ : (2 * ν * φ - π * ν) / 2 < 0 := by nlinarith
  have hsA : Real.sin ((2 * ν * φ + π * ν) / 2) < 0 := by
    rw [← Real.sin_sub_two_pi ((2 * ν * φ + π * ν) / 2)]
    apply Real.sin_neg_of_neg_of_neg_pi_lt <;> linarith
  have hsB := Real.sin_neg_of_neg_of_neg_pi_lt hB₁ hB₀
  have hprod : 0 < Real.sin ((2 * ν * φ + π * ν) / 2) *
      Real.sin ((2 * ν * φ - π * ν) / 2) := mul_pos_of_neg_of_neg hsA hsB
  have h := Real.cos_sub_cos (2 * ν * φ) (π * ν)
  nlinarith

end HearingTetrahedra.HeatPairs
