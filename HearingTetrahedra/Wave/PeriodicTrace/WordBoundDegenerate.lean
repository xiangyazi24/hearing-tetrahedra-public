import HearingTetrahedra.Wave.PeriodicTrace.Carriers

/-!
# Contact strata of a degenerate vertex matrix

A singular vertex matrix has zero signed content.  All barycentric gradients
then vanish, so membership in the solid and the active-face set are constant
in position.  In particular, there are no spatial changes of contact stratum
in this case.
-/

noncomputable section

namespace HearingTetrahedra.FourFacePaths

open TetraGram

/-- Every barycentric gradient vanishes for a singular vertex matrix. -/
theorem grad_eq_zero_of_not_affineIndependent {v : Face → Point}
    (hv : ¬ AffineIndependent ℝ v) (i : Face) : grad v i = 0 := by
  have hs : signedContent v = 0 := by
    by_contra hs
    exact hv ((signedContent_ne_zero_iff v).mp hs)
  rw [grad, hs, inv_zero, zero_smul]

/-- Barycentric coordinates of a singular vertex matrix are constant. -/
theorem bary_eq_if_of_not_affineIndependent {v : Face → Point}
    (hv : ¬ AffineIndependent ℝ v) (i : Face) (x : Point) :
    bary v i x = if i = 0 then 1 else 0 := by
  rw [bary, grad_eq_zero_of_not_affineIndependent hv, inner_zero_left, add_zero]

end HearingTetrahedra.FourFacePaths
