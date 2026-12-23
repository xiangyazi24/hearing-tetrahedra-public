import HearingTetrahedra.Wave.FirstArrival.ContactKinds
import HearingTetrahedra.ContactTypes.SignGraph
import HearingTetrahedra.FirstActive.TwoMirrorAcute
import Mathlib.Analysis.Convex.Segment
import HearingTetrahedra.FirstActive.PlanarHinges
import HearingTetrahedra.FirstActive.ProductEndpoint.Clock

/-!
# Strict, acute first-arrival charts

For the types `interior 1` and `interior 2`, every active face pair has an open two-mirror competitor
attaining its own reflection lower bound. Hence the winning charts are
*exactly* the ties at the least active score; no tie-break by label or
analytic key is allowed. This is a statement about the tetrahedron
before wave-kernel expansion, not the analytic trace assertion.
-/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open HearingTetrahedra.CumulativeOrders HearingTetrahedra.ContactTypes
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

namespace HearingTetrahedra.Wave.FirstArrival

/-- The chart contains a triple of least perimeter among all feasible triples.
A tie is an attainment, not a strict inequality. -/
def ChartAttains (v : Face → Point) (a b c d : Face) : Prop :=
  ActiveEdge v a b ∧ ∃ x y z : Point, MarkedTriangle v a b c d x y z ∧
    ∀ u : Triple, FeasibleTriangle v u →
      trianglePerimeter (x, y, z) ≤ trianglePerimeter u

/-- Pairwise negative scalar products of the barycentric gradients. -/
def AllGradientPairsNegative (v : Face → Point) : Prop :=
  ∀ i j : Face, i ≠ j → ⟪grad v i, grad v j⟫ < 0

/-- Transfer negativity of the area-vector Gram matrix to barycentric units. -/
theorem allGradientPairsNegative_of_strict {v : Face → Point}
    (hv : AffineIndependent ℝ v) {m : ℕ} (hm : 2 ≤ m) (hs : Interior v m) :
    AllGradientPairsNegative v := by
  intro i j hij
  let u := (3 * volume v)⁻¹
  have hu : 0 < u := inv_pos.mpr (mul_pos (by norm_num) (volume_pos v hv))
  have he (k : Face) : toLp 2 (outwardGradient v k) = u • steps v k := by
    rw [outwardGradient_eq_outwardArea v hv k, steps, toLp_smul]
  have hn : ⟪toLp 2 (outwardGradient v i), toLp 2 (outwardGradient v j)⟫ < 0 := by
    rw [he i, he j]
    simpa only [real_inner_smul_left, real_inner_smul_right] using
      mul_neg_of_pos_of_neg hu (mul_neg_of_pos_of_neg hu (strict_outward_inner_neg hv hm hs i j hij))
  simpa only [outwardGradient, toLp_ofLp, inner_neg_left, inner_neg_right, neg_neg] using hn

end HearingTetrahedra.Wave.FirstArrival
