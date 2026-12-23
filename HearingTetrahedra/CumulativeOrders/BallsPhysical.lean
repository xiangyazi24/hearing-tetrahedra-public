import HearingTetrahedra.CumulativeOrders.BallsAngles
import HearingTetrahedra.CumulativeOrders.NormalsScale
import HearingTetrahedra.FourFacePaths.Split

/-!
# The strict opening inequalities on a physical return

The enclosing-ball comparison is applied to the four outward gradients of the tetrahedron. The
opening of each triangle is the interior dihedral of its return edge.
-/

noncomputable section

namespace HearingTetrahedra.CumulativeOrders

open TetraGram FourFacePaths SkewLines Matrix WithLp Real InnerProductGeometry
open scoped RealInnerProductSpace

/-- The cumulative order frame of an opposite-edge pair, using the
outward gradients rather than the commonly scaled area vectors. -/
def returnFrame (v : Face → Point) (σ : Equiv.Perm Face) : Point × Point × Point :=
  let X := toLp 2 (outwardGradient v (σ 0))
  let Z := X + toLp 2 (outwardGradient v (σ 1))
  let Y := -toLp 2 (outwardGradient v (σ 2))
  (Z, X, Y)

/-- The three cumulative order points are affinely independent with zero,
because their determinant is the determinant of three distinct gradients. -/
theorem returnFrame_affineIndependent (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) :
    AffineIndependent ℝ (![0, (returnFrame v σ).2.1, (returnFrame v σ).1,
      (returnFrame v σ).2.2] : Fin 4 → Point) := by
  let p := outwardGradient v (σ 0)
  let q := outwardGradient v (σ 1)
  let r := outwardGradient v (σ 2)
  let Q : Face → Point := ![0, toLp 2 p, toLp 2 p + toLp 2 q, -toLp 2 r]
  change AffineIndependent ℝ Q
  apply (signedContent_ne_zero_iff Q).mp
  have he : signedContent Q = -(p ⬝ᵥ (q ⨯₃ r)) := by
    change ofLp (toLp 2 p - 0) ⬝ᵥ
      (ofLp ((toLp 2 p + toLp 2 q) - 0) ⨯₃ ofLp (-toLp 2 r - 0)) = _
    simp only [sub_zero, ofLp_add, ofLp_neg, ofLp_toLp, map_neg, dotProduct_neg,
      LinearMap.map_add₂, dotProduct_add, dot_self_cross, zero_add]
  have hd := outwardGradient_abs_det v hv
    (σ.injective.ne (by decide : (0 : Face) ≠ 1))
    (σ.injective.ne (by decide : (0 : Face) ≠ 2))
    (σ.injective.ne (by decide : (1 : Face) ≠ 2))
  rw [he, neg_ne_zero]
  apply abs_ne_zero.mp
  rw [hd]
  exact inv_ne_zero (mul_ne_zero (by norm_num) (volume_pos v hv).ne')

end HearingTetrahedra.CumulativeOrders
