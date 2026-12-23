import HearingTetrahedra.TetraGram.Geometry

/-!
# Cross products of vectors in a normal section

The construction of the normal section uses the cross product both to identify the dihedral and
to compute the mirror displacement. The orthogonal complement of two independent directions is a
line.
-/

noncomputable section

namespace HearingTetrahedra.WedgeBounds

open TetraGram Matrix WithLp
open scoped RealInnerProductSpace

/-- The three-dimensional cross product in Euclidean space. -/
def pointCross (x y : Point) : Point := toLp 2 (ofLp x ⨯₃ ofLp y)

/-- In real Euclidean space the inner product is the dot product of coordinates. -/
theorem inner_coordinates (x y : Point) : ⟪x, y⟫ = ofLp x ⬝ᵥ ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The vector triple product is a linear combination of the inner pair. -/
theorem pointCross_triple (x y z : Point) :
    pointCross x (pointCross y z) = ⟪x, z⟫ • y - ⟪x, y⟫ • z := by
  simp only [pointCross, ofLp_toLp, inner_coordinates, cross_cross_eq_smul_sub_smul',
    dotProduct_comm (ofLp y) (ofLp x), toLp_sub, toLp_smul, toLp_ofLp]

/-- The inner product of cross products is the determinant of the pairwise inner products. -/
theorem inner_pointCross (a b c d : Point) :
    ⟪pointCross a b, pointCross c d⟫ =
      ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [inner_coordinates, pointCross, cross_dot_cross]

/-- Crossing with the axis multiplies each transverse norm by the norm of the axis. -/
theorem pointCross_norm {u x : Point} (hux : ⟪u, x⟫ = 0) :
    ‖pointCross u x‖ = ‖u‖ * ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [← real_inner_self_eq_norm_sq, inner_pointCross, hux, zero_mul,
    sub_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_pow]

/-- A vector orthogonal to two nonzero perpendicular vectors is a multiple of
their cross product. -/
theorem exists_pointCross_smul {u x n : Point} (hu : u ≠ 0) (hx : x ≠ 0)
    (hux : ⟪u, x⟫ = 0) (hnu : ⟪n, u⟫ = 0) (hnx : ⟪n, x⟫ = 0) :
    ∃ c : ℝ, c • pointCross u x = n := by
  have hz : ofLp u ⨯₃ ofLp x ≠ 0 := by
    intro h
    have hn := pointCross_norm hux
    rw [pointCross, h] at hn
    change ‖(0 : Point)‖ = _ at hn
    rw [norm_zero] at hn
    exact (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hx)).ne' hn.symm
  have hcross : ofLp u ⨯₃ ofLp x ⨯₃ ofLp n = 0 := by
    simp only [cross_cross_eq_smul_sub_smul, ← inner_coordinates, real_inner_comm n u,
      real_inner_comm n x, hnu, hnx, zero_smul, sub_zero]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • (ofLp u ⨯₃ ofLp x) = ofLp n := by
    exact not_forall_not.mp fun hn =>
      crossProduct_ne_zero_iff_linearIndependent.mpr
        ((LinearIndependent.pair_iff' hz).mpr hn) hcross
  exact ⟨c, by rw [pointCross, ← toLp_smul, hc, toLp_ofLp]⟩

end HearingTetrahedra.WedgeBounds
