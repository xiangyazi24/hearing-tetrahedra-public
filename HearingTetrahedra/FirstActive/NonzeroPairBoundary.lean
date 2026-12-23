import HearingTetrahedra.FirstActive.NonzeroPairActive

/-!
# The second off-hinge contact at the normalization boundary

When `x+y=1`, the complementary coordinates are `u=y` and `v=x`.  Thus `ac` is active as well as
`bd`, and the common-foot construction with mirrors `b,d` gives the second two-mirror triangle
with the same perimeter `2*dOff`.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

namespace NonzeroPairChart

variable {w : Face → Point} (C : NonzeroPairChart w)

/-- At `x+y=1`, the cross edge `ac` is active. -/
theorem active_ac_of_sum_one (hs : C.x + C.y = 1) : ActiveEdge w (C.σ 0) (C.σ 2) := by
  have hu : C.u = C.y := by dsimp only [u]; linarith
  have hv : C.v = C.x := by dsimp only [v]; linarith
  apply activeEdge_of_short_resultant C.independent C.four_ac.ab C.dot_ac_neg
  · apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [C.norm_a, C.resultant_ac]
    have h := C.U_gt_v
    rwa [hv] at h
  · apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [C.norm_c, C.resultant_ac]
    have h := C.U_gt_u
    rwa [hu] at h

/-- At `x+y=1`, the mirror pairing `b·d` is negative. -/
theorem dot_bd_neg_of_sum_one (hs : C.x + C.y = 1) :
    ⟪grad w (C.σ 1), grad w (C.σ 3)⟫ < 0 := by
  have heq : C.x * C.y = C.u * C.v := C.xy_eq_uv_iff.mpr hs
  have h := C.two_H_lt_xy_add_uv
  rw [C.dot_bd]
  nlinarith

/-- The second open two-mirror sign certificate, on `ac` with mirrors `b,d`. -/
theorem boundaryMirrorSigns (hs : C.x + C.y = 1) :
    MirrorSigns w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3) C.hingeFoot := by
  have hcoords := markedFoot.coordinates_pos C.independent C.four_ac C.projection_b C.projection_d
  refine ⟨C.independent, C.four_ac, C.active_ac_of_sum_one hs,
    markedFoot.mem_a C.independent C.four_ac,
    markedFoot.mem_b C.independent C.four_ac,
    hcoords.1, hcoords.2, C.dot_bd_neg_of_sum_one hs, C.projection_b, C.projection_d,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.right_ab]
  · rw [C.dot_ad]
    nlinarith [mul_pos C.hx0 (sub_pos.mpr C.hy1), C.hH]
  · exact Or.inr (by
      rw [C.dot_ad]
      nlinarith [mul_pos C.hx0 (sub_pos.mpr C.hy1), C.hH])
  · rw [real_inner_comm, C.dot_bc]
    nlinarith [mul_pos (sub_pos.mpr C.hx1) C.hy0, C.hH]
  · rw [C.right_cd]
  · exact Or.inl (by
      rw [real_inner_comm, C.dot_bc]
      nlinarith [mul_pos (sub_pos.mpr C.hx1) C.hy0, C.hH])

end NonzeroPairChart

end HearingTetrahedra.FirstActive
