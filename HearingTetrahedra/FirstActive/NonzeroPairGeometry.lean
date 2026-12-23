import HearingTetrahedra.FirstActive.NonzeroPair

/-!
# The two first-active contact models for the type `pair false`

Away from the hinge, the common-foot construction supplies an open two-mirror triangle on `bd`
with mirrors `a,c`. On the hinge, the same construction on `ac` gives a doubled common
perpendicular.  
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

namespace NonzeroPairChart

variable {w : Face → Point} (C : NonzeroPairChart w)

/-- The four relabeled faces form a distinct-label scheme. -/
theorem four : Four (C.σ 0) (C.σ 1) (C.σ 2) (C.σ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply C.σ.injective.ne <;> decide

/-- The active-`ac`, mirror-`bd` label scheme. -/
theorem four_ac : Four (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply C.σ.injective.ne <;> decide

/-- The active-`bd`, mirror-`ac` label scheme. -/
theorem four_bd : Four (C.σ 1) (C.σ 3) (C.σ 0) (C.σ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply C.σ.injective.ne <;> decide

/-- The resultant opposite `a+c` has the same squared length `U`. -/
theorem resultant_bd : ‖grad w (C.σ 1) + grad w (C.σ 3)‖ ^ 2 = C.U := by
  have hs := grad_sum w
  rw [sum_four_eq C.four] at hs
  have heq : grad w (C.σ 1) + grad w (C.σ 3) =
      -(grad w (C.σ 0) + grad w (C.σ 2)) := by
    calc
      grad w (C.σ 1) + grad w (C.σ 3) =
          (grad w (C.σ 0) + grad w (C.σ 1) + grad w (C.σ 2) + grad w (C.σ 3)) -
            (grad w (C.σ 0) + grad w (C.σ 2)) := by abel
      _ = -(grad w (C.σ 0) + grad w (C.σ 2)) := by rw [hs]; abel
  rw [heq, norm_neg, C.resultant_ac]
  rfl

/-- The resultant opposite `a+d` has complementary squared length. -/
theorem resultant_bc : ‖grad w (C.σ 1) + grad w (C.σ 2)‖ ^ 2 = 1 - C.U := by
  have hs := grad_sum w
  rw [sum_four_eq C.four] at hs
  have heq : grad w (C.σ 1) + grad w (C.σ 2) =
      -(grad w (C.σ 0) + grad w (C.σ 3)) := by
    calc
      grad w (C.σ 1) + grad w (C.σ 2) =
          (grad w (C.σ 0) + grad w (C.σ 1) + grad w (C.σ 2) + grad w (C.σ 3)) -
            (grad w (C.σ 0) + grad w (C.σ 3)) := by abel
      _ = -(grad w (C.σ 0) + grad w (C.σ 3)) := by rw [hs]; abel
  rw [heq, norm_neg, C.resultant_ad]
  rfl

/-- The first mirror projection for the off-hinge triangle is positive. -/
theorem projection_a : 0 < ⟪grad w (C.σ 0), grad w (C.σ 0) + grad w (C.σ 2)⟫ := by
  rw [inner_add_right, real_inner_self_eq_norm_sq, C.norm_a, C.dot_ac]
  nlinarith [mul_pos C.hx0 (sub_pos.mpr C.hy1), C.hH]

/-- The second mirror projection for the off-hinge triangle is positive. -/
theorem projection_c : 0 < ⟪grad w (C.σ 2), grad w (C.σ 0) + grad w (C.σ 2)⟫ := by
  have hcomm : ⟪grad w (C.σ 2), grad w (C.σ 0)⟫ =
      ⟪grad w (C.σ 0), grad w (C.σ 2)⟫ := real_inner_comm _ _
  rw [inner_add_right, hcomm, real_inner_self_eq_norm_sq, C.norm_c, C.dot_ac]
  nlinarith [mul_pos C.hy0 (sub_pos.mpr C.hx1), C.hH]

/-- The first mirror projection for the hinge perpendicular is positive. -/
theorem projection_b : 0 < ⟪grad w (C.σ 1), grad w (C.σ 1) + grad w (C.σ 3)⟫ := by
  rw [inner_add_right, real_inner_self_eq_norm_sq, C.norm_b, C.dot_bd]
  nlinarith [mul_pos (sub_pos.mpr C.hx1) C.hy0, C.hH]

/-- The second mirror projection for the hinge perpendicular is positive. -/
theorem projection_d : 0 < ⟪grad w (C.σ 3), grad w (C.σ 1) + grad w (C.σ 3)⟫ := by
  have hcomm : ⟪grad w (C.σ 3), grad w (C.σ 1)⟫ =
      ⟪grad w (C.σ 1), grad w (C.σ 3)⟫ := real_inner_comm _ _
  rw [inner_add_right, hcomm, real_inner_self_eq_norm_sq, C.norm_d, C.dot_bd]
  nlinarith [mul_pos (sub_pos.mpr C.hy1) C.hx0, C.hH]

/-- The mirror pairing `a·c` is negative. -/
theorem dot_ac_neg : ⟪grad w (C.σ 0), grad w (C.σ 2)⟫ < 0 := by
  have hxy : 0 < C.x * C.y := mul_pos C.hx0 C.hy0
  have hHsq : C.H ^ 2 < (C.x * C.y) ^ 2 := by
    have hD := C.D_pos
    dsimp only [D] at hD
    calc
      C.H ^ 2 < C.x * C.y * (C.u * C.v) := by nlinarith only [hD]
      _ ≤ C.x * C.y * (C.x * C.y) := mul_le_mul_of_nonneg_left C.xy_ge_uv hxy.le
      _ = (C.x * C.y) ^ 2 := by ring
  have hlt : C.H < C.x * C.y := (sq_lt_sq₀ C.hH.le hxy.le).mp hHsq
  rw [C.dot_ac]
  linarith

/-- The common marked foot on `bd` for the off-hinge triangle. -/
def offFoot : Point := markedFoot w (C.σ 1) (C.σ 3) (C.σ 0) (C.σ 2)

/-- The common marked foot on `ac` for the hinge perpendicular. -/
def hingeFoot : Point := markedFoot w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3)

/-- The open two-mirror sign certificate on `bd`, given its active-angle bound. -/
theorem offMirrorSigns (hact : ActiveEdge w (C.σ 1) (C.σ 3)) :
    MirrorSigns w (C.σ 1) (C.σ 3) (C.σ 0) (C.σ 2) C.offFoot := by
  have hcoords := markedFoot.coordinates_pos C.independent C.four_bd C.projection_a C.projection_c
  refine ⟨C.independent, C.four_bd, hact,
    markedFoot.mem_a C.independent C.four_bd,
    markedFoot.mem_b C.independent C.four_bd,
    hcoords.1, hcoords.2, C.dot_ac_neg, C.projection_a, C.projection_c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_comm, C.right_ab]
  · rw [C.dot_bc]
    nlinarith [mul_pos (sub_pos.mpr C.hx1) C.hy0, C.hH]
  · exact Or.inr (by
      rw [C.dot_bc]
      nlinarith [mul_pos (sub_pos.mpr C.hx1) C.hy0, C.hH])
  · rw [real_inner_comm, C.dot_ad]
    nlinarith [mul_pos C.hx0 (sub_pos.mpr C.hy1), C.hH]
  · rw [real_inner_comm, C.right_cd]
  · exact Or.inl (by
      rw [real_inner_comm, C.dot_ad]
      nlinarith [mul_pos C.hx0 (sub_pos.mpr C.hy1), C.hH])

/-- The distance from a common marked foot to its opposite foot is the
reciprocal length of the mirror resultant. -/
theorem dist_markedFoot_oppositeFoot {a b c d : Face}
    (hv : AffineIndependent ℝ w) (hf : Four a b c d) :
    dist (markedFoot w a b c d) (oppositeFoot w a b (markedFoot w a b c d)) =
      ‖grad w c + grad w d‖⁻¹ := by
  rw [markedFoot.oppositeFoot_eq hv hf, dist_eq_norm, markedFoot.displacement hf]
  have hQ : 0 < ‖grad w c + grad w d‖ := inv_pos.mp (pairWidth_pos w hv c d hf.cd)
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖grad w c + grad w d‖))]
  field_simp [hQ.ne']

/-- The off-hinge two-mirror triangle has the reflection-developed perimeter. -/
theorem offTriangle_exists (hact : ActiveEdge w (C.σ 1) (C.σ 3)) :
    ∃ t : Triple, FeasibleTriangle w t ∧ trianglePerimeter t =
      2 * Real.sin (dihedral w (C.σ 0) (C.σ 2)) *
        ‖grad w (C.σ 0) + grad w (C.σ 2)‖⁻¹ := by
  let G := C.offMirrorSigns hact
  refine ⟨(C.offFoot, G.Y, G.Z), G.feasible_and_perimeter.1, ?_⟩
  rw [G.feasible_and_perimeter.2]
  exact congrArg (fun r : ℝ => 2 * Real.sin (dihedral w (C.σ 0) (C.σ 2)) * r)
    (dist_markedFoot_oppositeFoot C.independent C.four_bd)

/-- The opposite foot lies in the closed solid when the two active-face
pairings with the mirror resultant are negative. -/
theorem oppositeFoot_inside {a b c d : Face}
    (hv : AffineIndependent ℝ w) (hf : Four a b c d)
    (ha : ⟪grad w a, grad w c + grad w d⟫ < 0)
    (hb : ⟪grad w b, grad w c + grad w d⟫ < 0) :
    Inside w (oppositeFoot w a b (markedFoot w a b c d)) := by
  rw [markedFoot.oppositeFoot_eq hv hf]
  have hQ : 0 < (‖grad w c + grad w d‖ ^ 2)⁻¹ :=
    inv_pos.mpr (sq_pos_of_pos (inv_pos.mp (pairWidth_pos w hv c d hf.cd)))
  have ha_pos : 0 < bary w a (markedFoot w a b c d -
      (‖grad w c + grad w d‖ ^ 2)⁻¹ • (grad w c + grad w d)) := by
    rw [sub_eq_add_neg, ← neg_smul, bary_add_smul, markedFoot.bary_a hv hf]
    simpa only [zero_add, mul_neg, neg_mul] using mul_pos hQ (neg_pos.mpr ha)
  have hb_pos : 0 < bary w b (markedFoot w a b c d -
      (‖grad w c + grad w d‖ ^ 2)⁻¹ • (grad w c + grad w d)) := by
    rw [sub_eq_add_neg, ← neg_smul, bary_add_smul, markedFoot.bary_b hv hf]
    simpa only [zero_add, mul_neg, neg_mul] using mul_pos hQ (neg_pos.mpr hb)
  intro i
  rcases four_label_cases hf i with rfl | rfl | rfl | rfl
  · exact ha_pos.le
  · exact hb_pos.le
  · rw [markedFoot.bary_c_opposite hv hf]
  · rw [markedFoot.bary_d_opposite hv hf]

/-- The opposite foot of the hinge perpendicular belongs to the closed solid. -/
theorem hinge_opposite_inside :
    Inside w (oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot) := by
  have haQ : ⟪grad w (C.σ 0), grad w (C.σ 1) + grad w (C.σ 3)⟫ < 0 := by
    rw [inner_add_right, C.right_ab, C.dot_ad]
    nlinarith [mul_pos C.hx0 (sub_pos.mpr C.hy1), C.hH]
  have hcQ : ⟪grad w (C.σ 2), grad w (C.σ 1) + grad w (C.σ 3)⟫ < 0 := by
    have hcomm : ⟪grad w (C.σ 2), grad w (C.σ 1)⟫ =
        ⟪grad w (C.σ 1), grad w (C.σ 2)⟫ := real_inner_comm _ _
    rw [inner_add_right, hcomm, C.dot_bc, C.right_cd]
    nlinarith [mul_pos (sub_pos.mpr C.hx1) C.hy0, C.hH]
  exact oppositeFoot_inside C.independent C.four_ac haQ hcQ

/-- The first mirror coordinate vanishes at the hinge opposite foot. -/
theorem hinge_opposite_bary_b :
    bary w (C.σ 1) (oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot) = 0 := by
  change bary w (C.σ 1) (oppositeFoot w (C.σ 0) (C.σ 2)
    (markedFoot w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3))) = 0
  rw [markedFoot.oppositeFoot_eq C.independent C.four_ac]
  exact markedFoot.bary_c_opposite C.independent C.four_ac

/-- The second mirror coordinate vanishes at the hinge opposite foot. -/
theorem hinge_opposite_bary_d :
    bary w (C.σ 3) (oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot) = 0 := by
  change bary w (C.σ 3) (oppositeFoot w (C.σ 0) (C.σ 2)
    (markedFoot w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3))) = 0
  rw [markedFoot.oppositeFoot_eq C.independent C.four_ac]
  exact markedFoot.bary_d_opposite C.independent C.four_ac

/-- The hinge contact with the opposite foot repeated twice is feasible. -/
theorem hinge_feasible (hact : ActiveEdge w (C.σ 0) (C.σ 2)) :
    FeasibleTriangle w (C.hingeFoot,
      oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot,
      oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot) := by
  have hX : Inside w C.hingeFoot := by
    change Inside w (markedFoot w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3))
    exact markedFoot.inside C.independent C.four_ac C.projection_b C.projection_d
  have hO := C.hinge_opposite_inside
  refine ⟨hX, hO, hO, ⟨C.σ 0, C.σ 2, hact,
    markedFoot.mem_a C.independent C.four_ac,
    markedFoot.mem_b C.independent C.four_ac⟩, ?_⟩
  intro i
  rcases four_label_cases C.four_ac i with rfl | rfl | rfl | rfl
  · exact Or.inl (markedFoot.mem_a C.independent C.four_ac)
  · exact Or.inl (markedFoot.mem_b C.independent C.four_ac)
  · exact Or.inr (Or.inl (mem_faces.mpr C.hinge_opposite_bary_b))
  · exact Or.inr (Or.inr (mem_faces.mpr C.hinge_opposite_bary_d))

/-- The hinge center distance is the reciprocal `bd` resultant length. -/
theorem hinge_distance :
    dist C.hingeFoot (oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot) =
      ‖grad w (C.σ 1) + grad w (C.σ 3)‖⁻¹ := by
  change dist (markedFoot w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3))
    (oppositeFoot w (C.σ 0) (C.σ 2)
      (markedFoot w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3))) = _
  exact dist_markedFoot_oppositeFoot C.independent C.four_ac

/-- The doubled hinge perpendicular has perimeter `2*dHinge`. -/
theorem hinge_perimeter :
    trianglePerimeter (C.hingeFoot,
      oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot,
      oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot) = 2 * C.dHinge := by
  change dist C.hingeFoot (oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot) +
    dist (oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot)
      (oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot) +
    dist (oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot) C.hingeFoot = _
  rw [dist_self, add_zero, dist_comm (oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot),
    C.hinge_distance]
  have hnorm : ‖grad w (C.σ 1) + grad w (C.σ 3)‖ = Real.sqrt C.U := by
    rw [← C.resultant_bd, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]
  simp only [dHinge, one_div]
  ring

/-- The hinge contact is a doubled common perpendicular attaining `2*dHinge`. -/
theorem hingeTriangle_exists (hact : ActiveEdge w (C.σ 0) (C.σ 2)) :
    ∃ t : Triple, FeasibleTriangle w t ∧ trianglePerimeter t = 2 * C.dHinge :=
  ⟨_, C.hinge_feasible hact, C.hinge_perimeter⟩

end NonzeroPairChart

end HearingTetrahedra.FirstActive
