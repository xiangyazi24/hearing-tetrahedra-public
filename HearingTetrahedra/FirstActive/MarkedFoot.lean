import HearingTetrahedra.FirstActive.TwoMirrorSupply

/-!
# The open common foot for a two-mirror contact

If `Q=C+D`, the common foot on the edge opposite the mirrors has coordinates `C·Q/|Q|²` and
`D·Q/|Q|²`.  Positive projections make it an open edge point, and subtracting `Q/|Q|²` gives the
common foot on the mirror edge.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open WedgeBounds
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

/-- The common foot on the edge opposite the two mirror faces, with its first
barycentric coordinate given by the positive mirror projection. -/
def markedFoot (v : Face → Point) (_a _b c d : Face) : Point :=
  v c + (⟪grad v d, grad v c + grad v d⟫ / ‖grad v c + grad v d‖ ^ 2) • (v d - v c)

namespace markedFoot

variable {v : Face → Point} {a b c d : Face}
variable (hv : AffineIndependent ℝ v)
include hv

/-- The marked foot has the displayed first coordinate. -/
theorem bary_c (hf : Four a b c d) : bary v c (markedFoot v a b c d) =
    ⟪grad v c, grad v c + grad v d⟫ / ‖grad v c + grad v d‖ ^ 2 := by
  rw [markedFoot, bary_add_smul]
  have hcd : ⟪grad v c, v d - v c⟫ = -1 := by
    rw [← bary_sub, bary_vertex v hv, bary_vertex v hv]
    simp [hf.cd]
  rw [hcd, bary_vertex v hv]
  have hQ : ‖grad v c + grad v d‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inv_pos.mp (pairWidth_pos v hv c d hf.cd)).ne'
  have hsum : ⟪grad v c, grad v c + grad v d⟫ + ⟪grad v d, grad v c + grad v d⟫ =
      ‖grad v c + grad v d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  have hcancel : (‖grad v c + grad v d‖ ^ 2)⁻¹ *
      (⟪grad v c, grad v c + grad v d⟫ + ⟪grad v d, grad v c + grad v d⟫) = 1 := by
    rw [hsum, inv_mul_cancel₀ hQ]
  have hlin : 1 = (‖grad v c + grad v d‖ ^ 2)⁻¹ * ⟪grad v c, grad v c + grad v d⟫ +
      (‖grad v c + grad v d‖ ^ 2)⁻¹ * ⟪grad v d, grad v c + grad v d⟫ := by
    calc
      1 = (‖grad v c + grad v d‖ ^ 2)⁻¹ *
          (⟪grad v c, grad v c + grad v d⟫ + ⟪grad v d, grad v c + grad v d⟫) := hcancel.symm
      _ = _ := by ring
  simp only [if_pos] at *
  linear_combination hlin

/-- The marked foot has the complementary second coordinate. -/
theorem bary_d (hf : Four a b c d) : bary v d (markedFoot v a b c d) =
    ⟪grad v d, grad v c + grad v d⟫ / ‖grad v c + grad v d‖ ^ 2 := by
  rw [markedFoot, bary_add_smul]
  have hdd : ⟪grad v d, v d - v c⟫ = 1 := by
    rw [← bary_sub, bary_vertex v hv, bary_vertex v hv]
    simp [hf.cd.symm]
  rw [hdd, bary_vertex v hv]
  simp [hf.cd.symm]

/-- The first remaining coordinate vanishes at the marked foot. -/
theorem bary_a (hf : Four a b c d) : bary v a (markedFoot v a b c d) = 0 := by
  rw [markedFoot, bary_add_smul, bary_vertex v hv,
    grad_inner_vertex_sub hv hf.ad hf.ac, mul_zero, add_zero]
  simp [hf.ac]

/-- The second remaining coordinate vanishes at the marked foot. -/
theorem bary_b (hf : Four a b c d) : bary v b (markedFoot v a b c d) = 0 := by
  rw [markedFoot, bary_add_smul, bary_vertex v hv,
    grad_inner_vertex_sub hv hf.bd hf.bc, mul_zero, add_zero]
  simp [hf.bc]

/-- Positive mirror projections make the marked foot an open edge point. -/
theorem coordinates_pos (hf : Four a b c d)
    (hc : 0 < ⟪grad v c, grad v c + grad v d⟫)
    (hd : 0 < ⟪grad v d, grad v c + grad v d⟫) :
    0 < bary v c (markedFoot v a b c d) ∧ 0 < bary v d (markedFoot v a b c d) := by
  have hpos : 0 < ‖grad v c + grad v d‖ :=
    inv_pos.mp (pairWidth_pos v hv c d hf.cd)
  have hQ : 0 < ‖grad v c + grad v d‖ ^ 2 := pow_pos hpos 2
  rw [bary_c hv hf, bary_d hv hf]
  exact ⟨div_pos hc hQ, div_pos hd hQ⟩

/-- The marked foot lies in the closed solid. -/
theorem inside (hf : Four a b c d)
    (hc : 0 < ⟪grad v c, grad v c + grad v d⟫)
    (hd : 0 < ⟪grad v d, grad v c + grad v d⟫) : Inside v (markedFoot v a b c d) := by
  obtain ⟨hcpos, hdpos⟩ := coordinates_pos hv hf hc hd
  intro i
  rcases four_label_cases hf i with rfl | rfl | rfl | rfl
  · rw [bary_a hv hf]
  · rw [bary_b hv hf]
  · exact hcpos.le
  · exact hdpos.le

/-- The marked foot is incident to each face opposite a mirror face. -/
theorem mem_a (hf : Four a b c d) : a ∈ faces v (markedFoot v a b c d) :=
  mem_faces.mpr (bary_a hv hf)

/-- The marked foot is incident to the second face opposite a mirror face. -/
theorem mem_b (hf : Four a b c d) : b ∈ faces v (markedFoot v a b c d) :=
  mem_faces.mpr (bary_b hv hf)

/-- The opposite foot has zero first-mirror coordinate. -/
theorem bary_c_opposite (hf : Four a b c d) :
    bary v c (markedFoot v a b c d - (‖grad v c + grad v d‖ ^ 2)⁻¹ • (grad v c + grad v d)) = 0 := by
  rw [sub_eq_add_neg, ← neg_smul, bary_add_smul, bary_c hv hf, div_eq_mul_inv]
  ring

/-- The opposite foot has zero second-mirror coordinate. -/
theorem bary_d_opposite (hf : Four a b c d) :
    bary v d (markedFoot v a b c d - (‖grad v c + grad v d‖ ^ 2)⁻¹ • (grad v c + grad v d)) = 0 := by
  rw [sub_eq_add_neg, ← neg_smul, bary_add_smul, bary_d hv hf, div_eq_mul_inv]
  ring

/-- The opposite foot has the complementary line representation. -/
theorem opposite_line_form (hf : Four a b c d) : (markedFoot v a b c d - (‖grad v c + grad v d‖ ^ 2)⁻¹ • (grad v c + grad v d)) =
    v a + bary v b ((markedFoot v a b c d - (‖grad v c + grad v d‖ ^ 2)⁻¹ • (grad v c + grad v d))) • (v b - v a) := by
  have hf' : Four c d a b :=
    ⟨hf.cd, hf.ac.symm, hf.bc.symm, hf.ad.symm, hf.bd.symm, hf.ab⟩
  exact ProductEndpoint.point_eq_two_vertices_line hv hf'
    (mem_faces.mpr (bary_c_opposite hv hf)) (mem_faces.mpr (bary_d_opposite hv hf))

omit hv in
/-- The constructed displacement is the mirror resultant scaled by its
reciprocal squared length. -/
theorem displacement (_hf : Four a b c d) : markedFoot v a b c d - (markedFoot v a b c d - (‖grad v c + grad v d‖ ^ 2)⁻¹ • (grad v c + grad v d)) =
    (‖grad v c + grad v d‖ ^ 2)⁻¹ • (grad v c + grad v d) := by
  abel

/-- The constructed displacement is perpendicular to the active edge. -/
theorem displacement_perp_active (hf : Four a b c d) :
    ⟪markedFoot v a b c d - (markedFoot v a b c d - (‖grad v c + grad v d‖ ^ 2)⁻¹ • (grad v c + grad v d)), v b - v a⟫ = 0 := by
  rw [displacement hf, real_inner_smul_left]
  have hsum : grad v c + grad v d = -(grad v a + grad v b) := by
    have hs := grad_sum v
    rw [sum_four_eq hf] at hs
    calc
      grad v c + grad v d =
          (grad v a + grad v b + grad v c + grad v d) - (grad v a + grad v b) := by abel
      _ = 0 - (grad v a + grad v b) := by rw [hs]
      _ = -(grad v a + grad v b) := by abel
  rw [hsum, inner_neg_left, inner_add_left]
  have ha : ⟪grad v a, v b - v a⟫ = -1 := by
    rw [← bary_sub, bary_vertex v hv, bary_vertex v hv]
    simp [hf.ab]
  have hb : ⟪grad v b, v b - v a⟫ = 1 := by
    rw [← bary_sub, bary_vertex v hv, bary_vertex v hv]
    simp [hf.ab.symm]
  rw [ha, hb]
  ring

/-- The constructed displacement is perpendicular to the mirror edge. -/
theorem displacement_perp_mirror (hf : Four a b c d) :
    ⟪markedFoot v a b c d - (markedFoot v a b c d - (‖grad v c + grad v d‖ ^ 2)⁻¹ • (grad v c + grad v d)), v d - v c⟫ = 0 := by
  rw [displacement hf, real_inner_smul_left, inner_add_left]
  have hc : ⟪grad v c, v d - v c⟫ = -1 := by
    rw [← bary_sub, bary_vertex v hv, bary_vertex v hv]
    simp [hf.cd]
  have hd : ⟪grad v d, v d - v c⟫ = 1 := by
    rw [← bary_sub, bary_vertex v hv, bary_vertex v hv]
    simp [hf.cd.symm]
  rw [hc, hd]
  ring

/-- The constructed opposite point is the library's opposite-foot projection. -/
theorem oppositeFoot_eq (hf : Four a b c d) :
    oppositeFoot v a b (markedFoot v a b c d) =
      (markedFoot v a b c d - (‖grad v c + grad v d‖ ^ 2)⁻¹ • (grad v c + grad v d)) := by
  let M := markedFoot v a b c d
  let Q := grad v c + grad v d
  let O := M - (‖Q‖ ^ 2)⁻¹ • Q
  change oppositeFoot v a b M = O
  have hline : O = v a + bary v b O • (v b - v a) := opposite_line_form hv hf
  have hperp : ⟪M - O, v b - v a⟫ = 0 := displacement_perp_active hv hf
  have hform : M - v a = (M - O) + bary v b O • (v b - v a) := by
    have h : M - v a =
        M - (v a + bary v b O • (v b - v a)) + bary v b O • (v b - v a) := by
      abel
    rw [← hline] at h
    exact h
  have hdot : ⟪v b - v a, M - O⟫ = 0 := by
    rw [real_inner_comm]
    exact hperp
  have htrans : transverse (v b - v a) (M - v a) = M - O := by
    rw [hform]
    simp only [map_add, map_smul, transverse_of_inner_zero hdot,
      transverse_self, smul_zero, add_zero]
  have hopp : oppositeFoot v a b M = M - transverse (v b - v a) (M - v a) := by
    rw [oppositeFoot, transverse_apply]
    abel
  rw [hopp, htrans]
  abel

end markedFoot

end HearingTetrahedra.FirstActive
