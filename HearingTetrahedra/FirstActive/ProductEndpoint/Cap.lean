import HearingTetrahedra.FirstActive.ProductEndpoint.Contacts

/-!
# Planar cap coordinates and developed crossing order

For `U₀ = q'/Q²`, with `q' = Bⱼ+Bₖ`, the two normal coordinates are positive.  Linear
reflections at the planar faces put the two coordinate crossings in the required order on the
developed segment. The fold from this development to a triangle in the tetrahedron is in the file `Planar`.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive.ProductEndpoint

open FirstActive
open FourFacePaths TetraGram WedgeBounds
open InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace

/-- The foot `q'/Q²` in the base plane of the product cap. -/
def capFoot {v : Face → Point} (G : ProductGeometry v) : Point :=
  (‖altitudeNormals v G.j + altitudeNormals v G.k‖ ^ 2)⁻¹ •
    (altitudeNormals v G.j + altitudeNormals v G.k)

/-- The squared planar resultant is the displayed parameter combination. -/
theorem cap_planar_norm_sq {v : Face → Point} (G : ProductGeometry v) :
    ‖altitudeNormals v G.j + altitudeNormals v G.k‖ ^ 2 =
      ‖altitudeNormals v G.j‖ ^ 2 + ‖altitudeNormals v G.k‖ ^ 2 +
        2 * ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := by
  rw [norm_add_sq_real]
  ring

/-- The first normal coordinate of `U₀` is `(x-X)/Q²`. -/
theorem capFoot_inner_j {v : Face → Point} (G : ProductGeometry v) :
    ⟪altitudeNormals v G.j, capFoot G⟫ =
      (‖altitudeNormals v G.j‖ ^ 2 + ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) /
        (‖altitudeNormals v G.j‖ ^ 2 + ‖altitudeNormals v G.k‖ ^ 2 +
          2 * ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) := by
  rw [capFoot, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    cap_planar_norm_sq]
  have hq : 0 < ‖altitudeNormals v G.j‖ ^ 2 + ‖altitudeNormals v G.k‖ ^ 2 +
      2 * ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := by
    have h := sq_pos_of_pos (norm_pos_iff.mpr (product_planar_ne_zero G))
    rw [cap_planar_norm_sq] at h
    exact h
  field_simp [ne_of_gt hq]

/-- The second normal coordinate of `U₀` is `(y-X)/Q²`. -/
theorem capFoot_inner_k {v : Face → Point} (G : ProductGeometry v) :
    ⟪altitudeNormals v G.k, capFoot G⟫ =
      (‖altitudeNormals v G.k‖ ^ 2 + ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) /
      (‖altitudeNormals v G.j‖ ^ 2 + ‖altitudeNormals v G.k‖ ^ 2 +
        2 * ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) := by
  have hs : ⟪altitudeNormals v G.k, altitudeNormals v G.j⟫ =
      ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := real_inner_comm _ _
  rw [capFoot, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    cap_planar_norm_sq, hs]
  have hq : 0 < ‖altitudeNormals v G.j‖ ^ 2 + ‖altitudeNormals v G.k‖ ^ 2 +
      2 * ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := by
    have h := sq_pos_of_pos (norm_pos_iff.mpr (product_planar_ne_zero G))
    rw [cap_planar_norm_sq] at h
    exact h
  field_simp [ne_of_gt hq]
  ring

/-- Both planar coordinates of `U₀` are strictly positive. -/
theorem capFoot_inner_pos {v : Face → Point} (G : ProductGeometry v) :
    0 < ⟪altitudeNormals v G.j, capFoot G⟫ ∧
      0 < ⟪altitudeNormals v G.k, capFoot G⟫ := by
  have hj := product_two_mul_X_le_norm_sq_j G
  have hk := product_two_mul_X_le_norm_sq_k G
  have hs : ⟪altitudeNormals v G.k, altitudeNormals v G.j⟫ =
      ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := real_inner_comm _ _
  rw [hs] at hk
  have hq : 0 < ‖altitudeNormals v G.j‖ ^ 2 + ‖altitudeNormals v G.k‖ ^ 2 +
      2 * ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := by
    have h := sq_pos_of_pos (norm_pos_iff.mpr (product_planar_ne_zero G))
    rw [cap_planar_norm_sq] at h
    exact h
  rw [capFoot_inner_j, capFoot_inner_k]
  constructor <;> apply div_pos <;> nlinarith [G.planar_inner_neg]

/-- The foot belongs to the base plane `n·x=1`. -/
theorem capFoot_base_inner {v : Face → Point} (G : ProductGeometry v) :
    ⟪altitudeBaseNormal v, capFoot G⟫ = 1 := by
  have hq : 0 < ‖altitudeNormals v G.j + altitudeNormals v G.k‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (product_planar_ne_zero G))
  calc
    ⟪altitudeBaseNormal v, capFoot G⟫ =
        (‖altitudeNormals v G.j + altitudeNormals v G.k‖ ^ 2)⁻¹ *
          ⟪altitudeBaseNormal v, altitudeNormals v G.j + altitudeNormals v G.k⟫ := by
      rw [capFoot, real_inner_smul_right]
    _ = (‖altitudeNormals v G.j + altitudeNormals v G.k‖ ^ 2)⁻¹ *
        ‖altitudeNormals v G.j + altitudeNormals v G.k‖ ^ 2 := by
      congr 1
      have hax : ⟪G.axis, altitudeNormals v G.j + altitudeNormals v G.k⟫ = 0 := by
        rw [inner_add_right, G.orthogonal_j, G.orthogonal_k, add_zero]
      rw [G.base_decomposition, inner_add_left, real_inner_smul_left, hax,
        real_inner_self_eq_norm_sq]
      ring
    _ = 1 := inv_mul_cancel₀ hq.ne'

/-- The cosine of the face-zero/axial-face opening is the axial scale. -/
theorem product_cos_zero_axial {v : Face → Point} (G : ProductGeometry v) :
    Real.cos (dihedral v 0 G.i.succ) = G.scale := by
  have hi : ⟪altitudeBaseNormal v, altitudeNormals v G.i⟫ = G.scale ^ 2 := by
    calc
      _ = G.scale * ⟪G.axis, altitudeBaseNormal v⟫ := by
        rw [G.axial_normal, real_inner_smul_right,
          real_inner_comm (altitudeBaseNormal v) (G.axis)]
      _ = G.scale ^ 2 := by
        simp only [G.base_decomposition, inner_add_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, G.norm_axis, G.orthogonal_j, G.orthogonal_k,
          add_zero]
        ring
  have hn : ‖altitudeNormals v G.i‖ = G.scale := by
    rw [G.axial_normal, norm_smul, Real.norm_eq_abs, abs_of_pos G.scale_pos,
      G.norm_axis, mul_one]
  have hc := cos_dihedral_grad G.independent (0 : Face) G.i.succ
  rw [show grad v 0 = -altitudeBaseNormal v by simp [altitudeBaseNormal],
    inner_neg_left, neg_neg, norm_neg, norm_altitudeBaseNormal G.height, one_mul] at hc
  change Real.cos (dihedral v 0 G.i.succ) =
    ⟪altitudeBaseNormal v, altitudeNormals v G.i⟫ / ‖altitudeNormals v G.i‖ at hc
  rw [hi, hn] at hc
  calc
    _ = G.scale ^ 2 / G.scale := hc
    _ = G.scale := by field_simp [G.scale_pos.ne']

/-- A unit normal reflection has the negative own-face coordinate. -/
theorem capMirror_inner_self {v : Face → Point} (G : ProductGeometry v) (l : Fin 3) :
    ⟪altitudeNormals v l, mirror (normalize (altitudeNormals v l)) (capFoot G)⟫ =
      -⟪altitudeNormals v l, capFoot G⟫ := by
  have hz : ‖altitudeNormals v l‖ ≠ 0 := (altitudeNormal_pos G.independent l).ne'
  rw [mirror_apply, inner_sub_right, real_inner_smul_right,
    NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hz]
  ring

/-- The other planar coordinate after reflection has the increment `2 X U_k / y`. -/
theorem capMirror_inner_jk {v : Face → Point} (G : ProductGeometry v) :
    ⟪altitudeNormals v G.j, mirror (normalize (altitudeNormals v G.k)) (capFoot G)⟫ =
      ⟪altitudeNormals v G.j, capFoot G⟫ +
        2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) *
          ⟪altitudeNormals v G.k, capFoot G⟫ / ‖altitudeNormals v G.k‖ ^ 2 := by
  have hz : ‖altitudeNormals v G.k‖ ≠ 0 := (altitudeNormal_pos G.independent G.k).ne'
  rw [mirror_apply, inner_sub_right, real_inner_smul_right,
    NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right]
  field_simp [hz]
  ring

/-- The symmetric other-coordinate formula after reflection in the first planar face. -/
theorem capMirror_inner_kj {v : Face → Point} (G : ProductGeometry v) :
    ⟪altitudeNormals v G.k, mirror (normalize (altitudeNormals v G.j)) (capFoot G)⟫ =
      ⟪altitudeNormals v G.k, capFoot G⟫ +
        2 * (-⟪altitudeNormals v G.k, altitudeNormals v G.j⟫) *
          ⟪altitudeNormals v G.j, capFoot G⟫ / ‖altitudeNormals v G.j‖ ^ 2 := by
  have hz : ‖altitudeNormals v G.j‖ ≠ 0 := (altitudeNormal_pos G.independent G.j).ne'
  rw [mirror_apply, inner_sub_right, real_inner_smul_right,
    NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right]
  field_simp [hz]
  ring

/-- The first planar coordinate crosses before the developed midpoint, and
the second coordinate crosses after it. -/
theorem cap_developed_crossing_order {v : Face → Point} (G : ProductGeometry v) :
    ∃ t s : ℝ, 0 < t ∧ t < 1 / 2 ∧ 1 / 2 < s ∧ s < 1 ∧
      ⟪altitudeNormals v G.j,
        (1 - t) • mirror (normalize (altitudeNormals v G.j)) (capFoot G) +
          t • mirror (normalize (altitudeNormals v G.k)) (capFoot G)⟫ = 0 ∧
      ⟪altitudeNormals v G.k,
        (1 - s) • mirror (normalize (altitudeNormals v G.j)) (capFoot G) +
          s • mirror (normalize (altitudeNormals v G.k)) (capFoot G)⟫ = 0 := by
  let x := ⟪altitudeNormals v G.j, capFoot G⟫
  let y := ⟪altitudeNormals v G.k, capFoot G⟫
  let X := -⟪altitudeNormals v G.j, altitudeNormals v G.k⟫
  let c := 2 * X * y / ‖altitudeNormals v G.k‖ ^ 2
  let d := 2 * X * x / ‖altitudeNormals v G.j‖ ^ 2
  have hx : 0 < x := (capFoot_inner_pos G).1
  have hy : 0 < y := (capFoot_inner_pos G).2
  have hX : 0 < X := neg_pos.mpr G.planar_inner_neg
  have hc : 0 < c := div_pos (mul_pos (mul_pos (by norm_num) hX) hy)
    (sq_pos_of_pos (altitudeNormal_pos G.independent G.k))
  have hd : 0 < d := div_pos (mul_pos (mul_pos (by norm_num) hX) hx)
    (sq_pos_of_pos (altitudeNormal_pos G.independent G.j))
  let t := x / (2 * x + c)
  let s := (y + d) / (2 * y + d)
  have hden : 0 < 2 * x + c := by positivity
  have hden' : 0 < 2 * y + d := by positivity
  have ht0 : 0 < t := div_pos hx hden
  have ht12 : t < 1 / 2 := by
    dsimp only [t]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hs12 : 1 / 2 < s := by
    dsimp only [s]
    apply (lt_div_iff₀ hden').mpr
    nlinarith
  have hs1 : s < 1 := by
    dsimp only [s]
    apply (div_lt_iff₀ hden').mpr
    nlinarith
  refine ⟨t, s, ht0, ht12, hs12, hs1, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      capMirror_inner_self, capMirror_inner_jk]
    have ht : t = x / (2 * x + c) := rfl
    change (1 - t) * (-x) + t * (x + c) = 0
    rw [ht]
    field_simp [hden.ne']
    ring
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      capMirror_inner_kj, capMirror_inner_self]
    have hs : s = (y + d) / (2 * y + d) := rfl
    have hsym : ⟪altitudeNormals v G.k, altitudeNormals v G.j⟫ =
        ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := real_inner_comm _ _
    rw [hsym]
    change (1 - s) * (y + d) + s * (-y) = 0
    rw [hs]
    field_simp [hden'.ne']
    ring

end HearingTetrahedra.FirstActive.ProductEndpoint
