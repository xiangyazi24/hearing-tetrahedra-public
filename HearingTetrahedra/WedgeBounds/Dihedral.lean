import HearingTetrahedra.WedgeBounds.Cross
import HearingTetrahedra.WedgeBounds.Sector

/-!
# The normal section and the interior dihedral

The angle in the normal section is the interior dihedral at the shared edge. Crossing both
section rays with the axis preserves their angle. The inward or outward cofactor normals are
multiples of those crossed rays with opposite signs.
-/

noncomputable section

namespace HearingTetrahedra.WedgeBounds

open TetraGram InnerProductGeometry Matrix WithLp
open scoped RealInnerProductSpace

/-- Crossing with a nonzero axis preserves the angle between transverse rays. -/
private theorem pointCross_angle {u x y : Point} (hu : u ≠ 0)
    (hux : ⟪u, x⟫ = 0) (huy : ⟪u, y⟫ = 0) :
    angle (pointCross u x) (pointCross u y) = angle x y := by
  unfold angle
  congr 1
  rw [inner_pointCross, huy, zero_mul, sub_zero, real_inner_self_eq_norm_sq,
    pointCross_norm hux, pointCross_norm huy,
    show (‖u‖ * ‖x‖) * (‖u‖ * ‖y‖) = ‖u‖ ^ 2 * (‖x‖ * ‖y‖) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))

/-- Exchanging the two section rays reverses the sign of their scalar triple product. -/
private theorem pointCross_skew (u x y : Point) :
    ⟪pointCross u y, x⟫ = -⟪pointCross u x, y⟫ := by
  rw [real_inner_comm x (pointCross u y), real_inner_comm y (pointCross u x)]
  simp only [inner_coordinates, pointCross]
  rw [triple_product_permutation (ofLp x) (ofLp u) (ofLp y),
    triple_product_permutation (ofLp y) (ofLp u) (ofLp x),
    ← cross_anticomm (ofLp x) (ofLp y), dotProduct_neg]

/-- The normal to any face containing the axis is unchanged in pairings by
projecting a displacement onto the normal section. -/
private theorem normal_inner_section (v : Face → Point) {f i k : Face}
    (hfi : f ≠ i) (hfk : f ≠ k) (b : Face) :
    ⟪normal v f, transverse (v k - v i) (v b - v i)⟫ =
      if f = b then signedContent v else 0 := by
  have haxis : ⟪normal v f, v k - v i⟫ = 0 := by
    simp only [normal_inner_sub, if_neg hfi, if_neg hfk, sub_self]
  rw [transverse_apply, inner_sub_right, real_inner_smul_right, haxis, mul_zero, sub_zero,
    normal_inner_sub, if_neg hfi, sub_zero]

/-- The two rays in the normal section are nonzero and linearly independent. -/
theorem section_regular (v : Face → Point) (hv : AffineIndependent ℝ v)
    (i k h j : Face) (hih : i ≠ h) (hij : i ≠ j)
    (hkh : k ≠ h) (hkj : k ≠ j) (hhj : h ≠ j) :
    transverse (v k - v i) (v h - v i) ≠ 0 ∧
      ∀ c : ℝ, transverse (v k - v i) (v j - v i) ≠
        c • transverse (v k - v i) (v h - v i) := by
  have hC := signedContent_ne_zero v hv
  have hnx : ⟪normal v h, transverse (v k - v i) (v h - v i)⟫ = signedContent v := by
    simpa only [if_true] using normal_inner_section v hih.symm hkh.symm h
  have hmy : ⟪normal v j, transverse (v k - v i) (v j - v i)⟫ = signedContent v := by
    simpa only [if_true] using normal_inner_section v hij.symm hkj.symm j
  have hmx : ⟪normal v j, transverse (v k - v i) (v h - v i)⟫ = 0 := by
    simpa only [if_neg hhj.symm] using normal_inner_section v hij.symm hkj.symm h
  constructor
  · intro hx
    rw [hx, inner_zero_right] at hnx
    exact hC hnx.symm
  · intro c hy
    rw [hy, real_inner_smul_right, hmx, mul_zero] at hmy
    exact hC hmy.symm

/-- The opening in the section perpendicular to edge `ik` equals the interior
dihedral shared by the faces opposite `h` and `j`. -/
theorem edgeOpening_eq_dihedral (v : Face → Point) (hv : AffineIndependent ℝ v)
    (i k h j : Face) (hik : i ≠ k) (hih : i ≠ h) (hij : i ≠ j)
    (hkh : k ≠ h) (hkj : k ≠ j) (hhj : h ≠ j) :
    edgeOpening (v i) (v k) (v h) (v j) = dihedral v h j := by
  let u := v k - v i
  let x := transverse u (v h - v i)
  let y := transverse u (v j - v i)
  let n := normal v h
  let m := normal v j
  have hu : u ≠ 0 := sub_ne_zero.mpr (hv.injective.ne hik.symm)
  have hx : x ≠ 0 := (section_regular v hv i k h j hih hij hkh hkj hhj).1
  have hy : y ≠ 0 := by
    simpa only [zero_smul] using (section_regular v hv i k h j hih hij hkh hkj hhj).2 0
  have hux : ⟪u, x⟫ = 0 := inner_transverse _ _
  have huy : ⟪u, y⟫ = 0 := inner_transverse _ _
  have hnu : ⟪n, u⟫ = 0 := by
    simp only [n, u, normal_inner_sub, if_neg hih.symm, if_neg hkh.symm, sub_self]
  have hmu : ⟪m, u⟫ = 0 := by
    simp only [m, u, normal_inner_sub, if_neg hij.symm, if_neg hkj.symm, sub_self]
  have hnx : ⟪n, x⟫ = signedContent v := by
    simpa only [if_true] using normal_inner_section v hih.symm hkh.symm h
  have hmy : ⟪m, y⟫ = signedContent v := by
    simpa only [if_true] using normal_inner_section v hij.symm hkj.symm j
  have hny : ⟪n, y⟫ = 0 := by
    simpa only [if_neg hhj] using normal_inner_section v hih.symm hkh.symm j
  have hmx : ⟪m, x⟫ = 0 := by
    simpa only [if_neg hhj.symm] using normal_inner_section v hij.symm hkj.symm h
  obtain ⟨a, ha⟩ := exists_pointCross_smul hu hy huy hnu hny
  obtain ⟨b, hb⟩ := exists_pointCross_smul hu hx hux hmu hmx
  have haC : (-a) * ⟪pointCross u x, y⟫ = signedContent v := by
    rw [neg_mul, ← mul_neg, ← pointCross_skew, ← real_inner_smul_left, ha]
    exact hnx
  have hbC : b * ⟪pointCross u x, y⟫ = signedContent v := by
    rw [← real_inner_smul_left, hb]
    exact hmy
  have hC := signedContent_ne_zero v hv
  have hT : ⟪pointCross u x, y⟫ ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hbC
    exact hC hbC.symm
  have ha₀ : a ≠ 0 := by
    intro hz
    rw [hz, neg_zero, zero_mul] at haC
    exact hC haC.symm
  have hba : b = -a := mul_right_cancel₀ hT (hbC.trans haC.symm)
  have hm : m = a • (-pointCross u x) := by rw [← hb, hba, neg_smul, smul_neg]
  have hang : angle n m = Real.pi - angle x y := by
    rw [← ha, hm, angle_smul_smul ha₀, angle_neg_right, pointCross_angle hu huy hux,
      angle_comm y x]
  change angle x y = Real.pi - angle n m
  rw [hang, sub_sub_cancel]

end HearingTetrahedra.WedgeBounds
