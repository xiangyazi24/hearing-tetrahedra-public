import HearingTetrahedra.FirstActive.ProductEndpoint.Bounds

/-!
# The normalized product normal frame

One of the three altitude normals is orthogonal to the other two, and it is the axial normal.
The remaining normal projection is negative and the height and width bounds
give the inequalities between the parameters that `ProductGeometry` requires. The decomposition is built from `TwoRightDots`.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive.ProductEndpoint

open FirstActive
open FourFacePaths TetraGram
open InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace

/-- A height-one product normal frame with distinguished axial index `i` and
planar indices `j,k`. -/
structure ProductGeometry (v : Face → Point) where
  /-- The tetrahedron is nondegenerate. -/
  independent : AffineIndependent ℝ v
  /-- The altitude at vertex zero is normalized. -/
  height : altitude v 0 = 1
  /-- Every opposite width is at least the altitude. -/
  width : 1 ≤ FourFacePaths.width v
  /-- The axial nonbase normal index. -/
  i : Fin 3
  /-- The first planar nonbase normal index. -/
  j : Fin 3
  /-- The second planar nonbase normal index. -/
  k : Fin 3
  /-- The normal indices are distinct. -/
  hij : i ≠ j
  /-- The axial and second planar indices differ. -/
  hik : i ≠ k
  /-- The two planar indices differ. -/
  hjk : j ≠ k
  /-- The unit axial direction. -/
  axis : Point
  /-- The positive axial scale. -/
  scale : ℝ
  /-- The axial scale is positive. -/
  scale_pos : 0 < scale
  /-- The axial direction has unit length. -/
  norm_axis : ‖axis‖ = 1
  /-- The axial normal is a positive multiple of the unit axis. -/
  axial_normal : altitudeNormals v i = scale • axis
  /-- The based normal splits into axial and planar components. -/
  base_decomposition : altitudeBaseNormal v =
    scale • axis + (altitudeNormals v j + altitudeNormals v k)
  /-- The axis is orthogonal to the first planar normal. -/
  orthogonal_j : ⟪axis, altitudeNormals v j⟫ = 0
  /-- The axis is orthogonal to the second planar normal. -/
  orthogonal_k : ⟪axis, altitudeNormals v k⟫ = 0
  /-- The two planar normals have strictly negative pairing. -/
  planar_inner_neg : ⟪altitudeNormals v j, altitudeNormals v k⟫ < 0

/-- The real parameter transformation from two right normal pairings to the decomposition of the third normal along the axial unit vector. -/
def productGeometryOfTwoRightDots {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hh : altitude v 0 = 1) (hw : 1 ≤ FourFacePaths.width v) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hzj : ⟪altitudeNormals v i, altitudeNormals v j⟫ = 0)
    (hzk : ⟪altitudeNormals v i, altitudeNormals v k⟫ = 0)
    (hneg : ⟪altitudeNormals v j, altitudeNormals v k⟫ < 0) : ProductGeometry v where
  independent := hv
  height := hh
  width := hw
  i := i
  j := j
  k := k
  hij := hij
  hik := hik
  hjk := hjk
  axis := normalize (altitudeNormals v i)
  scale := ‖altitudeNormals v i‖
  scale_pos := altitudeNormal_pos hv i
  norm_axis := norm_normalize (norm_pos_iff.mp (altitudeNormal_pos hv i))
  axial_normal := (norm_smul_normalize (altitudeNormals v i)).symm
  base_decomposition := by
    calc
      altitudeBaseNormal v = ∑ l, altitudeNormals v l := altitudeBaseNormal_eq_sum v
      _ = altitudeNormals v i + (altitudeNormals v j + altitudeNormals v k) := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp_all [Fin.sum_univ_three] <;> abel
      _ = ‖altitudeNormals v i‖ • NormedSpace.normalize (altitudeNormals v i) +
          (altitudeNormals v j + altitudeNormals v k) := by
        conv_lhs => rw [← norm_smul_normalize (altitudeNormals v i)]
  orthogonal_j := by
    rw [NormedSpace.normalize, real_inner_smul_left, hzj, mul_zero]
  orthogonal_k := by
    rw [NormedSpace.normalize, real_inner_smul_left, hzk, mul_zero]
  planar_inner_neg := hneg

/-- Every two-right-dot residual with negative planar pairing gives a product frame. -/
theorem exists_productGeometry_of_twoRightDots {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hh : altitude v 0 = 1) (hw : 1 ≤ FourFacePaths.width v)
    (h : TwoRightDots (altitudeNormals v))
    (hneg : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ⟪altitudeNormals v i, altitudeNormals v j⟫ = 0 →
      ⟪altitudeNormals v i, altitudeNormals v k⟫ = 0 →
      ⟪altitudeNormals v j, altitudeNormals v k⟫ < 0) :
    Nonempty (ProductGeometry v) := by
  obtain ⟨i, j, k, hij, hik, hjk, hzj, hzk⟩ := h
  exact ⟨productGeometryOfTwoRightDots hv hh hw hij hik hjk hzj hzk
    (hneg i j k hij hik hjk hzj hzk)⟩

/-- The axial normal is orthogonal to the first planar normal. -/
theorem product_inner_i_j {v : Face → Point} (G : ProductGeometry v) :
    ⟪altitudeNormals v G.i, altitudeNormals v G.j⟫ = 0 := by
  rw [G.axial_normal, real_inner_smul_left, G.orthogonal_j, mul_zero]

/-- The axial normal is orthogonal to the second planar normal. -/
theorem product_inner_i_k {v : Face → Point} (G : ProductGeometry v) :
    ⟪altitudeNormals v G.i, altitudeNormals v G.k⟫ = 0 := by
  rw [G.axial_normal, real_inner_smul_left, G.orthogonal_k, mul_zero]

/-- The first planar normal has positive projection on the based altitude. -/
theorem product_projection_j {v : Face → Point} (G : ProductGeometry v) :
    ⟪altitudeBaseNormal v, altitudeNormals v G.j⟫ =
      ‖altitudeNormals v G.j‖ ^ 2 + ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := by
  have h := normalSlack_eq_neg_dots (altitudeBaseNormal_eq_sum v) (i := G.j) (j := G.i) (k := G.k)
    (Ne.symm G.hij) G.hjk G.hik
  rw [real_inner_comm (altitudeNormals v G.i) (altitudeNormals v G.j),
    product_inner_i_j G] at h
  dsimp only [normalSlack] at h
  nlinarith

/-- The second planar normal has the analogous normal projection. -/
theorem product_projection_k {v : Face → Point} (G : ProductGeometry v) :
    ⟪altitudeBaseNormal v, altitudeNormals v G.k⟫ =
      ‖altitudeNormals v G.k‖ ^ 2 + ⟪altitudeNormals v G.k, altitudeNormals v G.j⟫ := by
  have h := normalSlack_eq_neg_dots (altitudeBaseNormal_eq_sum v) (i := G.k) (j := G.i) (k := G.j)
    (Ne.symm G.hik) (Ne.symm G.hjk) G.hij
  rw [real_inner_comm (altitudeNormals v G.i) (altitudeNormals v G.k),
    product_inner_i_k G] at h
  dsimp only [normalSlack] at h
  nlinarith

/-- The width guard at the first planar normal is twice the negative planar pairing. -/
theorem product_two_mul_X_le_norm_sq_j {v : Face → Point} (G : ProductGeometry v) :
    2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) ≤ ‖altitudeNormals v G.j‖ ^ 2 := by
  have hc := normalSlack_eq_neg_dots (altitudeBaseNormal_eq_sum v) (i := G.j) (j := G.i) (k := G.k)
    (Ne.symm G.hij) G.hjk G.hik
  rw [real_inner_comm (altitudeNormals v G.i) (altitudeNormals v G.j),
    product_inner_i_j G] at hc
  have hb := twice_slack_le_norm_sq (norm_altitudeBaseNormal G.height)
    (norm_base_sub_altitudeNormal_le_one G.independent G.width G.j)
  rw [hc] at hb
  simpa only [neg_zero, zero_sub] using hb

/-- The width guard at the second planar normal. -/
theorem product_two_mul_X_le_norm_sq_k {v : Face → Point} (G : ProductGeometry v) :
    2 * (-⟪altitudeNormals v G.k, altitudeNormals v G.j⟫) ≤ ‖altitudeNormals v G.k‖ ^ 2 := by
  have hc := normalSlack_eq_neg_dots (altitudeBaseNormal_eq_sum v) (i := G.k) (j := G.i) (k := G.j)
    (Ne.symm G.hik) (Ne.symm G.hjk) G.hij
  rw [real_inner_comm (altitudeNormals v G.i) (altitudeNormals v G.k),
    product_inner_i_k G] at hc
  have hb := twice_slack_le_norm_sq (norm_altitudeBaseNormal G.height)
    (norm_base_sub_altitudeNormal_le_one G.independent G.width G.k)
  rw [hc] at hb
  simpa only [neg_zero, zero_sub] using hb

/-- The axial projection has square strictly below one: the planar component
of a nondegenerate tetrahedron is nonzero. -/
theorem product_scale_sq_add_planar_sq {v : Face → Point} (G : ProductGeometry v) :
    G.scale ^ 2 + (‖altitudeNormals v G.j‖ ^ 2 + ‖altitudeNormals v G.k‖ ^ 2 +
      2 * ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) = 1 := by
  have hs := congrArg (fun r : Point => ‖r‖ ^ 2) G.base_decomposition
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos G.scale_pos, G.norm_axis,
    real_inner_smul_left] at hs
  have hp : ⟪G.axis, altitudeNormals v G.j + altitudeNormals v G.k⟫ = 0 := by
    rw [inner_add_right, G.orthogonal_j, G.orthogonal_k, add_zero]
  rw [hp] at hs
  have hq : ‖altitudeNormals v G.j + altitudeNormals v G.k‖ ^ 2 =
      ‖altitudeNormals v G.j‖ ^ 2 + ‖altitudeNormals v G.k‖ ^ 2 +
        2 * ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := by
    rw [norm_add_sq_real]
    ring
  rw [hq, norm_altitudeBaseNormal G.height] at hs
  norm_num at hs
  nlinarith

/-- The planar resultant is nonzero. -/
theorem product_planar_ne_zero {v : Face → Point} (G : ProductGeometry v) :
    altitudeNormals v G.j + altitudeNormals v G.k ≠ 0 := by
  intro hz
  have hs : altitudeNormals v G.j = -altitudeNormals v G.k := eq_neg_of_add_eq_zero_left hz
  have hjk := altitude_normal_inner_vertex G.independent G.j G.k
  have hkk := altitude_normal_inner_vertex G.independent G.k G.k
  rw [hs, inner_neg_left, if_neg G.hjk] at hjk
  rw [if_pos rfl] at hkk
  have hsq := sq_pos_of_pos (altitudeNormal_pos G.independent G.k)
  nlinarith

/-- The axial square is strictly below one. -/
theorem product_scale_sq_lt_one {v : Face → Point} (G : ProductGeometry v) :
    G.scale ^ 2 < 1 := by
  have hu := product_scale_sq_add_planar_sq G
  have hq : 0 < ‖altitudeNormals v G.j + altitudeNormals v G.k‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (product_planar_ne_zero G))
  have hqeq : ‖altitudeNormals v G.j + altitudeNormals v G.k‖ ^ 2 =
      ‖altitudeNormals v G.j‖ ^ 2 + ‖altitudeNormals v G.k‖ ^ 2 +
        2 * ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := by
    rw [norm_add_sq_real]; ring
  nlinarith

/-- The cosine of the planar opening in product parameters. -/
theorem product_cos_beta {v : Face → Point} (G : ProductGeometry v) :
    Real.cos (dihedral v G.j.succ G.k.succ) =
      -⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ /
        (‖altitudeNormals v G.j‖ * ‖altitudeNormals v G.k‖) := by
  rw [cos_dihedral_grad G.independent]
  rfl

/-- The product of planar normal lengths is at least twice the negative pairing. -/
theorem product_two_mul_X_le_norm_mul {v : Face → Point} (G : ProductGeometry v) :
    2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) ≤
      ‖altitudeNormals v G.j‖ * ‖altitudeNormals v G.k‖ := by
  have hj := product_two_mul_X_le_norm_sq_j G
  have hk := product_two_mul_X_le_norm_sq_k G
  have hs : ⟪altitudeNormals v G.k, altitudeNormals v G.j⟫ =
      ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := real_inner_comm _ _
  rw [hs] at hk
  have hX : 0 ≤ -⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ :=
    (neg_pos.mpr G.planar_inner_neg).le
  have hsquare := mul_le_mul hj hk (mul_nonneg (by norm_num) hX)
    (sq_nonneg ‖altitudeNormals v G.j‖)
  have hsq : (2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫)) ^ 2 ≤
      ‖altitudeNormals v G.j‖ ^ 2 * ‖altitudeNormals v G.k‖ ^ 2 := by
    simpa [pow_two] using hsquare
  have hsq' : (2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫)) ^ 2 ≤
      (‖altitudeNormals v G.j‖ * ‖altitudeNormals v G.k‖) ^ 2 := by
    simpa only [mul_pow] using hsq
  exact (sq_le_sq₀ (mul_nonneg (by norm_num) hX)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq'

/-- The planar opening is acute and its cosine is at most one half. -/
theorem product_cos_beta_bounds {v : Face → Point} (G : ProductGeometry v) :
    0 < Real.cos (dihedral v G.j.succ G.k.succ) ∧
      Real.cos (dihedral v G.j.succ G.k.succ) ≤ 1 / 2 := by
  rw [product_cos_beta]
  have hp : 0 < ‖altitudeNormals v G.j‖ * ‖altitudeNormals v G.k‖ :=
    mul_pos (altitudeNormal_pos G.independent G.j) (altitudeNormal_pos G.independent G.k)
  refine ⟨div_pos (neg_pos.mpr G.planar_inner_neg) hp,
    (div_le_iff₀ hp).mpr ?_⟩
  have hle := product_two_mul_X_le_norm_mul G
  nlinarith

/-- The planar opening is either strictly above one third of a turn and
active, or exactly one third of a turn. -/
theorem product_beta_active_or_eq_third {v : Face → Point} (G : ProductGeometry v) :
    (Real.pi / 3 < dihedral v G.j.succ G.k.succ ∧ ActiveEdge v G.j.succ G.k.succ) ∨
      dihedral v G.j.succ G.k.succ = Real.pi / 3 := by
  by_cases hβ : Real.pi / 3 < dihedral v G.j.succ G.k.succ
  · refine Or.inl ⟨hβ, ?_⟩
    have hm := dihedral_mem_Ioo v G.independent G.j.succ G.k.succ (by simpa using G.hjk)
    exact ⟨by simpa using G.hjk, not_imageAngle_of_gt_third hm hβ (by
      have hc := (product_cos_beta_bounds G).1
      intro he
      rw [he, Real.cos_pi_div_two] at hc
      linarith)⟩
  · refine Or.inr ?_
    have hm := dihedral_mem_Ioo v G.independent G.j.succ G.k.succ (by simpa using G.hjk)
    have hle : dihedral v G.j.succ G.k.succ ≤ Real.pi / 3 := le_of_not_gt hβ
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi hm.1.le
      (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) hle
    rw [Real.cos_pi_div_three] at hc
    have hb := (product_cos_beta_bounds G).2
    apply Real.injOn_cos ⟨hm.1.le, hm.2.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.cos_pi_div_three]
    linarith

/-- At the one-third-turn endpoint, both planar width guards are equalities. -/
theorem product_eq_width_of_beta_eq_third {v : Face → Point} (G : ProductGeometry v)
    (hβ : dihedral v G.j.succ G.k.succ = Real.pi / 3) :
    ‖altitudeNormals v G.j‖ ^ 2 = 2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) ∧
      ‖altitudeNormals v G.k‖ ^ 2 = 2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) := by
  have hc := product_cos_beta G
  rw [hβ, Real.cos_pi_div_three] at hc
  have hp : 0 < ‖altitudeNormals v G.j‖ * ‖altitudeNormals v G.k‖ :=
    mul_pos (altitudeNormal_pos G.independent G.j) (altitudeNormal_pos G.independent G.k)
  have heq : ‖altitudeNormals v G.j‖ * ‖altitudeNormals v G.k‖ =
      2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) := by
    have h := (div_eq_iff hp.ne').mp hc.symm
    nlinarith
  have hj := product_two_mul_X_le_norm_sq_j G
  have hk := product_two_mul_X_le_norm_sq_k G
  have hs : ⟪altitudeNormals v G.k, altitudeNormals v G.j⟫ =
      ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := real_inner_comm _ _
  rw [hs] at hk
  have hnon : 0 ≤ (‖altitudeNormals v G.j‖ ^ 2 - 2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫)) *
      (‖altitudeNormals v G.k‖ ^ 2 - 2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫)) :=
    mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hk)
  have hsq : (‖altitudeNormals v G.j‖ * ‖altitudeNormals v G.k‖) ^ 2 =
      ‖altitudeNormals v G.j‖ ^ 2 * ‖altitudeNormals v G.k‖ ^ 2 := by ring
  rw [heq] at hsq
  constructor <;> nlinarith [sq_nonneg (‖altitudeNormals v G.j‖), sq_nonneg (‖altitudeNormals v G.k‖)]

/-- At the one-third-turn endpoint, the negative planar pairing is below one half. -/
theorem product_X_lt_half_of_beta_eq_third {v : Face → Point} (G : ProductGeometry v)
    (hβ : dihedral v G.j.succ G.k.succ = Real.pi / 3) :
    -⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ < 1 / 2 := by
  obtain ⟨hj, hk⟩ := product_eq_width_of_beta_eq_third G hβ
  have ha := product_scale_sq_lt_one G
  have hu := product_scale_sq_add_planar_sq G
  rw [hj, hk] at hu
  have hspos : 0 < G.scale ^ 2 := sq_pos_of_pos G.scale_pos
  nlinarith [hu, hspos]

end HearingTetrahedra.FirstActive.ProductEndpoint
