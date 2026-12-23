import HearingTetrahedra.FirstActive.ProductEndpoint.Normals

/-!
# Active perimeter-two contacts in the product model

At a planar opening above one third of a turn, the altitude is an admissible
contact.  At exactly one third of a turn, both planar width guards are tight;
the opposite feet give unit-distance active contacts.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive.ProductEndpoint

open FirstActive
open FourFacePaths TetraGram
open InnerProductGeometry
open scoped RealInnerProductSpace

/-- Every label among three indices is one of the three specified labels. -/
theorem fin3_eq_one {i j k l : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    l = i ∨ l = j ∨ l = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

/-- A based point with nonnegative normal and base coordinates belongs to the solid. -/
theorem inside_of_based_coordinates {v : Face → Point} (hv : AffineIndependent ℝ v)
    (r : Point) (hbase : 0 ≤ 1 - ⟪altitudeBaseNormal v, r⟫)
    (hnonbase : ∀ l : Fin 3, 0 ≤ ⟪altitudeNormals v l, r⟫) : Inside v (v 0 + r) := by
  intro a
  refine Fin.cases ?_ (fun l => ?_) a
  · exact bary_zero_vadd_altitudeBaseNormal hv r ▸ hbase
  · exact bary_succ_vadd_altitudeNormals hv r l ▸ hnonbase l

/-- The simple open opposite foot at the one-third-turn product endpoint. -/
def tiedFoot {v : Face → Point} (G : ProductGeometry v) : Point :=
  (2 / 3 : ℝ) • altitudeNormals v G.j + (1 / 3 : ℝ) • altitudeNormals v G.k

/-- The based displacement from the axial vertex to the first planar face. -/
def tiedReflection {v : Face → Point} (G : ProductGeometry v) : Point :=
  altitudeBaseNormal v - altitudeNormals v G.j

/-- The explicit open opposite foot has the required normal coordinates. -/
theorem tiedFoot_coordinates {v : Face → Point} (G : ProductGeometry v)
    (hβ : dihedral v G.j.succ G.k.succ = Real.pi / 3) :
    ⟪altitudeNormals v G.i, tiedFoot G⟫ = 0 ∧
      ⟪altitudeNormals v G.j, tiedFoot G⟫ = -⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ ∧
      ⟪altitudeNormals v G.k, tiedFoot G⟫ = 0 := by
  obtain ⟨hj, hk⟩ := product_eq_width_of_beta_eq_third G hβ
  have hi : ⟪altitudeNormals v G.i, tiedFoot G⟫ = 0 := by
    rw [tiedFoot, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      product_inner_i_j G, product_inner_i_k G]
    norm_num
  have hjj : ⟪altitudeNormals v G.j, tiedFoot G⟫ =
      -⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := by
    rw [tiedFoot, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hj]
    ring
  have hkk : ⟪altitudeNormals v G.k, tiedFoot G⟫ = 0 := by
    rw [tiedFoot, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq,
      real_inner_comm (altitudeNormals v G.j) (altitudeNormals v G.k), hk]
    ring
  exact ⟨hi, hjj, hkk⟩

/-- The first planar normal projection equals its width excess at the endpoint. -/
theorem tied_projection_j {v : Face → Point} (G : ProductGeometry v)
    (hβ : dihedral v G.j.succ G.k.succ = Real.pi / 3) :
    ⟪altitudeBaseNormal v, altitudeNormals v G.j⟫ =
      -⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := by
  obtain ⟨hj, _⟩ := product_eq_width_of_beta_eq_third G hβ
  rw [product_projection_j, hj]
  ring

/-- The displacement from the foot to the opposite foot has unit norm. -/
theorem tiedReflection_norm {v : Face → Point} (G : ProductGeometry v)
    (hβ : dihedral v G.j.succ G.k.succ = Real.pi / 3) : ‖tiedReflection G‖ = 1 := by
  obtain ⟨hj, _⟩ := product_eq_width_of_beta_eq_third G hβ
  have hsq : ‖tiedReflection G‖ ^ 2 = 1 := by
    rw [tiedReflection, norm_sub_sq_real, norm_altitudeBaseNormal G.height,
      hj, tied_projection_j G hβ]
    ring
  nlinarith [norm_nonneg (tiedReflection G)]

/-- The first planar cross edge is active at the one-third-turn endpoint. -/
theorem tied_active_zero_j {v : Face → Point} (G : ProductGeometry v)
    (hβ : dihedral v G.j.succ G.k.succ = Real.pi / 3) : ActiveEdge v 0 G.j.succ := by
  obtain ⟨hj, _⟩ := product_eq_width_of_beta_eq_third G hβ
  have hX : 0 < -⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := neg_pos.mpr G.planar_inner_neg
  have hXhalf := product_X_lt_half_of_beta_eq_third G hβ
  have hc := cos_dihedral_grad G.independent (0 : Face) G.j.succ
  rw [show grad v 0 = -altitudeBaseNormal v by simp [altitudeBaseNormal],
    inner_neg_left, neg_neg, norm_neg, norm_altitudeBaseNormal G.height, one_mul] at hc
  change Real.cos (dihedral v 0 G.j.succ) =
    ⟪altitudeBaseNormal v, altitudeNormals v G.j⟫ / ‖altitudeNormals v G.j‖ at hc
  rw [product_projection_j, hj] at hc
  have hc' : Real.cos (dihedral v 0 G.j.succ) =
      (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) / ‖altitudeNormals v G.j‖ := by
    (convert hc using 1; ring_nf)
  have hdenom : 2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) < ‖altitudeNormals v G.j‖ := by
    have hs := sq_pos_of_pos (altitudeNormal_pos G.independent G.j)
    have hprod : 0 < (1 - 2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫)) *
        (2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫)) := mul_pos (by linarith) (by linarith)
    nlinarith [norm_nonneg (altitudeNormals v G.j)]
  have hcos : 0 < Real.cos (dihedral v 0 G.j.succ) ∧
      Real.cos (dihedral v 0 G.j.succ) < 1 / 2 := by
    rw [hc']
    exact ⟨div_pos hX (altitudeNormal_pos G.independent G.j),
      (div_lt_iff₀ (altitudeNormal_pos G.independent G.j)).mpr (by nlinarith)⟩
  exact activeEdge_of_cos_certificate G.independent (Fin.succ_ne_zero G.j).symm (Or.inr hcos)

/-- The explicit feet form an open opposite unit contact at the endpoint. -/
theorem tied_feasible_triangle {v : Face → Point} (G : ProductGeometry v)
    (hβ : dihedral v G.j.succ G.k.succ = Real.pi / 3) :
    ∃ t : Triple, FeasibleTriangle v t ∧ trianglePerimeter t = 2 := by
  obtain ⟨hj, hk⟩ := product_eq_width_of_beta_eq_third G hβ
  obtain ⟨hiP, hjP, hkP⟩ := tiedFoot_coordinates G hβ
  let P := tiedFoot G
  let F := tiedReflection G
  let Y := P + F
  have hX : 0 < -⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := neg_pos.mpr G.planar_inner_neg
  have hXhalf := product_X_lt_half_of_beta_eq_third G hβ
  have haxisP : ⟪G.axis, P⟫ = 0 := by
    dsimp only [P, tiedFoot]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      G.orthogonal_j, G.orthogonal_k]
    norm_num
  have hnP : ⟪altitudeBaseNormal v, P⟫ = -⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := by
    rw [G.base_decomposition, inner_add_left, real_inner_smul_left, haxisP,
      inner_add_left, hjP, hkP]
    ring
  have huJ := tied_projection_j G hβ
  have huK := product_projection_k G
  rw [hk] at huK
  have hnF : ⟪altitudeBaseNormal v, F⟫ = 1 - (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) := by
    dsimp only [F]
    rw [tiedReflection, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_altitudeBaseNormal G.height, huJ]
    ring
  have hnY : ⟪altitudeBaseNormal v, Y⟫ = 1 := by
    dsimp only [Y]
    rw [inner_add_right, hnP, hnF]
    ring
  have hif : ⟪altitudeNormals v G.i, F⟫ = G.scale ^ 2 := by
    dsimp only [F, tiedReflection]
    simp only [inner_sub_right, G.base_decomposition, G.axial_normal,
      inner_add_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      G.orthogonal_j, G.orthogonal_k, norm_smul, Real.norm_eq_abs,
      abs_of_pos G.scale_pos, G.norm_axis]
    ring
  have hifP : ⟪altitudeNormals v G.i, Y⟫ = G.scale ^ 2 := by
    dsimp only [Y]
    rw [inner_add_right, hiP, hif, zero_add]
  have hjf : ⟪altitudeNormals v G.j, F⟫ =
      -(-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) := by
    dsimp only [F, tiedReflection]
    have hs : ⟪altitudeNormals v G.j, altitudeBaseNormal v⟫ =
        ⟪altitudeBaseNormal v, altitudeNormals v G.j⟫ := real_inner_comm _ _
    rw [inner_sub_right, hs, huJ, real_inner_self_eq_norm_sq, hj]
    ring
  have hjY : ⟪altitudeNormals v G.j, Y⟫ = 0 := by
    dsimp only [Y]
    rw [inner_add_right, hjP, hjf]
    ring
  have hkf : ⟪altitudeNormals v G.k, F⟫ = ‖altitudeNormals v G.k‖ ^ 2 := by
    dsimp only [F, tiedReflection]
    have hs : ⟪altitudeNormals v G.k, altitudeBaseNormal v⟫ =
        ⟪altitudeBaseNormal v, altitudeNormals v G.k⟫ := real_inner_comm _ _
    rw [inner_sub_right, hs, huK]
    have hs' : ⟪altitudeNormals v G.k, altitudeNormals v G.j⟫ =
        ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := real_inner_comm _ _
    rw [hs']
    nlinarith
  have hkY : ⟪altitudeNormals v G.k, Y⟫ = ‖altitudeNormals v G.k‖ ^ 2 := by
    dsimp only [Y]
    rw [inner_add_right, hkP, hkf, zero_add]
  have hP : Inside v (v 0 + P) := inside_of_based_coordinates G.independent P (by rw [hnP]; linarith) (by
    intro l
    rcases fin3_eq_one G.hij G.hik G.hjk (l := l) with rfl | rfl | rfl
    · rw [hiP]
    · rw [hjP]; exact hX.le
    · rw [hkP])
  have hY : Inside v (v 0 + Y) := inside_of_based_coordinates G.independent Y (by rw [hnY]; norm_num) (by
    intro l
    rcases fin3_eq_one G.hij G.hik G.hjk (l := l) with rfl | rfl | rfl
    · rw [hifP]; exact (sq_pos_of_pos G.scale_pos).le
    · rw [hjY]
    · rw [hkY]; exact sq_nonneg _)
  have hdist : dist P Y = 1 := by
    rw [dist_eq_norm, show P - Y = -F by dsimp only [Y]; abel, norm_neg]
    exact tiedReflection_norm G hβ
  simpa only [P] using exists_triangle_of_unit_opposite_contact (v := v) G.independent
    (i := G.j) (j := G.i) (k := G.k) (Ne.symm G.hij) G.hjk G.hik (v 0 + P) (v 0 + Y)
    hP hY (by simpa [dist_add_left] using hdist)
    (by rw [mem_faces, bary_succ_vadd_altitudeNormals G.independent, hiP])
    (by rw [mem_faces, bary_succ_vadd_altitudeNormals G.independent, hkP])
    (by rw [mem_faces, bary_zero_vadd_altitudeBaseNormal G.independent, hnY, sub_self])
    (by rw [mem_faces, bary_succ_vadd_altitudeNormals G.independent, hjY])
    (tied_active_zero_j G hβ)

/-- The planar interchange preserving the normalized product frame. -/
def ProductGeometry.swapPlanar {v : Face → Point} (G : ProductGeometry v) : ProductGeometry v :=
  { G with
    j := G.k
    k := G.j
    hij := G.hik
    hik := G.hij
    hjk := Ne.symm G.hjk
    base_decomposition := by rw [G.base_decomposition]; module
    orthogonal_j := G.orthogonal_k
    orthogonal_k := G.orthogonal_j
    planar_inner_neg := by rw [real_inner_comm]; exact G.planar_inner_neg }

/-- Every normalized product frame admits a feasible active triangle of perimeter two. -/
theorem exists_product_triangle_eq_two {v : Face → Point} (G : ProductGeometry v) :
    ∃ t : Triple, FeasibleTriangle v t ∧ trianglePerimeter t = 2 := by
  rcases product_beta_active_or_eq_third G with ⟨hβ, hact⟩ | hβ
  · exact exists_altitude_triangle_of_active G.independent G.height G.width G.hij G.hik G.hjk hact
  · exact tied_feasible_triangle G hβ

/-- Every normalized product frame has first active length at most two. -/
theorem firstActive_le_two_of_productGeometry {v : Face → Point} (G : ProductGeometry v) :
    firstActive v ≤ (2 : WithTop ℝ) := by
  obtain ⟨t, ht, he⟩ := exists_product_triangle_eq_two G
  exact firstActive_le_of_feasibleTriangle G.independent ht 2 he.le

end HearingTetrahedra.FirstActive.ProductEndpoint
