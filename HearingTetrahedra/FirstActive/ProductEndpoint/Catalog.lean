import HearingTetrahedra.FirstActive.ProductEndpoint.Planar

/-!
# Product endpoint contact cases

The four possible nonright face pairs of a normalized product tetrahedron
are the altitude pair and the three opposite-width pairs.  This module also
starts the equality analysis through the opposite widths.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive.ProductEndpoint

open FirstActive
open FourFacePaths TetraGram WedgeBounds
open InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace

/-- A nonright pair, with image angles allowed. -/
def NonRightFacePair (v : Face → Point) (a b : Face) : Prop :=
  a ≠ b ∧ dihedral v a b ≠ Real.pi / 2

/-- A strictly positive cosine makes an opening nonright. -/
theorem nonRightFacePair_of_cos_pos {v : Face → Point}
    {a b : Face} (hab : a ≠ b) (hc : 0 < Real.cos (dihedral v a b)) :
    NonRightFacePair v a b := by
  refine ⟨hab, ?_⟩
  intro h
  rw [h, Real.cos_pi_div_two] at hc
  exact lt_irrefl 0 hc

/-- Orthogonal gradients give a right interior opening. -/
theorem dihedral_eq_right_of_grad_inner_zero {v : Face → Point}
    {a b : Face} (hv : AffineIndependent ℝ v) (h : ⟪grad v a, grad v b⟫ = 0) :
    dihedral v a b = Real.pi / 2 := by
  rw [dihedral_eq_pi_sub_angle_grad hv, (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp h]
  ring

/-- A nonright pair remains nonright when the labels are exchanged. -/
theorem NonRightFacePair.symm {v : Face → Point} {a b : Face}
    (h : NonRightFacePair v a b) : NonRightFacePair v b a := by
  rcases h with ⟨hab, hangle⟩
  exact ⟨Ne.symm hab, by rw [dihedral_comm]; exact hangle⟩

/-- The pair of base and axial face is nonright. -/
theorem product_nonright_base_axial {v : Face → Point} (G : ProductGeometry v) :
    NonRightFacePair v 0 G.i.succ := by
  apply nonRightFacePair_of_cos_pos (Fin.succ_ne_zero G.i).symm
  rw [product_cos_zero_axial]
  exact G.scale_pos

/-- An axial face and a different nonbase face are perpendicular. -/
theorem product_right_axial_other {v : Face → Point} (G : ProductGeometry v)
    (l : Fin 3) (hl : l = G.j ∨ l = G.k) : dihedral v G.i.succ l.succ = Real.pi / 2 := by
  apply dihedral_eq_right_of_grad_inner_zero G.independent
  change ⟪altitudeNormals v G.i, altitudeNormals v l⟫ = 0
  rw [G.axial_normal, real_inner_smul_left]
  rcases hl with rfl | rfl
  · rw [G.orthogonal_j, mul_zero]
  · rw [G.orthogonal_k, mul_zero]

/-- Every face label is either zero or a successor of a nonbase index. -/
theorem face_eq_zero_or_succ (a : Face) : a = 0 ∨ ∃ l : Fin 3, a = l.succ := by
  exact Fin.cases (Or.inl rfl) (fun l => Or.inr ⟨l, rfl⟩) a

/-- The reversed axial–planar pair is also perpendicular. -/
theorem product_right_axial_other_symm {v : Face → Point} (G : ProductGeometry v)
    (l : Fin 3) (hl : l = G.j ∨ l = G.k) : dihedral v l.succ G.i.succ = Real.pi / 2 := by
  rw [dihedral_comm]
  exact product_right_axial_other G l hl

/-- Every ordered nonbase pair is one of the product pairs `ik`, `0i`,
`0j`, or `0k`, with the two planar orders distinguished. -/
theorem nonright_succ_pairs_of_product {v : Face → Point} (G : ProductGeometry v)
    {l m : Fin 3} (h : NonRightFacePair v l.succ m.succ) :
    (l.succ = G.j.succ ∧ m.succ = G.k.succ) ∨
      (l.succ = G.k.succ ∧ m.succ = G.j.succ) ∨
      (l.succ = 0 ∧ m.succ = G.i.succ) ∨
      (m.succ = 0 ∧ l.succ = G.i.succ) ∨
      (l.succ = 0 ∧ m.succ = G.j.succ) ∨
      (m.succ = 0 ∧ l.succ = G.j.succ) ∨
      (l.succ = 0 ∧ m.succ = G.k.succ) ∨
      (m.succ = 0 ∧ l.succ = G.k.succ) := by
  have hlm : l ≠ m := by
    intro he
    apply h.1
    rw [he]
  rcases fin3_eq_one G.hij G.hik G.hjk (l := l) with hl | hl | hl <;>
    rcases fin3_eq_one G.hij G.hik G.hjk (l := m) with hm | hm | hm
  all_goals subst_vars
  · exact (hlm rfl).elim
  · exact (h.2 (product_right_axial_other G G.j (Or.inl rfl))).elim
  · exact (h.2 (product_right_axial_other G G.k (Or.inr rfl))).elim
  · exact (h.2 ((dihedral_comm v G.j.succ G.i.succ).trans (product_right_axial_other G G.j (Or.inl rfl)))).elim
  · exact (hlm rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact (h.2 (product_right_axial_other_symm G G.k (Or.inr rfl))).elim
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact (hlm rfl).elim

/-- Every nonright pair in a product tetrahedron is exactly one of the four
pairs `ik`, `0i`, `0j`, or `0k`. -/
theorem nonright_pairs_of_product {v : Face → Point} (G : ProductGeometry v)
    {a b : Face} (h : NonRightFacePair v a b) :
    (a = G.j.succ ∧ b = G.k.succ) ∨ (a = G.k.succ ∧ b = G.j.succ) ∨
      (a = 0 ∧ b = G.i.succ) ∨ (b = 0 ∧ a = G.i.succ) ∨
      (a = 0 ∧ b = G.j.succ) ∨ (b = 0 ∧ a = G.j.succ) ∨
      (a = 0 ∧ b = G.k.succ) ∨ (b = 0 ∧ a = G.k.succ) := by
  rcases face_eq_zero_or_succ a with rfl | ⟨l, rfl⟩
  · rcases face_eq_zero_or_succ b with rfl | ⟨m, rfl⟩
    · exact (h.1 rfl).elim
    · rcases fin3_eq_one G.hij G.hik G.hjk (l := m) with rfl | rfl | rfl <;> aesop
  · rcases face_eq_zero_or_succ b with rfl | ⟨m, rfl⟩
    · rcases fin3_eq_one G.hij G.hik G.hjk (l := l) with rfl | rfl | rfl <;> aesop
    · exact nonright_succ_pairs_of_product G h

/-- The opposite width at the base and a nonbase face is the reciprocal
based-normal difference. -/
theorem pairWidth_zero_succ {v : Face → Point} (l : Fin 3) :
    pairWidth v 0 l.succ = ‖altitudeBaseNormal v - altitudeNormals v l‖⁻¹ := by
  have hvec : grad v 0 + grad v l.succ = -(altitudeBaseNormal v - altitudeNormals v l) := by
    simp only [altitudeBaseNormal, altitudeNormals]
    module
  rw [pairWidth, hvec, norm_neg]

/-- The base–axial opposite width is the reciprocal of `Q`. -/
theorem pairWidth_zero_axial {v : Face → Point} (G : ProductGeometry v) :
    pairWidth v 0 G.i.succ = ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹ := by
  have hvec : grad v 0 + grad v G.i.succ = -(altitudeNormals v G.j + altitudeNormals v G.k) := by
    rw [show grad v 0 = -altitudeBaseNormal v by simp [altitudeBaseNormal],
      show grad v G.i.succ = G.scale • G.axis from G.axial_normal,
      G.base_decomposition]
    module
  rw [pairWidth, hvec, norm_neg]

/-- A width-marked triangle has perimeter at least twice the based-normal
separation. -/
theorem two_mul_pairWidth_le_triangle {v : Face → Point} (G : ProductGeometry v)
    (l m : Fin 3) (_hl : l = G.j ∨ l = G.k) (hm : m = G.j ∨ m = G.k) {X Y Z : Point}
    (t : MarkedTriangle v 0 l.succ G.i.succ m.succ X Y Z) :
    2 * ‖altitudeBaseNormal v - altitudeNormals v l‖⁻¹ ≤ trianglePerimeter (X, Y, Z) := by
  have hb := markedTriangle_perimeter_lower_bound G.independent t
  rw [product_right_axial_other G m hm, Real.sin_pi_div_two,
    pairWidth_zero_succ] at hb
  simpa only [mul_one] using hb

/-- The cap lower bound is exactly `2 sin β / Q`. -/
theorem cap_lower_bound {v : Face → Point} (G : ProductGeometry v) {X Y Z : Point}
    (t : MarkedTriangle v 0 G.i.succ G.j.succ G.k.succ X Y Z) :
    2 * Real.sin (dihedral v G.j.succ G.k.succ) *
        ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹ ≤ trianglePerimeter (X, Y, Z) := by
  have hb := markedTriangle_perimeter_lower_bound G.independent t
  rw [pairWidth_zero_axial] at hb
  exact hb

/-- Equality at a cross-width mark forces the corresponding normal difference
to have unit length. -/
theorem norm_difference_eq_one_of_width_triangle {v : Face → Point} (G : ProductGeometry v)
    (l m : Fin 3) (_hl : l = G.j ∨ l = G.k) (hm : m = G.j ∨ m = G.k) {X Y Z : Point}
    (t : MarkedTriangle v 0 l.succ G.i.succ m.succ X Y Z)
    (hp : trianglePerimeter (X, Y, Z) = 2) :
    ‖altitudeBaseNormal v - altitudeNormals v l‖ = 1 := by
  have hb := two_mul_pairWidth_le_triangle G l m _hl hm t
  rw [hp] at hb
  have hle := norm_base_sub_altitudeNormal_le_one G.independent G.width l
  have hpw := pairWidth_pos v G.independent 0 l.succ (Fin.succ_ne_zero l).symm
  rw [pairWidth_zero_succ] at hpw
  have hpos : 0 < ‖altitudeBaseNormal v - altitudeNormals v l‖ := inv_pos.mp hpw
  have hlo : ‖altitudeBaseNormal v - altitudeNormals v l‖⁻¹ ≤ 1 := by nlinarith
  have hhi : 1 ≤ ‖altitudeBaseNormal v - altitudeNormals v l‖⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hpos).mpr
    nlinarith
  have hi : ‖altitudeBaseNormal v - altitudeNormals v l‖⁻¹ = 1 := le_antisymm hlo hhi
  have hi' := congrArg (fun x : ℝ => x⁻¹) hi
  simpa only [inv_inv, inv_one] using hi'

/-- Equality at the `0j` or `0k` cross-width mark forces its width guard
to be an equality. -/
theorem planar_norm_sq_eq_of_width_triangle {v : Face → Point} (G : ProductGeometry v)
    (l m : Fin 3) (_hl : l = G.j ∨ l = G.k) (hm : m = G.j ∨ m = G.k) {X Y Z : Point}
    (t : MarkedTriangle v 0 l.succ G.i.succ m.succ X Y Z)
    (hp : trianglePerimeter (X, Y, Z) = 2) :
    ‖altitudeNormals v l‖ ^ 2 = 2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) := by
  have hn := norm_difference_eq_one_of_width_triangle G l m _hl hm t hp
  have hsq : ‖altitudeBaseNormal v - altitudeNormals v l‖ ^ 2 = 1 := by rw [hn]; norm_num
  rw [norm_sub_sq_real, norm_altitudeBaseNormal G.height] at hsq
  rcases _hl with rfl | rfl
  · rw [product_projection_j] at hsq
    nlinarith
  · rw [product_projection_k] at hsq
    have hs : ⟪altitudeNormals v G.k, altitudeNormals v G.j⟫ =
        ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := real_inner_comm _ _
    rw [hs] at hsq
    nlinarith

/-- The planar opening is at least one third of a turn. -/
theorem product_beta_ge_third {v : Face → Point} (G : ProductGeometry v) :
    Real.pi / 3 ≤ dihedral v G.j.succ G.k.succ := by
  rcases product_beta_active_or_eq_third G with h | h
  · exact h.1.le
  · exact h.ge

/-- When `sin β < Q`, the cap opening exceeds the planar opening and is active. -/
theorem cap_active_of_sin_beta_lt_Q {v : Face → Point} (G : ProductGeometry v)
    (h : Real.sin (dihedral v G.j.succ G.k.succ) <
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖) : ActiveEdge v 0 G.i.succ := by
  have hq : 0 < ‖altitudeNormals v G.j + altitudeNormals v G.k‖ :=
    norm_pos_iff.mpr (product_planar_ne_zero G)
  have hu := product_scale_sq_add_planar_sq G
  have hn := cap_planar_norm_sq G
  have hs := Real.sin_sq_add_cos_sq (dihedral v G.j.succ G.k.succ)
  have hb := product_cos_beta G
  have hcos : G.scale < Real.cos (dihedral v G.j.succ G.k.succ) := by
    have hsq : Real.sin (dihedral v G.j.succ G.k.succ) ^ 2 <
        ‖altitudeNormals v G.j + altitudeNormals v G.k‖ ^ 2 := by
      have hs' : 0 ≤ Real.sin (dihedral v G.j.succ G.k.succ) :=
        (sin_dihedral_pos v G.independent G.j.succ G.k.succ (by simpa using G.hjk)).le
      nlinarith
    have hbp := (product_cos_beta_bounds G).1
    nlinarith [G.scale_pos, hbp]
  have hβ := product_beta_ge_third G
  have hdomβ := dihedral_mem_Ioo v G.independent G.j.succ G.k.succ (by simpa using G.hjk)
  have hdomγ := dihedral_mem_Ioo v G.independent 0 G.i.succ (Fin.succ_ne_zero G.i).symm
  have hmono : Real.cos (dihedral v 0 G.i.succ) < Real.cos (dihedral v G.j.succ G.k.succ) ↔
      dihedral v G.j.succ G.k.succ < dihedral v 0 G.i.succ :=
    Real.strictAntiOn_cos.lt_iff_gt ⟨hdomγ.1.le, hdomγ.2.le⟩ ⟨hdomβ.1.le, hdomβ.2.le⟩
  have hthird : Real.pi / 3 < dihedral v 0 G.i.succ := by
    have hc : Real.cos (dihedral v 0 G.i.succ) < Real.cos (dihedral v G.j.succ G.k.succ) := by
      calc
        Real.cos (dihedral v 0 G.i.succ) = G.scale := product_cos_zero_axial G
        _ < Real.cos (dihedral v G.j.succ G.k.succ) := hcos
    have hbg : dihedral v G.j.succ G.k.succ < dihedral v 0 G.i.succ := hmono.mp hc
    exact hβ.trans_lt hbg
  have hne : dihedral v 0 G.i.succ ≠ Real.pi / 2 := by
    intro he
    have hz : G.scale = 0 := by
      rw [← product_cos_zero_axial, he, Real.cos_pi_div_two]
    linarith [G.scale_pos]
  exact ⟨Fin.succ_ne_zero G.i |>.symm, not_imageAngle_of_gt_third
    (dihedral_mem_Ioo v G.independent 0 G.i.succ (Fin.succ_ne_zero G.i).symm) hthird hne⟩

/-- In the earlier cap comparison, the constructed planar triangle has
perimeter strictly below two. -/
theorem firstActive_lt_two_of_sin_beta_lt_Q {v : Face → Point} (G : ProductGeometry v)
    (h : Real.sin (dihedral v G.j.succ G.k.succ) <
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖) : firstActive v < 2 := by
  have ha := cap_active_of_sin_beta_lt_Q G h
  obtain ⟨t, ht, hp⟩ := exists_folded_cap_triangle G ha
  have hq : 0 < ‖altitudeNormals v G.j + altitudeNormals v G.k‖ :=
    norm_pos_iff.mpr (product_planar_ne_zero G)
  have hsmall : 2 * Real.sin (dihedral v G.j.succ G.k.succ) /
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖ < 2 := by
    apply (div_lt_iff₀ hq).mpr
    nlinarith
  have hle := firstActive_le_of_feasibleTriangle G.independent ht
    (2 * Real.sin (dihedral v G.j.succ G.k.succ) *
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹) hp.le
  have heq : 2 * Real.sin (dihedral v G.j.succ G.k.succ) *
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹ =
    2 * (Real.sin (dihedral v G.j.succ G.k.succ) /
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖) := by ring
  rw [heq] at hle
  have hsmall' : ((2 * (Real.sin (dihedral v G.j.succ G.k.succ) /
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖) : ℝ) : WithTop ℝ) < 2 := by
    apply WithTop.coe_lt_coe.mpr
    show 2 * (Real.sin (dihedral v G.j.succ G.k.succ) /
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖) < (2 : ℝ)
    rw [mul_div]
    exact hsmall
  exact hle.trans_lt hsmall' 

end HearingTetrahedra.FirstActive.ProductEndpoint
