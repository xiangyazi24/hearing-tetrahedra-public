import HearingTetrahedra.FirstActive.ProductEndpoint.Cap

/-!
# Folding the product cap development

The measured crossing times on the developed cap segment give two contacts with the planar mirrors.  The based segment lies in the closed
solid, and unfolding the two outer legs identifies its original perimeter
with the developed length.  At a nonimage cap opening this gives a feasible triangle with perimeter `2 sin β / Q`; no cap-fold existence
assumption is used.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive.ProductEndpoint

open FirstActive
open FourFacePaths TetraGram WedgeBounds
open InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace

/-- The two reflected endpoints of the developed cap segment. -/
def capLeft {v : Face → Point} (G : ProductGeometry v) : Point :=
  mirror (normalize (altitudeNormals v G.j)) (capFoot G)

/-- The right reflected endpoint of the developed cap segment. -/
def capRight {v : Face → Point} (G : ProductGeometry v) : Point :=
  mirror (normalize (altitudeNormals v G.k)) (capFoot G)

/-- A point on the affine developed cap segment. -/
def capMiddle {v : Face → Point} (G : ProductGeometry v) (r : ℝ) : Point :=
  (1 - r) • capLeft G + r • capRight G

/-- The edge direction dual to the planar mirrors. -/
def capAxis {v : Face → Point} (G : ProductGeometry v) : Point :=
  altitudeVertices v G.i

/-- The planar mirror normals are perpendicular to the dual edge direction. -/
theorem cap_axis_inner_normal {v : Face → Point} (G : ProductGeometry v) (l : Fin 3) :
    l = G.j ∨ l = G.k → ⟪altitudeNormals v l, capAxis G⟫ = 0 := by
  intro hl
  rcases hl with h | h
  · subst l
    have hi := altitude_normal_inner_vertex G.independent G.j G.i
    rw [if_neg (Ne.symm G.hij)] at hi
    exact hi
  · subst l
    have hi := altitude_normal_inner_vertex G.independent G.k G.i
    rw [if_neg (Ne.symm G.hik)] at hi
    exact hi
/-- The opposite direction is nonzero by the dual barycentric identity. -/
theorem capAxis_ne_zero {v : Face → Point} (G : ProductGeometry v) : capAxis G ≠ 0 := by
  intro hz
  have hi := altitude_normal_inner_vertex G.independent G.i G.i
  rw [if_pos rfl] at hi
  have h : ⟪altitudeNormals v G.i, capAxis G⟫ = 1 := by
    change ⟪altitudeNormals v G.i, altitudeVertices v G.i⟫ = 1
    exact hi
  rw [hz, inner_zero_right] at h
  exact zero_ne_one h
/-- The cap foot is perpendicular to the dual mirror-axis direction. -/
theorem capFoot_inner_axis {v : Face → Point} (G : ProductGeometry v) :
    ⟪capFoot G, capAxis G⟫ = 0 := by
  have hsum : ⟪altitudeNormals v G.j + altitudeNormals v G.k, capAxis G⟫ = 0 := by
    rw [inner_add_left, cap_axis_inner_normal G G.j (Or.inl rfl),
      cap_axis_inner_normal G G.k (Or.inr rfl), add_zero]
  rw [capFoot, real_inner_smul_left, hsum, mul_zero]

/-- Transversal projection out of the mirror axis leaves the cap foot unchanged. -/
theorem transverse_capFoot {v : Face → Point} (G : ProductGeometry v) :
    transverse (capAxis G) (capFoot G) = capFoot G := by
  have hs : ⟪capAxis G, capFoot G⟫ = 0 := by rw [real_inner_comm, capFoot_inner_axis]
  rw [transverse_apply, axial, hs, zero_div, zero_smul, sub_zero]

/-- The transverse norm of the cap foot is `1/Q`. -/
theorem norm_transverse_capFoot {v : Face → Point} (G : ProductGeometry v) :
    ‖transverse (capAxis G) (capFoot G)‖ = ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹ := by
  rw [transverse_capFoot, capFoot, norm_smul, Real.norm_eq_abs]
  have hq : 0 < ‖altitudeNormals v G.j + altitudeNormals v G.k‖ :=
    norm_pos_iff.mpr (product_planar_ne_zero G)
  have hsq : 0 < ‖altitudeNormals v G.j + altitudeNormals v G.k‖ ^ 2 := sq_pos_of_pos hq
  rw [abs_of_pos (inv_pos.mpr hsq)]
  field_simp [hq.ne']

/-- The first planar projection is positive on the based altitude. -/
theorem cap_projection_pos {v : Face → Point} (G : ProductGeometry v) (l : Fin 3) :
    l = G.j ∨ l = G.k → 0 < ⟪altitudeBaseNormal v, altitudeNormals v l⟫ := by
  intro hl
  have hX := neg_pos.mpr G.planar_inner_neg
  rcases hl with rfl | rfl
  · rw [product_projection_j]
    have h := product_two_mul_X_le_norm_sq_j G
    nlinarith
  · rw [product_projection_k]
    have h := product_two_mul_X_le_norm_sq_k G
    have hs : ⟪altitudeNormals v G.k, altitudeNormals v G.j⟫ =
        ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ := real_inner_comm _ _
    rw [hs]
    nlinarith

/-- The axis component of the cap foot is zero. -/
theorem capFoot_axis_inner {v : Face → Point} (G : ProductGeometry v) :
    ⟪G.axis, capFoot G⟫ = 0 := by
  have hax : ⟪G.axis, altitudeNormals v G.j + altitudeNormals v G.k⟫ = 0 := by
    rw [inner_add_right, G.orthogonal_j, G.orthogonal_k, add_zero]
  rw [capFoot, real_inner_smul_right, hax, mul_zero]

/-- A reflected endpoint has zero axial normal coordinate. -/
theorem cap_reflected_axial {v : Face → Point} (G : ProductGeometry v) (l : Fin 3) :
    l = G.j ∨ l = G.k →
      ⟪altitudeNormals v G.i, mirror (normalize (altitudeNormals v l)) (capFoot G)⟫ = 0 := by
  intro hl
  have haxis : ⟪G.axis, normalize (altitudeNormals v l)⟫ = 0 := by
    rcases hl with rfl | rfl
    · rw [NormedSpace.normalize, real_inner_smul_right, G.orthogonal_j, mul_zero]
    · rw [NormedSpace.normalize, real_inner_smul_right, G.orthogonal_k, mul_zero]
  rw [G.axial_normal, real_inner_smul_left, mirror_apply, inner_sub_right,
    real_inner_smul_right, capFoot_axis_inner, haxis, mul_zero]
  ring
/-- Both reflected endpoints lie strictly below the base plane. -/
theorem cap_reflected_base_lt {v : Face → Point} (G : ProductGeometry v) (l : Fin 3) :
    l = G.j ∨ l = G.k →
      ⟪altitudeBaseNormal v, mirror (normalize (altitudeNormals v l)) (capFoot G)⟫ < 1 := by
  intro hl
  have hNU : 0 < ⟪normalize (altitudeNormals v l), capFoot G⟫ := by
    rw [NormedSpace.normalize, real_inner_smul_left]
    rcases hl with hl' | hl'
    · subst l
      exact mul_pos (inv_pos.mpr (altitudeNormal_pos G.independent G.j)) (capFoot_inner_pos G).1
    · subst l
      exact mul_pos (inv_pos.mpr (altitudeNormal_pos G.independent G.k)) (capFoot_inner_pos G).2
  have hnN : 0 < ⟪altitudeBaseNormal v, normalize (altitudeNormals v l)⟫ := by
    rw [NormedSpace.normalize, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (altitudeNormal_pos G.independent l)) (cap_projection_pos G l hl)
  rw [mirror_apply, inner_sub_right, real_inner_smul_right, capFoot_base_inner]
  have := mul_pos hnN hNU
  nlinarith

/-- Every point of a developed segment between two strictly sub-base endpoints
stays in the closed base half-space. -/
theorem capMiddle_base_le {v : Face → Point} (G : ProductGeometry v) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ 1 - ⟪altitudeBaseNormal v, capMiddle G r⟫ := by
  have hL := cap_reflected_base_lt G G.j (Or.inl rfl)
  have hR := cap_reflected_base_lt G G.k (Or.inr rfl)
  change ⟪altitudeBaseNormal v, capLeft G⟫ < 1 at hL
  change ⟪altitudeBaseNormal v, capRight G⟫ < 1 at hR
  have h₀ : 0 ≤ 1 - r := by linarith
  rw [capMiddle, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h₁ := mul_le_mul_of_nonneg_left hL.le h₀
  have h₂ := mul_le_mul_of_nonneg_left hR.le hr
  nlinarith only [h₁, h₂]

/-- Axial coordinates vanish on the whole developed segment. -/
theorem capMiddle_axial {v : Face → Point} (G : ProductGeometry v) (r : ℝ) :
    ⟪altitudeNormals v G.i, capMiddle G r⟫ = 0 := by
  rw [capMiddle, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hL := cap_reflected_axial G G.j (Or.inl rfl)
  have hR := cap_reflected_axial G G.k (Or.inr rfl)
  change ⟪altitudeNormals v G.i, capLeft G⟫ = 0 at hL
  change ⟪altitudeNormals v G.i, capRight G⟫ = 0 at hR
  rw [hL, hR]
  ring

/-- The two affine developed points belong to the closed solid. -/
theorem capMiddle_inside {v : Face → Point} (G : ProductGeometry v)
    {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hts : t < s)
    (hJ : ⟪altitudeNormals v G.j, capMiddle G t⟫ = 0)
    (hK : ⟪altitudeNormals v G.k, capMiddle G s⟫ = 0) :
    Inside v (v 0 + capMiddle G t) ∧ Inside v (v 0 + capMiddle G s) := by
  let A := capLeft G
  let R := capRight G
  have hv (a b : ℝ) : capMiddle G a - capMiddle G b = (a - b) • (R - A) := by
    calc
      capMiddle G a - capMiddle G b = (a - b) • R - (a - b) • A := by
        simp [capMiddle, sub_smul]
        module
      _ = (a - b) • (R - A) := by rw [smul_sub]
  have hdiffJ : ⟪altitudeNormals v G.j, R - A⟫ > 0 := by
    dsimp only [A, R, capLeft, capRight]
    rw [inner_sub_right, capMirror_inner_jk, capMirror_inner_self]
    have hx := (capFoot_inner_pos G).1
    have hy := (capFoot_inner_pos G).2
    have hX := neg_pos.mpr G.planar_inner_neg
    have hq := sq_pos_of_pos (altitudeNormal_pos G.independent G.k)
    have hp : 0 < 2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫) *
        ⟪altitudeNormals v G.k, capFoot G⟫ / ‖altitudeNormals v G.k‖ ^ 2 :=
      div_pos (mul_pos (mul_pos (by norm_num) hX) hy) hq
    nlinarith [hx, hp]
  have hdiffK : ⟪altitudeNormals v G.k, R - A⟫ < 0 := by
    have heq : ⟪altitudeNormals v G.k, R - A⟫ =
        -2 * ⟪altitudeNormals v G.k, capFoot G⟫ -
          2 * (-⟪altitudeNormals v G.k, altitudeNormals v G.j⟫) *
            ⟪altitudeNormals v G.j, capFoot G⟫ / ‖altitudeNormals v G.j‖ ^ 2 := by
      dsimp only [A, R, capLeft, capRight]
      rw [inner_sub_right, capMirror_inner_self, capMirror_inner_kj]
      ring
    rw [heq]
    have hy := (capFoot_inner_pos G).2
    have hneg : 0 < -⟪altitudeNormals v G.k, altitudeNormals v G.j⟫ := by
      rw [real_inner_comm]
      exact neg_pos.mpr G.planar_inner_neg
    have hmul : 0 < 2 * (-⟪altitudeNormals v G.k, altitudeNormals v G.j⟫) *
        ⟪altitudeNormals v G.j, capFoot G⟫ := by
      exact mul_pos (mul_pos (by norm_num) hneg) (capFoot_inner_pos G).1
    have hden : 0 < ‖altitudeNormals v G.j‖ ^ 2 :=
      sq_pos_of_pos (altitudeNormal_pos G.independent G.j)
    have hp := div_pos hmul hden
    nlinarith [hy, hp]
  have hJt : ⟪altitudeNormals v G.j, capMiddle G s⟫ > 0 := by
    have hv' := congrArg (fun w => ⟪altitudeNormals v G.j, w⟫) (hv s t)
    rw [inner_sub_right, real_inner_smul_right, hJ] at hv'
    have hpos := mul_pos (sub_pos.mpr hts) hdiffJ
    nlinarith
  have hKt : ⟪altitudeNormals v G.k, capMiddle G t⟫ > 0 := by
    have hv' := congrArg (fun w => ⟪altitudeNormals v G.k, w⟫) (hv t s)
    rw [inner_sub_right, real_inner_smul_right, hK] at hv'
    have hneg := mul_neg_of_neg_of_pos hdiffK (sub_pos.mpr hts)
    nlinarith
  have hinside (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
      (hrJ : 0 < ⟪altitudeNormals v G.j, capMiddle G r⟫ ∨
        ⟪altitudeNormals v G.j, capMiddle G r⟫ = 0)
      (hrK : 0 < ⟪altitudeNormals v G.k, capMiddle G r⟫ ∨
        ⟪altitudeNormals v G.k, capMiddle G r⟫ = 0) : Inside v (v 0 + capMiddle G r) := by
    apply inside_of_based_coordinates G.independent
    · exact capMiddle_base_le G hr0.le hr1.le
    · intro l
      rcases fin3_eq_one G.hij G.hik G.hjk (l := l) with rfl | rfl | rfl
      · rw [capMiddle_axial]
      · rcases hrJ with hrJ | hrJ <;> nlinarith
      · rcases hrK with hrK | hrK <;> nlinarith
  exact ⟨hinside t ht0 ht1 (Or.inr hJ) (Or.inl hKt),
    hinside s hs0 hs1 (Or.inl hJt) (Or.inr hK)⟩

/-- The developed length is twice the planar sine divided by `Q`. -/
theorem cap_developed_length {v : Face → Point} (G : ProductGeometry v) :
    dist (capLeft G) (capRight G) =
      2 * Real.sin (dihedral v G.j.succ G.k.succ) * ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹ := by
  let n := normalize (altitudeNormals v G.j)
  let m := normalize (altitudeNormals v G.k)
  have hn : ‖n‖ = 1 := norm_normalize (norm_pos_iff.mp (altitudeNormal_pos G.independent G.j))
  have hm : ‖m‖ = 1 := norm_normalize (norm_pos_iff.mp (altitudeNormal_pos G.independent G.k))
  have hnu : ⟪n, capAxis G⟫ = 0 := by
    dsimp only [n]
    rw [NormedSpace.normalize, real_inner_smul_left, cap_axis_inner_normal G G.j (Or.inl rfl), mul_zero]
  have hmu : ⟪m, capAxis G⟫ = 0 := by
    dsimp only [m]
    rw [NormedSpace.normalize, real_inner_smul_left, cap_axis_inner_normal G G.k (Or.inr rfl), mul_zero]
  have hd := mirror_displacement (x := capFoot G) (u := capAxis G) hn hm
    (capAxis_ne_zero G) hnu hmu
  have ha : Real.pi - angle n m = dihedral v G.j.succ G.k.succ := by
    rw [dihedral_eq_pi_sub_angle_grad G.independent]
    dsimp only [n, m, altitudeNormals]
    rw [angle_normalize_left, angle_normalize_right]
  rw [ha, abs_of_pos (sin_dihedral_pos v G.independent G.j.succ G.k.succ (by simpa using G.hjk)), norm_transverse_capFoot] at hd
  change dist (capLeft G) (capRight G) = _ at hd
  dsimp only [n, m, capLeft, capRight] at hd ⊢
  ring_nf at hd ⊢
  exact hd

/-- Folding preserves the developed perimeter and produces the cap triangle. -/
theorem exists_folded_cap_triangle {v : Face → Point} (G : ProductGeometry v)
    (hact : ActiveEdge v 0 G.i.succ) :
    ∃ t : Triple, FeasibleTriangle v t ∧
      trianglePerimeter t = 2 * Real.sin (dihedral v G.j.succ G.k.succ) *
        ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹ := by
  obtain ⟨t, s, ht0, ht12, hs12, hs1, hJ, hK⟩ := cap_developed_crossing_order G
  have hJ' : ⟪altitudeNormals v G.j, capMiddle G t⟫ = 0 := by
    simpa only [capMiddle, capLeft, capRight] using hJ
  have hK' : ⟪altitudeNormals v G.k, capMiddle G s⟫ = 0 := by
    simpa only [capMiddle, capLeft, capRight] using hK
  have ht1 : t < 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hts : t < s := by linarith
  obtain ⟨hYt, hZs⟩ := capMiddle_inside G ht0 ht1 hs0 hs1 hts hJ' hK'
  have hXin : Inside v (v 0 + capFoot G) := by
    apply inside_of_based_coordinates G.independent
    · rw [capFoot_base_inner]
      norm_num
    · intro l
      rcases fin3_eq_one G.hij G.hik G.hjk (l := l) with rfl | rfl | rfl
      · rw [G.axial_normal, real_inner_smul_left, capFoot_axis_inner, mul_zero]
      · exact (capFoot_inner_pos G).1.le
      · exact (capFoot_inner_pos G).2.le
  let T : Triple := (v 0 + capFoot G, v 0 + capMiddle G t, v 0 + capMiddle G s)
  have hX0 : (0 : Face) ∈ faces v T.1 := by
    apply mem_faces.mpr
    change bary v 0 (v 0 + capFoot G) = 0
    rw [bary_zero_vadd_altitudeBaseNormal G.independent, capFoot_base_inner, sub_self]
  have hXi : G.i.succ ∈ faces v T.1 := by
    apply mem_faces.mpr
    rw [bary_succ_vadd_altitudeNormals G.independent, G.axial_normal,
      real_inner_smul_left, capFoot_axis_inner, mul_zero]
  have hYj : G.j.succ ∈ faces v T.2.1 := by
    apply mem_faces.mpr
    exact (bary_succ_vadd_altitudeNormals G.independent _ _).trans hJ'
  have hZk : G.k.succ ∈ faces v T.2.2 := by
    apply mem_faces.mpr
    exact (bary_succ_vadd_altitudeNormals G.independent _ _).trans hK'
  have hfour : Four 0 G.i.succ G.j.succ G.k.succ :=
    ⟨Fin.succ_ne_zero G.i |>.symm, Fin.succ_ne_zero G.j |>.symm, Fin.succ_ne_zero G.k |>.symm,
      by simpa using G.hij, by simpa using G.hik, by simpa using G.hjk⟩
  have hT : FeasibleTriangle v T := feasible_of_faces hfour _ _ _ hact hXin hYt hZs hX0 hXi hYj hZk
  refine ⟨T, hT, ?_⟩
  have hmirror (l : Fin 3) (r : Point) :
      ‖mirror (normalize (altitudeNormals v l)) r‖ = ‖r‖ :=
    norm_mirror (norm_normalize (norm_pos_iff.mp (altitudeNormal_pos G.independent l))) r
  have mirror_dist (l : Fin 3) (x y : Point) :
      dist (mirror (normalize (altitudeNormals v l)) x)
        (mirror (normalize (altitudeNormals v l)) y) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hmirror]
  have hleft : dist (capFoot G) (capMiddle G t) = t * dist (capLeft G) (capRight G) := by
    have hright : ‖capRight G - capLeft G‖ = dist (capLeft G) (capRight G) := by
      rw [dist_eq_norm, norm_sub_rev]
    have hv : capMiddle G t - capLeft G = t • (capRight G - capLeft G) := by
      calc
        capMiddle G t - capLeft G = t • capRight G - t • capLeft G := by
          simp [capMiddle, sub_smul]
          module
        _ = t • (capRight G - capLeft G) := by rw [smul_sub]
    have hl : dist (capLeft G) (capMiddle G t) = t * dist (capLeft G) (capRight G) := by
      rw [dist_eq_norm, norm_sub_rev, hv, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hright]
    have hfix : mirror (normalize (altitudeNormals v G.j)) (capMiddle G t) = capMiddle G t := by
      apply mirror_fixed
      rw [NormedSpace.normalize, real_inner_smul_left, hJ', mul_zero]
    have hd : dist (capLeft G) (capMiddle G t) = dist (capFoot G) (capMiddle G t) := by
      have hm := mirror_dist G.j (capFoot G) (capMiddle G t)
      rw [hfix] at hm
      simpa only [capLeft] using hm
    rw [hl] at hd
    exact hd.symm
  have hright : dist (capMiddle G s) (capFoot G) =
      (1 - s) * dist (capLeft G) (capRight G) := by
    have hv : capMiddle G s - capRight G = (s - 1) • (capRight G - capLeft G) := by
      calc
        capMiddle G s - capRight G = (s - 1) • capRight G - (s - 1) • capLeft G := by
          simp [capMiddle, sub_smul]
          module
        _ = (s - 1) • (capRight G - capLeft G) := by rw [smul_sub]
    have hD : dist (capRight G) (capMiddle G s) = (1 - s) * dist (capLeft G) (capRight G) := by
      rw [dist_eq_norm, norm_sub_rev, hv, norm_smul, Real.norm_eq_abs,
        abs_of_neg (by linarith : s - 1 < 0), neg_sub, dist_eq_norm, norm_sub_rev]
    have hfix : mirror (normalize (altitudeNormals v G.k)) (capMiddle G s) = capMiddle G s := by
      apply mirror_fixed
      rw [NormedSpace.normalize, real_inner_smul_left, hK', mul_zero]
    have hd : dist (capRight G) (capMiddle G s) = dist (capFoot G) (capMiddle G s) := by
      have hm := mirror_dist G.k (capFoot G) (capMiddle G s)
      rw [hfix] at hm
      simpa only [capRight] using hm
    simpa only [dist_comm] using hd.symm.trans hD
  have hmiddle : dist (capMiddle G t) (capMiddle G s) =
      (s - t) * dist (capLeft G) (capRight G) := by
    have hv : capMiddle G t - capMiddle G s = (t - s) • (capRight G - capLeft G) := by
      calc
        capMiddle G t - capMiddle G s =
            (t - s) • capRight G - (t - s) • capLeft G := by
          simp [capMiddle, sub_smul]
          module
        _ = (t - s) • (capRight G - capLeft G) := by rw [smul_sub]
    rw [dist_eq_norm, hv, norm_smul, Real.norm_eq_abs,
      abs_of_neg (by linarith : t - s < 0), neg_sub, dist_eq_norm, norm_sub_rev]
  change dist T.1 T.2.1 + dist T.2.1 T.2.2 + dist T.2.2 T.1 = _
  simp only [T, dist_add_left]
  rw [cap_developed_length] at hleft hright hmiddle
  have hsum : t + (s - t) + (1 - s) = 1 := by ring
  rw [hleft, hmiddle, hright]
  calc
    _ = (t + (s - t) + (1 - s)) *
        (2 * Real.sin (dihedral v G.j.succ G.k.succ) *
          ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹) := by ring
    _ = _ := by rw [hsum, one_mul]

end HearingTetrahedra.FirstActive.ProductEndpoint
