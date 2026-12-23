import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverOrbit
import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverHull
import HearingTetrahedra.Wave.RowEvaluation.EdgePlacement
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkFrame
import HearingTetrahedra.Inverse.PairProducts
import HearingTetrahedra.Inverse.PhysicalAssignment

/-!
# The coordinates of the triangle of a planar row

The closed triangle of a planar hinge lies in the face `a`. Its sides are straight flights with
unit velocities, the velocity is reflected at the two corners on the mirror faces, and in the
coordinates of the active edge the outgoing and the incoming sides have the directions
`(Q, 0, σ)` and `(-Q, 0, σ)`. The number `Q` is the key of the row.
-/

noncomputable section

open Set WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open PlanarHingeConfig
open HearingTetrahedra.Rigidity HearingTetrahedra.Inverse HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.AreaNormals (opening)
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {a b c d : Face} {X Y Z : Point} {L : ℝ}

/-- The law of reflection: two unit velocities along a face that agree on the directions of the
mirror edge, one entering and one leaving the mirror face, are reflections of each other. -/
theorem eq_faceTurn_of_tangent (hv : AffineIndependent ℝ v) {m n : Face} {u u' : Point}
    (hmn : ⟪grad v m, grad v n⟫ = 0) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hmu : ⟪grad v m, u⟫ = 0) (hmu' : ⟪grad v m, u'⟫ = 0)
    (htan : ∀ z : Point, ⟪grad v m, z⟫ = 0 → ⟪grad v n, z⟫ = 0 → ⟪z, u⟫ = ⟪z, u'⟫)
    (hin : ⟪grad v n, u⟫ < 0) (hout : 0 < ⟪grad v n, u'⟫) : u' = faceTurn v n u := by
  have hn : ‖grad v n‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv n))
  have hm : ‖grad v m‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m))
  set g := grad v n with hg
  set k := faceTurn v n u with hk
  have hk1 : ‖k‖ = 1 := by rw [hk, LinearIsometryEquiv.norm_map, hu]
  have hkf : k = u - (2 * ⟪g, u⟫ / ‖g‖ ^ 2) • g := faceTurn_apply v n u
  have hmk : ⟪grad v m, k⟫ = 0 := by
    rw [hkf, inner_sub_right, real_inner_smul_right, hmu, hmn, mul_zero, sub_zero]
  have hgk : ⟪g, k⟫ = -⟪g, u⟫ := by
    rw [hkf, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hn]
    ring
  set δ := u' - k with hδ
  have hmδ : ⟪grad v m, δ⟫ = 0 := by rw [hδ, inner_sub_right, hmu', hmk, sub_zero]
  set t := ⟪g, δ⟫ / ‖g‖ ^ 2 with ht
  set z := δ - t • g with hz
  have hmz : ⟪grad v m, z⟫ = 0 := by
    rw [hz, inner_sub_right, real_inner_smul_right, hmδ, hmn, mul_zero, sub_zero]
  have hgz : ⟪g, z⟫ = 0 := by
    rw [hz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ht,
      div_mul_cancel₀ _ hn, sub_self]
  have hzk : ⟪z, k⟫ = ⟪z, u⟫ := by
    rw [hkf, inner_sub_right, real_inner_smul_right, real_inner_comm g z, hgz, mul_zero,
      sub_zero]
  have hzδ : ⟪z, δ⟫ = 0 := by
    rw [hδ, inner_sub_right, hzk, htan z hmz hgz, sub_self]
  have hzz : z = 0 := by
    have h1 : ⟪z, z⟫ = 0 := by
      conv_lhs => arg 2; rw [hz]
      rw [inner_sub_right, real_inner_smul_right, hzδ, real_inner_comm g z, hgz, mul_zero,
        sub_zero]
    exact inner_self_eq_zero.mp h1
  have hδg : δ = t • g := sub_eq_zero.mp (hz ▸ hzz)
  have hu'k : u' = k + t • g := by rw [← hδg, hδ, add_sub_cancel]
  have h2 : t * (2 * ⟪g, k⟫ + t * ‖g‖ ^ 2) = 0 := by
    have h3 : ‖u'‖ ^ 2 = ‖k‖ ^ 2 := by rw [hu', hk1]
    rw [hu'k, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, real_inner_comm g k] at h3
    linear_combination h3
  rcases mul_eq_zero.mp h2 with h | h
  · rw [hu'k, h, zero_smul, add_zero]
  · exfalso
    have h4 : ⟪g, u'⟫ = ⟪g, u⟫ := by
      rw [hu'k, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hgk]
      rw [hgk] at h
      linear_combination h
    linarith

/-- The reflection in a face through the point `p` acts on the line through `p`. -/
theorem faceMirror_line (m : Face) {p : Point} (hp : FourFacePaths.bary v m p = 0) (t : ℝ) (u : Point) :
    faceMirror v m (p + t • u) = p + t • faceTurn v m u := by
  have h1 := (faceMirror v m).map_vadd p (t • u)
  rw [map_smul, faceMirror_linear, faceMirror_apply v m p, reflectFace_of_mem hp] at h1
  simpa only [vadd_eq_add, add_comm] using h1

/-- The triangle of a planar hinge in the coordinates of the active edge: corners, unit
velocities of the three sides, their lengths, the placement `e` of the active wedge at the first
corner, and the numbers `Q` and `σ` of the direction of the sides. -/
structure PlanarTriangle (v : Fin 4 → Point) (a b c d : Face) (X Y Z : Point) (L : ℝ)
    (e : Point ≃ᵃⁱ[ℝ] Point) (Q σ : ℝ) (u u₁ w : Point) (l₁ l₂ l₃ : ℝ) : Prop where
  /-- The tetrahedron is nondegenerate. -/
  independent : AffineIndependent ℝ v
  /-- The four labels are distinct. -/
  four : Four a b c d
  /-- The placement of the active wedge. -/
  placement : EdgePlacement v a b X e
  /-- The first side has positive length. -/
  pos₁ : 0 < l₁
  /-- The second side has positive length. -/
  pos₂ : 0 < l₂
  /-- The third side has positive length. -/
  pos₃ : 0 < l₃
  /-- The perimeter. -/
  length : l₁ + l₂ + l₃ = L
  /-- The first side. -/
  side₁ : Y = X + l₁ • u
  /-- The second side. -/
  side₂ : Z = Y + l₂ • u₁
  /-- The third side. -/
  side₃ : X = Z + l₃ • w
  /-- The velocity of the first side is a unit vector. -/
  norm_u : ‖u‖ = 1
  /-- The velocity of the second side is a unit vector. -/
  norm_u₁ : ‖u₁‖ = 1
  /-- The velocity of the third side is a unit vector. -/
  norm_w : ‖w‖ = 1
  /-- The velocity is reflected at the second corner. -/
  reflect_c : u₁ = faceTurn v c u
  /-- The velocity is reflected at the third corner. -/
  reflect_d : w = faceTurn v d u₁
  /-- The first component of the direction is positive. -/
  Q_pos : 0 < Q
  /-- The direction is a unit vector. -/
  unit : σ ^ 2 + Q ^ 2 = 1
  /-- The number `Q` through the normals of the mirror faces. -/
  Q_eq : Q = L * ‖grad v c + grad v d‖ / 2
  /-- The outgoing velocity in coordinates. -/
  coords_u : e.linearIsometryEquiv u = !₂[Q, 0, σ]
  /-- The incoming velocity in coordinates. -/
  coords_w : e.linearIsometryEquiv w = !₂[-Q, 0, σ]
  /-- The first corner is on the faces `a`, `b` only. -/
  X_bary : FourFacePaths.bary v a X = 0 ∧ FourFacePaths.bary v b X = 0 ∧ 0 < FourFacePaths.bary v c X ∧
    0 < FourFacePaths.bary v d X
  /-- The second corner is on the faces `a`, `c` only. -/
  Y_bary : FourFacePaths.bary v a Y = 0 ∧ 0 < FourFacePaths.bary v b Y ∧ FourFacePaths.bary v c Y = 0 ∧
    0 < FourFacePaths.bary v d Y
  /-- The third corner is on the faces `a`, `d` only. -/
  Z_bary : FourFacePaths.bary v a Z = 0 ∧ 0 < FourFacePaths.bary v b Z ∧ 0 < FourFacePaths.bary v c Z ∧
    FourFacePaths.bary v d Z = 0
  /-- The opening at the edge of the faces `a` and `c` is right. -/
  right_c : dihedral v a c = Real.pi / 2
  /-- The opening at the edge of the faces `a` and `d` is right. -/
  right_d : dihedral v a d = Real.pi / 2

/-- **The coordinates of the triangle of a planar hinge.** -/
theorem exists_planarTriangle (C : PlanarHingeCertificate v a b c d X Y Z)
    (per : trianglePerimeter (X, Y, Z) = L) :
    ∃ (e : Point ≃ᵃⁱ[ℝ] Point) (Q σ : ℝ) (u u₁ w : Point) (l₁ l₂ l₃ : ℝ),
      PlanarTriangle v a b c d X Y Z L e Q σ u u₁ w l₁ l₂ l₃ := by
  have H := planarLoop_of_certificate C per
  have hv := H.independent
  have f := H.four
  obtain ⟨e, he⟩ := exists_edgePlacement hv f.ab H.X_a H.X_b
  have side : ∀ x y : Point, x ≠ y → 0 < ‖y - x‖ ∧ ‖unitFlight x y‖ = 1 ∧
      y = x + ‖y - x‖ • unitFlight x y := by
    intro x y h
    refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr h.symm), norm_unitFlight h, ?_⟩
    rw [unitFlight, NormedSpace.norm_smul_normalize, add_sub_cancel]
  obtain ⟨p1, n1, s1⟩ := side X Y H.XP
  obtain ⟨p2, n2, s2⟩ := side Y Z H.PQ
  obtain ⟨p3, n3, s3⟩ := side Z X H.QX
  set u := unitFlight X Y with hu
  set u₁ := unitFlight Y Z with hu₁
  set w := unitFlight Z X with hw
  set l₁ := ‖Y - X‖ with hl₁
  set l₂ := ‖Z - Y‖ with hl₂
  set l₃ := ‖X - Z‖ with hl₃
  have hL : l₁ + l₂ + l₃ = L := by
    rw [← H.perimeter, hl₁, hl₂, hl₃, dist_comm X Y, dist_comm Y Z, dist_comm Z X]
    simp only [dist_eq_norm]
  have along : ∀ (m : Face) (x y q : Point) (t : ℝ), y = x + t • q →
      FourFacePaths.bary v m y - FourFacePaths.bary v m x = t * ⟪grad v m, q⟫ := by
    intro m x y q t h
    rw [bary_sub, h, add_sub_cancel_left, real_inner_smul_right]
  have flat : ∀ (x y q : Point) (t : ℝ), y = x + t • q → 0 < t → FourFacePaths.bary v a x = 0 →
      FourFacePaths.bary v a y = 0 → ⟪grad v a, q⟫ = 0 := by
    intro x y q t h ht hx hy
    have h1 := along a x y q t h
    rw [hx, hy, sub_zero, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_left ht.ne'
  have au := flat X Y u l₁ s1 p1 H.X_a H.P_a
  have au₁ := flat Y Z u₁ l₂ s2 p2 H.P_a H.Q_a
  have aw := flat Z X w l₃ s3 p3 H.Q_a H.X_a
  have sign_neg : ∀ (m : Face) (x y q : Point) (t : ℝ), y = x + t • q → 0 < t →
      0 < FourFacePaths.bary v m x → FourFacePaths.bary v m y = 0 → ⟪grad v m, q⟫ < 0 := by
    intro m x y q t h ht hx hy
    have h1 := along m x y q t h
    rw [hy] at h1
    by_contra hc
    nlinarith [mul_nonneg ht.le (not_lt.mp hc)]
  have sign_pos : ∀ (m : Face) (x y q : Point) (t : ℝ), y = x + t • q → 0 < t →
      FourFacePaths.bary v m x = 0 → 0 < FourFacePaths.bary v m y → 0 < ⟪grad v m, q⟫ := by
    intro m x y q t h ht hx hy
    have h1 := along m x y q t h
    rw [hx, sub_zero] at h1
    rw [h1] at hy
    exact pos_of_mul_pos_right hy ht.le
  have rc : u₁ = faceTurn v c u :=
    eq_faceTurn_of_tangent hv H.right_c n1 n2 au au₁ (fun z h1 h2 => by
      exact H.turn_P z h1 h2) (sign_neg c X Y u l₁ s1 p1 H.X_c H.P_c)
      (sign_pos c Y Z u₁ l₂ s2 p2 H.P_c H.Q_c)
  have rd : w = faceTurn v d u₁ :=
    eq_faceTurn_of_tangent hv H.right_d n2 n3 au₁ aw (fun z h1 h2 => by
      exact H.turn_Q z h1 h2) (sign_neg d Y Z u₁ l₂ s2 p2 H.P_d H.Q_d)
      (sign_pos d Z X w l₃ s3 p3 H.Q_d H.X_d)
  have gsum : grad v a + grad v b + grad v c + grad v d = 0 := by
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := f
    have huniv : (Finset.univ : Finset Face) = {a, b, c, d} := by
      symm
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simpa using hcd), Finset.card_singleton,
        Fintype.card_fin]
    have hs := FourFacePaths.grad_sum v
    rw [huniv, Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simpa using hcd),
      Finset.sum_singleton] at hs
    rw [← hs]
    abel
  set s := grad v c + grad v d with hsdef
  have gb : grad v b = -(grad v a + s) := by
    rw [eq_neg_iff_add_eq_zero, ← gsum, hsdef]
    abel
  have as0 : ⟪grad v a, s⟫ = 0 := by
    rw [hsdef, inner_add_right, H.right_c, H.right_d, add_zero]
  have gpos (m : Face) : 0 < ‖grad v m‖ := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m)
  have indep : ∀ x y : ℝ, x • grad v c = y • grad v d → x = 0 ∧ y = 0 := by
    intro x y h
    have h1 (m n : Face) : ⟪grad v m, v n - v a⟫ =
        (if m = n then (1 : ℝ) else 0) - if m = a then 1 else 0 := by
      rw [← bary_sub, bary_vertex v hv, bary_vertex v hv]
    have h2 := congrArg (fun q => ⟪q, v c - v a⟫) h
    simp only [real_inner_smul_left, h1, if_neg f.ac.symm, if_neg f.ad.symm, if_neg f.cd.symm,
      if_true, sub_zero, mul_one, mul_zero] at h2
    refine ⟨h2, ?_⟩
    rw [h2, zero_smul, eq_comm, smul_eq_zero] at h
    exact h.resolve_right (HearingTetrahedra.FirstActive.grad_ne_zero hv d)
  have spos : 0 < ‖s‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    have h1 := indep 1 (-1) (by
      rw [one_smul, neg_one_smul]
      exact eq_neg_of_add_eq_zero_left h)
    exact one_ne_zero h1.1
  have nb : ‖grad v b‖ ^ 2 = ‖grad v a‖ ^ 2 + ‖s‖ ^ 2 := by
    rw [gb, norm_neg, norm_add_sq_real, as0]
    ring
  have hβ := dihedral_mem_Ioo v hv a b f.ab
  have hsin : 0 < Real.sin (dihedral v a b) := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  have hcos : ‖grad v b‖ * Real.cos (dihedral v a b) = ‖grad v a‖ := by
    have h1 : ⟪grad v a, grad v b⟫ = -(‖grad v a‖ ^ 2) := by
      rw [gb, inner_neg_right, inner_add_right, as0, add_zero, real_inner_self_eq_norm_sq]
    rw [cos_dihedral_grad hv, h1, neg_neg]
    have h2 := (gpos a).ne'
    have h3 := (gpos b).ne'
    field_simp
  have hsins : ‖grad v b‖ * Real.sin (dihedral v a b) = ‖s‖ := by
    refine (sq_eq_sq₀ (mul_pos (gpos b) hsin).le spos.le).mp ?_
    have h1 := Real.sin_sq_add_cos_sq (dihedral v a b)
    have h2 := congrArg (fun x : ℝ => x ^ 2) hcos
    simp only [mul_pow] at h2 ⊢
    linear_combination ‖grad v b‖ ^ 2 * h1 - h2 + nb
  -- coordinates
  set T := e.linearIsometryEquiv with hT
  have coord1 (q : Point) (h : ⟪grad v a, q⟫ = 0) : T q 1 = 0 := by
    rw [he.grad_i] at h
    exact (mul_eq_zero.mp h).resolve_left (gpos a).ne'
  have coord0 (q : Point) (h : ⟪grad v a, q⟫ = 0) : ‖s‖ * T q 0 = ⟪grad v b, q⟫ := by
    rw [he.grad_j, ← hT, coord1 q h, mul_zero, sub_zero, ← mul_assoc, hsins]
  set Q := T u 0 with hQ
  set σ := T u 2 with hσ
  have Qpos : 0 < Q := by
    have h1 := sign_pos b X Y u l₁ s1 p1 H.X_b H.P_b
    rw [← coord0 u au] at h1
    exact pos_of_mul_pos_right h1 spos.le
  have wneg : T w 0 < 0 := by
    have h1 := sign_neg b Z X w l₃ s3 p3 H.Q_b H.X_b
    rw [← coord0 w aw] at h1
    by_contra hc
    nlinarith [mul_nonneg spos.le (not_lt.mp hc)]
  have axial : T w 2 = σ := by
    have h1 (m : Face) (hm : m = a ∨ m = b) : ⟪grad v m, T.symm (EuclideanSpace.single 2 1)⟫ =
        0 := by
      rcases hm with rfl | rfl
      · rw [he.grad_i, ← hT, LinearIsometryEquiv.apply_symm_apply]
        simp
      · rw [he.grad_j, ← hT, LinearIsometryEquiv.apply_symm_apply]
        simp
    have h2 (q : Point) : ⟪T.symm (EuclideanSpace.single 2 1), q⟫ = T q 2 := by
      rw [← T.inner_map_map, LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.inner_single_left]
      simp
    have h3 := H.turn_X _ (h1 a (Or.inl rfl)) (h1 b (Or.inr rfl))
    rwa [h2, h2] at h3
  have norms (q : Point) (hq : ‖q‖ = 1) (h : ⟪grad v a, q⟫ = 0) : T q 0 ^ 2 + T q 2 ^ 2 = 1 := by
    have h1 : ‖T q‖ ^ 2 = 1 := by rw [LinearIsometryEquiv.norm_map, hq, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, coord1 q h] at h1
    linear_combination h1
  have unit : σ ^ 2 + Q ^ 2 = 1 := by linear_combination norms u n1 au
  have w0 : T w 0 = -Q := by
    have h1 := norms w n3 aw
    rw [axial] at h1
    have h2 : (T w 0) ^ 2 = Q ^ 2 := by linear_combination h1 - unit
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
    · linarith
    · exact h
  have cu : T u = !₂[Q, 0, σ] := by
    ext i
    fin_cases i
    · rfl
    · exact coord1 u au
    · rfl
  have cw : T w = !₂[-Q, 0, σ] := by
    ext i
    fin_cases i
    · exact w0
    · exact coord1 w aw
    · exact axial
  have cs : T s = !₂[-‖s‖, 0, 0] := by
    have ca : T (grad v a) = !₂[0, ‖grad v a‖, 0] := by
      have h1 (i : Fin 3) : T (grad v a) i = ⟪grad v a, T.symm (EuclideanSpace.single i 1)⟫ := by
        rw [← T.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
          EuclideanSpace.inner_single_right]
        simp
      ext i
      rw [h1, he.grad_i, ← hT, LinearIsometryEquiv.apply_symm_apply]
      fin_cases i <;> simp
    have cb : T (grad v b) = !₂[‖s‖, -‖grad v a‖, 0] := by
      have h1 (i : Fin 3) : T (grad v b) i = ⟪grad v b, T.symm (EuclideanSpace.single i 1)⟫ := by
        rw [← T.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
          EuclideanSpace.inner_single_right]
        simp
      ext i
      rw [h1, he.grad_j, ← hT, LinearIsometryEquiv.apply_symm_apply]
      fin_cases i <;> simp [hsins, hcos]
    have h1 : s = -(grad v a + grad v b) := by
      rw [gb]
      abel
    rw [h1, map_neg, map_add, ← h1, ca, cb]
    ext i
    fin_cases i <;> simp
  have diff : u - w = (-(2 * Q / ‖s‖)) • s := by
    apply T.injective
    rw [map_sub, map_smul, cu, cw, cs]
    have h0 := spos.ne'
    ext i
    fin_cases i
    · change Q - -Q = -(2 * Q / ‖s‖) * -‖s‖
      field_simp
      ring
    · change (0 : ℝ) - 0 = -(2 * Q / ‖s‖) * 0
      ring
    · change σ - σ = -(2 * Q / ‖s‖) * 0
      ring
  -- the pairings of the second velocity with the mirror normals
  set A := ‖grad v c‖ ^ 2 with hA
  set B := ‖grad v d‖ ^ 2 with hB
  have hA0 : A ≠ 0 := pow_ne_zero 2 (gpos c).ne'
  have hB0 : B ≠ 0 := pow_ne_zero 2 (gpos d).ne'
  set αc := ⟪grad v c, u₁⟫ with hαc
  set αd := ⟪grad v d, u₁⟫ with hαd
  have invol (m : Face) (q : Point) : faceTurn v m (faceTurn v m q) = q :=
    Submodule.reflection_reflection _ q
  have uc : u = u₁ - (2 * αc / A) • grad v c := by
    have h1 : u = faceTurn v c u₁ := by rw [rc, invol]
    rwa [faceTurn_apply] at h1
  have wd : w = u₁ - (2 * αd / B) • grad v d := by
    rwa [faceTurn_apply] at rd
  have key : (αd / B + Q / ‖s‖) = 0 ∧ (αc / A - Q / ‖s‖) = 0 := by
    have h1 : (αd / B + Q / ‖s‖) • grad v d = (αc / A - Q / ‖s‖) • grad v c := by
      have h2 := diff
      rw [hsdef] at h2
      nth_rewrite 1 [uc] at h2
      nth_rewrite 1 [wd] at h2
      rw [← hsdef] at h2
      have h3 : (2 : ℝ) • ((αd / B + Q / ‖s‖) • grad v d - (αc / A - Q / ‖s‖) • grad v c) = 0 := by
        rw [← sub_eq_zero] at h2
        rw [← h2, hsdef]
        module
      exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left two_ne_zero)
    have h2 := indep _ _ h1.symm
    exact ⟨h2.2, h2.1⟩
  have vd : αd = -(Q / ‖s‖) * B := by
    have h1 := eq_neg_of_add_eq_zero_left key.1
    rw [div_eq_iff hB0] at h1
    exact h1
  have vc : αc = Q / ‖s‖ * A := by
    have h1 := sub_eq_zero.mp key.2
    rwa [div_eq_iff hA0] at h1
  have bc : FourFacePaths.bary v c X = l₁ * αc := by
    have h1 := along c X Y u l₁ s1
    have h2 : ⟪grad v c, u⟫ = -αc := by
      nth_rewrite 1 [uc]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hA, ← hαc,
        div_mul_cancel₀ _ hA0]
      ring
    rw [H.P_c, h2] at h1
    linarith
  have bd : FourFacePaths.bary v d X = -(l₃ * αd) := by
    have h1 := along d Z X w l₃ s3
    have h2 : ⟪grad v d, w⟫ = -αd := by
      nth_rewrite 1 [wd]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hB, ← hαd,
        div_mul_cancel₀ _ hB0]
      ring
    rw [H.Q_d, h2] at h1
    linarith
  have bsum : FourFacePaths.bary v c X + FourFacePaths.bary v d X = 1 := by
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := f
    have huniv : (Finset.univ : Finset Face) = {a, b, c, d} := by
      symm
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simpa using hcd), Finset.card_singleton,
        Fintype.card_fin]
    have hs := bary_sum v X
    rw [huniv, Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simpa using hcd),
      Finset.sum_singleton, H.X_a, H.X_b, zero_add, zero_add] at hs
    exact hs
  have closed : l₁ • u + l₂ • u₁ + l₃ • w = 0 := by
    have h1 : X = X + (l₁ • u + l₂ • u₁ + l₃ • w) := by
      conv_lhs => rw [s3, s2, s1]
      abel
    exact left_eq_add.mp h1
  have inner_uv : ⟪u₁, u⟫ = 1 - 2 * αc ^ 2 / A := by
    nth_rewrite 1 [uc]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, n2,
      real_inner_comm (grad v c), ← hαc]
    ring
  have inner_wv : ⟪u₁, w⟫ = 1 - 2 * αd ^ 2 / B := by
    nth_rewrite 1 [wd]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, n2,
      real_inner_comm (grad v d), ← hαd]
    ring
  have Qeq : Q = L * ‖s‖ / 2 := by
    have h1 := congrArg (fun q => ⟪u₁, q⟫) closed
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, inner_uv, inner_wv,
      real_inner_self_eq_norm_sq, n2] at h1
    have h2 : L = 2 * Q / ‖s‖ := by
      have h3 : l₁ * (2 * αc ^ 2 / A) + l₃ * (2 * αd ^ 2 / B) = L := by
        rw [← hL]
        linear_combination -h1
      have h4 : l₁ * (2 * αc ^ 2 / A) = 2 * (Q / ‖s‖) * FourFacePaths.bary v c X := by
        rw [bc, vc]
        field_simp
      have h5 : l₃ * (2 * αd ^ 2 / B) = 2 * (Q / ‖s‖) * FourFacePaths.bary v d X := by
        rw [bd, vd]
        field_simp
      rw [h4, h5, ← mul_add, bsum, mul_one] at h3
      rw [← h3]
      ring
    have h0 := spos.ne'
    rw [h2]
    field_simp
  exact ⟨e, Q, σ, u, u₁, w, l₁, l₂, l₃,
    { independent := hv
      four := f
      placement := he
      pos₁ := p1
      pos₂ := p2
      pos₃ := p3
      length := hL
      side₁ := s1
      side₂ := s2
      side₃ := s3
      norm_u := n1
      norm_u₁ := n2
      norm_w := n3
      reflect_c := rc
      reflect_d := rd
      Q_pos := Qpos
      unit := unit
      Q_eq := Qeq
      coords_u := cu
      coords_w := cw
      X_bary := ⟨H.X_a, H.X_b, H.X_c, H.X_d⟩
      Y_bary := ⟨H.P_a, H.P_b, H.P_c, H.P_d⟩
      Z_bary := ⟨H.Q_a, H.Q_b, H.Q_c, H.Q_d⟩
      right_c := C.right_ac
      right_d := C.right_ad }⟩

namespace PlanarTriangle

variable {e : Point ≃ᵃⁱ[ℝ] Point} {Q σ : ℝ} {u u₁ w : Point} {l₁ l₂ l₃ : ℝ}
  (T : PlanarTriangle v a b c d X Y Z L e Q σ u u₁ w l₁ l₂ l₃)

include T

/-- The motion of the closed path carries the incoming velocity to the outgoing one. -/
theorem motion_velocity : (mirrorMotion v c d).linearIsometryEquiv w = u := by
  change faceTurn v c (faceTurn v d w) = u
  have invol (m : Face) (q : Point) : faceTurn v m (faceTurn v m q) = q :=
    Submodule.reflection_reflection _ q
  rw [T.reflect_d, invol, T.reflect_c, invol]

/-- The motion of the closed path moves the first corner forward by the length. -/
theorem motion_corner : mirrorMotion v c d X = X + L • u := by
  have invol (m : Face) (q : Point) : faceTurn v m (faceTurn v m q) = q :=
    Submodule.reflection_reflection _ q
  have h1 : faceMirror v d X = Y + (l₂ + l₃) • u₁ := by
    conv_lhs => rw [T.side₃]
    rw [faceMirror_line d T.Z_bary.2.2.2, T.reflect_d, invol, T.side₂, add_smul, add_assoc]
  change faceMirror v c (faceMirror v d X) = X + L • u
  rw [h1, faceMirror_line c T.Y_bary.2.2.1, T.reflect_c, invol, T.side₁, ← T.length, add_assoc,
    ← add_smul, ← add_assoc]

/-- The motion of the closed path fixes the normal of the face of the ray. -/
theorem motion_normal : (mirrorMotion v c d).linearIsometryEquiv
    (e.linearIsometryEquiv.symm (azimuthParts 0 0 (-1) 0)) =
      e.linearIsometryEquiv.symm (azimuthParts 0 0 (-1) 0) := by
  have hv := T.independent
  have ha : 0 < ‖grad v a‖ := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv a)
  have hn : e.linearIsometryEquiv.symm (azimuthParts 0 0 (-1) 0) =
      (-(‖grad v a‖)⁻¹) • grad v a := by
    have h1 : e.linearIsometryEquiv (grad v a) = !₂[0, ‖grad v a‖, 0] := by
      have h2 (i : Fin 3) : e.linearIsometryEquiv (grad v a) i =
          ⟪grad v a, e.linearIsometryEquiv.symm (EuclideanSpace.single i 1)⟫ := by
        rw [← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
          EuclideanSpace.inner_single_right]
        simp
      ext i
      rw [h2, T.placement.grad_i, LinearIsometryEquiv.apply_symm_apply]
      fin_cases i <;> simp
    apply e.linearIsometryEquiv.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, h1]
    have h0 := ha.ne'
    ext i
    fin_cases i <;> simp [azimuthParts, h0]
  have perp (m : Face) (hm : dihedral v a m = Real.pi / 2) :
      ⟪grad v m, e.linearIsometryEquiv.symm (azimuthParts 0 0 (-1) 0)⟫ = 0 := by
    have h1 := cos_dihedral_grad hv a m
    rw [hm, Real.cos_pi_div_two, eq_comm, div_eq_zero_iff, neg_eq_zero] at h1
    have h2 : ⟪grad v a, grad v m⟫ = 0 := h1.resolve_right
      (mul_pos ha (norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m))).ne'
    rw [hn, real_inner_smul_right, real_inner_comm, h2, mul_zero]
  exact mirrorMotion_normal (perp c T.right_c) (perp d T.right_d)

end PlanarTriangle

/-- **The row numbers of a planar triangle.** For the certified hull of a planar row, the active
dihedral angle is the opening of the key, and the number `Q` of the direction is the key number. -/
theorem planar_row_numbers {hv : AffineIndependent ℝ v} {hL : 0 < L}
    (P : PhysicalRow v hv L hL) (C : PlanarHingeCertificate v a b c d X Y Z)
    (hset : P.contact = contactSet (X, Y, Z)) :
    dihedral v a b = P.row.key.angle ∧
      L * ‖grad v c + grad v d‖ / 2 = P.row.key.Q := by
  have ne : ∀ i j : Fin 4, i ≠ j → P.ρ i ≠ P.ρ j := fun i j h => P.ρ.injective.ne h
  have f : Four (P.ρ 0) (P.ρ 1) (P.ρ 2) (P.ρ 3) :=
    ⟨ne 0 1 (by decide), ne 0 2 (by decide), ne 0 3 (by decide),
      ne 1 2 (by decide), ne 1 3 (by decide), ne 2 3 (by decide)⟩
  have hwi : AffineIndependent ℝ (periodVertices v L hL) :=
    affineIndependent_periodVertices hv L hL
  have hc : (0 : ℝ) < 2 / L := div_pos two_pos hL
  have active : ¬ ImageAngle (dihedral v (P.ρ 0) (P.ρ 1)) := by
    rintro ⟨m, hm, he⟩
    refine P.active (m : ℤ) ?_
    have ho : opening (ActiveRow.Geometry.baryNormal (periodVertices v L hL) (P.ρ 0))
        (ActiveRow.Geometry.baryNormal (periodVertices v L hL) (P.ρ 1)) =
          dihedral v (P.ρ 0) (P.ρ 1) := by
      rw [HearingTetrahedra.Wave.FirstArrival.opening_baryNormal_eq_dihedral _ hwi f.ab]
      exact dihedral_smul v hv hc _ _
    change Real.pi / opening (ActiveRow.Geometry.baryNormal (periodVertices v L hL) (P.ρ 0))
      (ActiveRow.Geometry.baryNormal (periodVertices v L hL) (P.ρ 1)) = _
    rw [ho, he]
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    field_simp
  have line : ∀ (m p q : Face) (r : ℝ), m ≠ p → m ≠ q →
      FourFacePaths.bary v m (v p + r • (v q - v p)) = 0 := by
    intro m p q r hp hq
    have e : v p + r • (v q - v p) = (1 - r) • v p + r • v q := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [e, OrbitCover.bary_combination m _ _ (sub_add_cancel 1 r), FourFacePaths.bary_vertex v hv,
      FourFacePaths.bary_vertex v hv, if_neg hp, if_neg hq, mul_zero, mul_zero, add_zero]
  set F := mirrorFoot v P.ρ P.s with hF
  have F0 : FourFacePaths.bary v (P.ρ 0) F = 0 := line _ _ _ _ f.ac f.ad
  have F1 : FourFacePaths.bary v (P.ρ 1) F = 0 := line _ _ _ _ f.bc f.bd
  have mem : F ∈ contactSet (X, Y, Z) := by
    rw [← hset, PhysicalRow.contact]
    have h1 : P.cycle.1 = F := P.cycle_contact
    rw [← h1]
    exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  have zeros : ∀ (W : Point) (m n : Face), faces v W = {m, n} → FourFacePaths.bary v (P.ρ 0) W = 0 →
      FourFacePaths.bary v (P.ρ 1) W = 0 →
        (P.ρ 0 = m ∧ P.ρ 1 = n) ∨ (P.ρ 0 = n ∧ P.ρ 1 = m) := by
    intro W m n h h0 h1
    have m0 : P.ρ 0 ∈ faces v W := mem_faces.mpr h0
    have m1 : P.ρ 1 ∈ faces v W := mem_faces.mpr h1
    rw [h, Finset.mem_insert, Finset.mem_singleton] at m0 m1
    have h01 := f.ab
    rcases m0 with m0 | m0 <;> rcases m1 with m1 | m1
    · exact absurd (m0.trans m1.symm) h01
    · exact Or.inl ⟨m0, m1⟩
    · exact Or.inr ⟨m0, m1⟩
    · exact absurd (m0.trans m1.symm) h01
  have swap (i j : Face) : dihedral v i j = dihedral v j i := by
    rw [TetraGram.dihedral, TetraGram.dihedral, InnerProductGeometry.angle_comm]
  have silent : ∀ (W : Point) (m n : Face), faces v W = {m, n} → ImageAngle (dihedral v m n) →
      F ≠ W := by
    intro W m n h hi e
    rcases zeros W m n h (e ▸ F0) (e ▸ F1) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact active (by rwa [h0, h1])
    · exact active (by rwa [h0, h1, swap])
  have FX : F = X := by
    obtain ⟨Xa, Xb, Xc, Xd⟩ : FourFacePaths.bary v a X = 0 ∧ FourFacePaths.bary v b X = 0 ∧
        0 < FourFacePaths.bary v c X ∧ 0 < FourFacePaths.bary v d X := by
      have H := planarLoop_of_certificate C rfl
      exact ⟨H.X_a, H.X_b, H.X_c, H.X_d⟩
    have H := planarLoop_of_certificate C rfl
    have h1 : F ∈ convexJoin ℝ {X} (segment ℝ Y Z) := by
      rw [← convexHull_pair, ← convexHull_insert (Set.insert_nonempty _ _)]
      exact mem
    obtain ⟨x, hx, G, ⟨γ, δ, hγ, hδ, hγδ, hG⟩, α, β, hα, hβ, hαβ, hF⟩ :=
      mem_convexJoin.mp h1
    rw [Set.mem_singleton_iff.mp hx] at hF
    have coord (m : Face) : FourFacePaths.bary v m F = α * FourFacePaths.bary v m X +
        β * (γ * FourFacePaths.bary v m Y + δ * FourFacePaths.bary v m Z) := by
      rw [← hF, OrbitCover.bary_combination m _ _ hαβ, ← hG, OrbitCover.bary_combination m _ _ hγδ]
    have one : ∃ m : Face, m ≠ a ∧ FourFacePaths.bary v m F = 0 := by
      by_cases h : P.ρ 0 = a
      · exact ⟨P.ρ 1, fun h' => f.ab (h.trans h'.symm), F1⟩
      · exact ⟨P.ρ 0, h, F0⟩
    have two : ∀ (p q s t : ℝ), 0 ≤ p → 0 ≤ q → 0 < s → 0 < t → p * s + q * t = 0 →
        p = 0 ∧ q = 0 := by
      intro p q s t hp hq hs ht h
      have h2 := (add_eq_zero_iff_of_nonneg (mul_nonneg hp hs.le) (mul_nonneg hq ht.le)).mp h
      exact ⟨(mul_eq_zero.mp h2.1).resolve_right hs.ne',
        (mul_eq_zero.mp h2.2).resolve_right ht.ne'⟩
    have cover : ∀ m : Face, m = a ∨ m = b ∨ m = c ∨ m = d := by
      obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := C.four
      have all : ∀ p q s t m : Fin 4, p ≠ q → p ≠ s → p ≠ t → q ≠ s → q ≠ t → s ≠ t →
          m = p ∨ m = q ∨ m = s ∨ m = t := by decide
      exact fun m => all a b c d m hab hac had hbc hbd hcd
    obtain ⟨m, hma, hm⟩ := one
    rw [coord] at hm
    rcases cover m with h | h | h | h <;> rw [h] at hm
    · exact (hma h).elim
    · rw [Xb, mul_zero, zero_add, mul_add, ← mul_assoc, ← mul_assoc] at hm
      obtain ⟨h2, h3⟩ := two _ _ _ _ (mul_nonneg hβ hγ) (mul_nonneg hβ hδ) H.P_b H.Q_b hm
      have h4 : β = 0 := by linear_combination h2 + h3 - β * hγδ
      have h5 : α = 1 := by linear_combination hαβ - h4
      rw [← hF, h4, h5, one_smul, zero_smul, add_zero]
    · rw [H.P_c, mul_zero, zero_add, ← mul_assoc] at hm
      obtain ⟨h2, h3⟩ := two _ _ _ _ hα (mul_nonneg hβ hδ) Xc H.Q_c hm
      have h4 : β = 1 := by linear_combination hαβ - h2
      have h5 : δ = 0 := by rwa [h4, one_mul] at h3
      have h6 : γ = 1 := by linear_combination hγδ - h5
      have h7 : F = Y := by
        rw [← hF, ← hG, h2, h4, h5, h6, zero_smul, zero_add, one_smul, one_smul, zero_smul,
          add_zero]
      exact absurd h7 (silent Y a c C.faces_Y C.image_ac)
    · rw [H.Q_d, mul_zero, add_zero, ← mul_assoc] at hm
      obtain ⟨h2, h3⟩ := two _ _ _ _ hα (mul_nonneg hβ hγ) Xd H.P_d hm
      have h4 : β = 1 := by linear_combination hαβ - h2
      have h5 : γ = 0 := by rwa [h4, one_mul] at h3
      have h6 : δ = 1 := by linear_combination hγδ - h5
      have h7 : F = Z := by
        rw [← hF, ← hG, h2, h4, h5, h6, zero_smul, zero_add, one_smul, zero_smul, zero_add,
          one_smul]
      exact absurd h7 (silent Z a d C.faces_Z C.image_ad)
  have pair := zeros X a b C.faces_X (FX ▸ F0) (FX ▸ F1)
  have angle : dihedral v a b = P.row.key.angle := by
    rw [row_key_angle_eq_dihedral P]
    rcases pair with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, swap]
  refine ⟨angle, ?_⟩
  have others : grad v c + grad v d = grad v (P.ρ 2) + grad v (P.ρ 3) := by
    have h1 := (Equiv.sum_comp P.ρ (grad v)).trans (FourFacePaths.grad_sum v)
    simp only [Fin.sum_univ_four] at h1
    have h2 : grad v a + grad v b + grad v c + grad v d = 0 := by
      obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := C.four
      have huniv : (Finset.univ : Finset Face) = {a, b, c, d} := by
        symm
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_insert_of_notMem (by simpa using hcd), Finset.card_singleton,
          Fintype.card_fin]
      have hs := FourFacePaths.grad_sum v
      rw [huniv, Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simpa using hcd),
        Finset.sum_singleton] at hs
      rw [← hs]
      abel
    have h3 : grad v a + grad v b = grad v (P.ρ 0) + grad v (P.ρ 1) := by
      rcases pair with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1]
      · rw [h0, h1, add_comm]
    have h4 : grad v a + grad v b + (grad v c + grad v d) =
        grad v a + grad v b + (grad v (P.ρ 2) + grad v (P.ρ 3)) := by
      rw [← add_assoc, h2]
      conv_rhs => rw [h3, ← add_assoc, h1]
    exact add_left_cancel h4
  have nn : ∀ i : Fin 4, toLp 2 (ActiveRow.Geometry.baryNormal (periodVertices v L hL) (P.ρ i)) =
      -((L / 2) • grad v (P.ρ i)) := by
    intro i
    have gradw : grad (periodVertices v L hL) (P.ρ i) = (L / 2) • grad v (P.ρ i) := by
      have h := grad_smul v hv hc (P.ρ i)
      rw [inv_div] at h
      exact h
    rw [HearingTetrahedra.Wave.FirstArrival.baryNormal_eq_outwardGradient _ hwi, outwardGradient,
      toLp_ofLp, gradw]
  rw [row_key_Q P, AreaNormals.len_eq_norm, toLp_add, nn, nn, ← neg_add, norm_neg, ← smul_add,
    norm_smul, Real.norm_of_nonneg (div_pos hL two_pos).le, others]
  ring

end HearingTetrahedra.Wave.RowEvaluation
