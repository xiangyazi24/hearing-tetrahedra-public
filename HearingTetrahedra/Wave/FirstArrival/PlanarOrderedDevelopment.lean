import HearingTetrahedra.Wave.FirstArrival.PlanarStationarity
import HearingTetrahedra.FirstActive.TwoMirrorAcute
import Mathlib.Analysis.Convex.Segment

/-! # Ordered unfolding at a planar minimizing hinge

The edge variation is only along the common hinge. Rightness identifies
the missing normal direction inside the common face, so a full-face
variation is neither assumed nor needed. -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open NormedSpace InnerProductGeometry
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

/-- In the face plane, a vector perpendicular to the right hinge is
parallel to the normal of the other hinge face. -/
theorem planar_hinge_normal {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d) (h : dihedral v a c = Real.pi / 2)
    {W : Point} (ha : ⟪grad v a, W⟫ = 0)
    (he : ⟪v d - v b, W⟫ = 0) :
    ∃ z : ℝ, W = z • normalize (normal v c) := by
  let g := grad v c
  let T := transverse g W
  have hc : ⟪grad v c, T⟫ = 0 := inner_transverse g W
  have hT : ⟪grad v a, T⟫ = 0 := by
    dsimp only [T, g]
    rw [transverse_apply, inner_sub_right, real_inner_smul_right, ha, inner_grad_eq_zero_of_right hv h,
      mul_zero, sub_zero]
  have hge : ⟪grad v c, v d - v b⟫ = 0 := grad_inner_vertex_sub hv f.cd f.bc.symm
  have hET : ⟪v d - v b, T⟫ = 0 := by
    dsimp only [T, g]
    rw [transverse_apply, inner_sub_right, real_inner_smul_right, ← real_inner_comm
      (v d - v b) (grad v c), he, hge, mul_zero, sub_zero]
  let P := v b + T
  have hmem (i : Face) (hib : i ≠ b) (hi : ⟪grad v i, T⟫ = 0) :
      i ∈ faces v P := by
    apply mem_faces.mpr
    change bary v i (v b + T) = 0
    rw [← one_smul ℝ T, bary_add_smul_eq_of_inner_zero v i hi,
      bary_vertex v hv, if_neg hib]
  have fac : Four a c b d := ⟨f.ac,f.ab,f.ad,f.bc.symm,f.cd,f.bd⟩
  have hp := ProductEndpoint.point_eq_two_vertices_line hv fac (hmem a f.ab hT)
    (hmem c f.bc.symm hc)
  have hp' : T = bary v d P • (v d - v b) := by
    change v b + T = _ at hp
    exact add_left_cancel hp
  have hzero : T = 0 := by
    have ht : ⟪T,T⟫ = 0 := by
      refine (congrArg (fun z : Point => ⟪z,T⟫) hp').trans ?_
      rw [real_inner_smul_left, hET, mul_zero]
    rw [real_inner_self_eq_norm_sq] at ht
    exact norm_eq_zero.mp (by nlinarith : ‖T‖ = 0)
  have hw : W = axial g W • g := by
    change transverse g W = 0 at hzero
    rw [transverse_apply] at hzero
    exact sub_eq_zero.mp hzero
  refine ⟨axial g W * ((signedContent v)⁻¹ * ‖normal v c‖), ?_⟩
  calc
    W = axial g W • g := hw
    _ = axial g W • ((signedContent v)⁻¹ • normal v c) := rfl
    _ = _ := by
      conv_lhs => rw [← norm_smul_normalize (normal v c)]
      simp only [smul_smul]

private theorem normalize_sub_tangent {v : Face → Point} {a : Face} {P Q : Point}
    (hp : a ∈ faces v P) (hq : a ∈ faces v Q) :
    ⟪grad v a, normalize (P-Q)⟫ = 0 := by
  have h := bary_sub v a P Q
  rw [mem_faces.mp hp, mem_faces.mp hq, sub_self] at h
  rw [inner_normalize_right, show ⟪grad v a, P-Q⟫ = 0 by linarith only [h], zero_div]

/-- A noncollinear planar contact reflects in the hinge normal. The second
and third legs need not admit independent two-sided variations in their
ambient faces. -/
theorem planar_specular {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d) (right : dihedral v a c = Real.pi/2)
    {X Y Z : Point} (hx : a ∈ faces v X) (hy : a ∈ faces v Y) (hz : a ∈ faces v Z)
    (hxy : X ≠ Y) (hyz : Y ≠ Z)
    (ht : ⟪v d-v b, normalize (Y-X)⟫ + ⟪v d-v b, normalize (Y-Z)⟫ = 0)
    (hne : normalize (Y-X) ≠ normalize (Z-Y)) :
    normalize (Y-X) = mirror (normalize (normal v c)) (normalize (Z-Y)) := by
  let p := normalize (Y-X)
  let q := normalize (Z-Y)
  have ha : ⟪grad v a, p-q⟫ = 0 := by
    rw [inner_sub_right, normalize_sub_tangent hy hx, normalize_sub_tangent hz hy, sub_zero]
  have he : ⟪v d-v b,p-q⟫ = 0 := by
    rw [show Y-Z = -(Z-Y) by abel, normalize_neg, inner_neg_right] at ht
    rw [inner_sub_right]
    exact ht
  obtain ⟨s,hs⟩ := planar_hinge_normal hv f right ha he
  exact mirror_of_unit_sub_eq_smul
    (norm_normalize (sub_ne_zero.mpr hxy.symm))
    (norm_normalize (sub_ne_zero.mpr hyz.symm))
    (norm_normalize (normal_ne_zero v hv c)) hs hne

variable {a b c d : Face} {X Y Z : Point}

/-- Unfolding a planar contact at its second corner across the first mirror. -/
theorem planar_faceMirror_X_at_Y {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : PlanarHingeConfig v a b c d X Y Z) :
    faceMirror v c X = Y + (dist X Y / dist Y Z) • (Y - Z) := by
  let n := normalize (normal v c)
  have hn : ‖n‖ = 1 := norm_normalize (normal_ne_zero v hv c)
  have cert := cfg.planar_hinge_certificate
  have hlaw := planar_specular hv cfg.four cert.right_ac cfg.xa cfg.ya cert.planar.2.2
    cfg.X_ne_Y cfg.Y_ne_Z cfg.stationarity_edge_Y
    (normalize_YX_ne_ZY cfg.nondegenerate.2 cfg.X_ne_Y cfg.Y_ne_Z)
  have ha : Y - X ≠ 0 := sub_ne_zero.mpr cfg.X_ne_Y.symm
  have hb : Z - Y ≠ 0 := sub_ne_zero.mpr cfg.Y_ne_Z.symm
  have hm := mirror_eq_smul_of_specular hn ha hb hlaw
  have hface : faceMirror v c X = Y + mirror n (X - Y) := by
    rw [faceMirror_eq_about hv c X (mem_faces.mp cfg.yc)]
  rw [hface]
  have hneg : mirror n (X - Y) = - mirror n (Y - X) := by
    rw [show X - Y = -(Y - X) by abel, map_neg]
  rw [hneg, hm]
  have h1 : ‖Y - X‖ = dist X Y := by rw [dist_eq_norm, norm_sub_rev]
  have h2 : ‖Z - Y‖ = dist Y Z := by rw [dist_eq_norm, norm_sub_rev]
  rw [h1, h2]
  rw [show -((dist X Y / dist Y Z) • (Z - Y)) =
      (dist X Y / dist Y Z) • (Y - Z) by
    rw [← smul_neg, show -(Z - Y) = Y - Z by abel]]

/-- Unfolding the specular contact at the third corner across the second mirror. -/
theorem planar_faceMirror_X_at_Z {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : PlanarHingeConfig v a b c d X Y Z) :
    faceMirror v d X = Z + (dist X Z / dist Y Z) • (Z - Y) := by
  let n := normalize (normal v d)
  have hn : ‖n‖ = 1 := norm_normalize (normal_ne_zero v hv d)
  have cert := cfg.planar_hinge_certificate
  have f : Four a b d c :=
    ⟨cfg.four.ab,cfg.four.ad,cfg.four.ac,cfg.four.bd,cfg.four.bc,cfg.four.cd.symm⟩
  have hlaw := planar_specular hv f cert.right_ad cfg.ya cert.planar.2.2 cfg.xa
    cfg.Y_ne_Z cfg.X_ne_Z.symm (by simpa only [add_comm] using cfg.stationarity_edge_Z cert.planar.2.2)
    (normalize_ZY_ne_XZ cfg.nondegenerate.2 cfg.X_ne_Y cfg.Y_ne_Z cfg.X_ne_Z)
  have ha : Z - Y ≠ 0 := sub_ne_zero.mpr cfg.Y_ne_Z.symm
  have hb : X - Z ≠ 0 := sub_ne_zero.mpr cfg.X_ne_Z
  have hm := mirror_eq_smul_of_specular hn ha hb hlaw
  have hface : faceMirror v d X = Z + mirror n (X - Z) := by
    rw [faceMirror_eq_about hv d X (mem_faces.mp cfg.zd)]
  have hmM : mirror n (X - Z) = (‖X - Z‖ / ‖Z - Y‖) • (Z - Y) := by
    have h1 := congrArg (mirror n) hm
    rw [mirror_mirror hn (Z - Y), map_smul] at h1
    let c0 := ‖Z - Y‖ / ‖X - Z‖
    have hc0 : c0 ≠ 0 :=
      div_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)
    calc
      mirror n (X - Z) = c0⁻¹ • (c0 • mirror n (X - Z)) := by
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c0⁻¹ • (Z - Y) := by rw [← h1]
      _ = (‖X - Z‖ / ‖Z - Y‖) • (Z - Y) := by
        congr 1
        dsimp only [c0]
        field_simp [(norm_ne_zero_iff.mpr ha), (norm_ne_zero_iff.mpr hb)]
  rw [hface, hmM]
  have h1 : ‖Z - Y‖ = dist Y Z := by rw [dist_eq_norm, norm_sub_rev]
  have h2 : ‖X - Z‖ = dist X Z := by rw [dist_eq_norm]
  rw [h1, h2]

/-- The ordered development of the two mirrored contacts. -/
theorem planar_two_mirror_development {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : PlanarHingeConfig v a b c d X Y Z) :
    faceMirror v c X = Y + (dist X Y / dist Y Z) • (Y - Z) ∧
      faceMirror v d X = Z + (dist X Z / dist Y Z) • (Z - Y) ∧
      dist (faceMirror v c X) (faceMirror v d X) = trianglePerimeter (X, Y, Z) := by
  have hYc := planar_faceMirror_X_at_Y hv cfg
  have hZd := planar_faceMirror_X_at_Z hv cfg
  refine ⟨hYc, hZd, ?_⟩
  have hdpos : 0 < dist Y Z := dist_pos.mpr cfg.Y_ne_Z
  let α := dist X Y / dist Y Z
  let β := dist X Z / dist Y Z
  have hα : 0 < α := div_pos (dist_pos.mpr cfg.X_ne_Y) hdpos
  have hβ : 0 < β := div_pos (dist_pos.mpr cfg.X_ne_Z) hdpos
  have hBA : faceMirror v d X - faceMirror v c X = (1 + α + β) • (Z - Y) := by
    rw [hZd, hYc]
    dsimp only [α, β]
    module
  have hnorm : dist (faceMirror v c X) (faceMirror v d X) = (1 + α + β) * dist Y Z := by
    rw [dist_eq_norm, show faceMirror v c X - faceMirror v d X =
      -((1 + α + β) • (Z - Y)) by rw [← hBA]; abel, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hYZ : ‖Z - Y‖ = dist Y Z := by rw [dist_eq_norm, norm_sub_rev]
    rw [hYZ]
  have htri : trianglePerimeter (X, Y, Z) = (1 + α + β) * dist Y Z := by
    have hdne : dist Y Z ≠ 0 := ne_of_gt hdpos
    dsimp only [trianglePerimeter, α, β]
    rw [add_mul, add_mul, one_mul, div_mul_cancel₀ _ hdne,
      div_mul_cancel₀ _ hdne, dist_comm Z X]
    ring
  rw [hnorm, htri]

theorem planar_two_mirror_ordered {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : PlanarHingeConfig v a b c d X Y Z) :
    faceMirror v c X = Y + (dist X Y / dist Y Z) • (Y - Z) ∧
      faceMirror v d X = Z + (dist X Z / dist Y Z) • (Z - Y) ∧
      Y ∈ openSegment ℝ (faceMirror v c X) (faceMirror v d X) ∧
      Z ∈ openSegment ℝ (faceMirror v c X) (faceMirror v d X) ∧
      dist (faceMirror v c X) (faceMirror v d X) = trianglePerimeter (X, Y, Z) := by
  have hdev := planar_two_mirror_development hv cfg
  obtain ⟨hYc, hZd, hdist⟩ := hdev
  let A := faceMirror v c X
  let B := faceMirror v d X
  let α := dist X Y / dist Y Z
  let β := dist X Z / dist Y Z
  have hdpos : 0 < dist Y Z := dist_pos.mpr cfg.Y_ne_Z
  have hα : 0 < α := div_pos (dist_pos.mpr cfg.X_ne_Y) hdpos
  have hβ : 0 < β := div_pos (dist_pos.mpr cfg.X_ne_Z) hdpos
  let D := 1 + α + β
  have hDpos : 0 < D := by dsimp only [D]; linarith
  let tY := α / D
  let tZ := (1 + α) / D
  have htY0 : 0 < tY := div_pos hα hDpos
  have htZ0 : 0 < tZ := div_pos (by linarith) hDpos
  have htY1 : tY < 1 := by
    have h := (div_lt_iff₀ hDpos).mpr (show α < 1 * D by dsimp only [D]; linarith)
    simpa [tY] using h
  have htZ1 : tZ < 1 := by
    have h := (div_lt_iff₀ hDpos).mpr (show 1 + α < 1 * D by dsimp only [D]; linarith)
    simpa [tZ] using h
  have hBA : B - A = D • (Z - Y) := by
    dsimp only [B, A, D, α, β]
    rw [hZd, hYc]
    module
  have hA_form : A = Y - α • (Z - Y) := by
    dsimp only [A, α]
    rw [hYc, show Y - Z = -(Z - Y) by abel, smul_neg]
    abel
  have htYD : tY * D = α := by
    dsimp only [tY]
    exact div_mul_cancel₀ α (ne_of_gt hDpos)
  have htZD : tZ * D = 1 + α := by
    dsimp only [tZ]
    exact div_mul_cancel₀ (1 + α) (ne_of_gt hDpos)
  have hYeq : Y = (1 - tY) • A + tY • B := by
    have hone : (1 - tY) • A + tY • B = A + tY • (B - A) := by module
    rw [hone, hBA, hA_form, smul_smul, htYD]
    abel
  have hZeq : Z = (1 - tZ) • A + tZ • B := by
    have hone : (1 - tZ) • A + tZ • B = A + tZ • (B - A) := by module
    rw [hone, hBA, hA_form, smul_smul, htZD]
    have hZvec : Z = Y + (Z - Y) := by abel
    rw [hZvec, add_smul, one_smul]
    abel
  have hYmem : Y ∈ openSegment ℝ A B := by
    rw [openSegment_eq_image]
    exact ⟨tY, ⟨htY0, htY1⟩, hYeq.symm⟩
  have hZmem : Z ∈ openSegment ℝ A B := by
    rw [openSegment_eq_image]
    exact ⟨tZ, ⟨htZ0, htZ1⟩, hZeq.symm⟩
  exact ⟨hYc, hZd, hYmem, hZmem, hdist⟩

/-- Ordered planar unfolding supplies the exact marked foot and original
period without an extra developed-distance hypothesis. -/
theorem planar_mark_and_clock
    {v : Face → Point} {a b c d : Face} {X Y Z : Point}
    (cfg : PlanarHingeConfig v a b c d X Y Z) :
    X = markedFoot v a b c d ∧ trianglePerimeter (X,Y,Z) = markedChartLength v a b c d :=
  planar_mark_and_clock_of_development cfg (planar_two_mirror_development cfg.hv cfg).2.2

end HearingTetrahedra.Wave.FirstArrival
