import HearingTetrahedra.FirstActive.PlanarHingesBase

/-!
# Planar hinges: conclusions

The transverse push formula at the second corner forces a right opening at `ac`, zero azimuth,
and a third contact on `ad`; repeating the push gives a second right opening.  The three
contacts form a planar generalized billiard in the face `a`with the contact word `C4`.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram WedgeBounds
open scoped RealInnerProductSpace Topology
open Filter InnerProductGeometry NormedSpace

namespace PlanarHingeConfig

variable {v : Face → Point} {a b c d : Face} {X Y Z : Point}

/-- Nonnegativity of the transverse push derivative at `Y` forces a right opening
at `ac` and zero azimuth. -/
theorem right_hinge_ac_and_zero_azimuth (cfg : PlanarHingeConfig v a b c d X Y Z) :
    dihedral v a c = Real.pi / 2 ∧ hingeAzimuth v b c d Y Z = 0 := by
  obtain ⟨hs, hφ0, hφle, hder⟩ := cfg.push_Y_derivative_formula
  have hge : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (fun ε : ℝ => trianglePerimeter
        (X, Y + ε • normalize (normalRay v b d a), Z)) 0 ≤
      (fun ε : ℝ => trianglePerimeter
        (X, Y + ε • normalize (normalRay v b d a), Z)) ε := by
    filter_upwards [cfg.eventually_feasible_push_Y] with ε hε
    have hmin := cfg.minimal.2 (X, Y + ε • normalize (normalRay v b d a), Z)
      (feasibleTriangle_cycleFeasible hε)
    simpa using hmin
  have hnonneg : 0 ≤ -(hingeSpeed v b c d X Y) *
      (Real.cos (dihedral v a c) +
        Real.cos (dihedral v a c - hingeAzimuth v b c d Y Z)) :=
    nonneg_deriv_of_eventually_ge_nhdsGT hder hge
  exact transverse_push_right_and_zero hs cfg.dihedral_ac_pos
    cfg.dihedral_ac_le_half_pi hφ0 hφle hnonneg

/-- Vanishing azimuth at `Y` puts the third corner on the face `a`. -/
theorem z_mem_face_a_of_azimuth_zero (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hφ : hingeAzimuth v b c d Y Z = 0) : a ∈ faces v Z := by
  let rC := sectionPoint (v b) (v d) (v a)
  let rA := sectionPoint (v b) (v d) (v c)
  let w := transverse (v d - v b) (Z - Y)
  have hangle : angle rA w = 0 := by
    have h := hφ
    dsimp only [hingeAzimuth, normalRay] at h
    simpa [rA, w] using h
  obtain ⟨_hrA_ne, r, _hrpos, hweq⟩ := angle_eq_zero_iff.mp hangle
  have hlin0 : bary v a Z • rC + bary v c Z • rA = r • rA := by
    rw [← cfg.transverse_ZY_eq]
    simpa [w] using hweq
  have hα0 : bary v a Z = 0 := by
    by_contra hα
    have hαne : bary v a Z ≠ 0 := hα
    have hlin : bary v a Z • rC = (r - bary v c Z) • rA := by
      calc
        bary v a Z • rC =
            (bary v a Z • rC + bary v c Z • rA) - bary v c Z • rA := by abel
        _ = r • rA - bary v c Z • rA := by rw [hlin0]
        _ = (r - bary v c Z) • rA := by rw [← sub_smul]
    have hrC : rC = ((r - bary v c Z) / bary v a Z) • rA := by
      calc
        rC = (bary v a Z)⁻¹ • (bary v a Z • rC) := by
          rw [smul_smul, inv_mul_cancel₀ hαne, one_smul]
        _ = (bary v a Z)⁻¹ • ((r - bary v c Z) • rA) := by rw [hlin]
        _ = ((r - bary v c Z) / bary v a Z) • rA := by
          rw [smul_smul, div_eq_mul_inv, mul_comm]
    exact cfg.rayC_not_smul_rayA _ hrC
  exact mem_faces.mpr hα0

/-- After the azimuth vanishes, the third corner has exactly the two face
incidences `a,d`. -/
theorem faces_Z_of_mem_a (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) : faces v Z = {a, d} :=
  faces_eq_pair_of_card_le_two cfg.four.ad (cfg.noVertex 2) hza cfg.zd

/-- The two complementary coordinates at the third corner sum to one. -/
theorem zb_add_zc (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) : bary v b Z + bary v c Z = 1 := by
  have hs := bary_sum v Z
  rw [sum_four_eq cfg.four (fun i => bary v i Z), mem_faces.mp hza,
    mem_faces.mp cfg.zd] at hs
  linarith

/-- The third corner is open on the edge `bc`. -/
theorem zb_pos (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) : 0 < bary v b Z := by
  apply bary_pos_of_not_mem_faces cfg.inside_Z
  rw [cfg.faces_Z_of_mem_a hza]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h => cfg.four.ab h.symm, fun h => cfg.four.bd h⟩

/-- The third corner is open on the edge `bc`. -/
theorem zc_pos (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) : 0 < bary v c Z := by
  apply bary_pos_of_not_mem_faces cfg.inside_Z
  rw [cfg.faces_Z_of_mem_a hza]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h => cfg.four.ac h.symm, fun h => cfg.four.cd h⟩

/-- The third corner is the open point of the edge `bc`. -/
theorem z_openSegment (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) : Z ∈ openSegment ℝ (v b) (v c) := by
  have f : Four a d b c :=
    ⟨cfg.four.ad, cfg.four.ab, cfg.four.ac, cfg.four.bd.symm, cfg.four.cd.symm,
      cfg.four.bc⟩
  have hdec := point_eq_two_vertices cfg.hv f hza cfg.zd
  exact ⟨bary v b Z, bary v c Z, cfg.zb_pos hza, cfg.zc_pos hza,
    cfg.zb_add_zc hza, hdec.symm⟩

/-- The derivative of the perimeter under a translation of the third corner
along the open edge `bc` vanishes. -/
theorem stationarity_edge_Z (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) :
    ⟪v c - v b, normalize (Z - X)⟫ + ⟪v c - v b, normalize (Z - Y)⟫ = 0 := by
  let u := v c - v b
  have hga : ⟪grad v a, u⟫ = 0 :=
    grad_inner_vertex_sub cfg.hv cfg.four.ac cfg.four.ab
  have hgd : ⟪grad v d, u⟫ = 0 :=
    grad_inner_vertex_sub cfg.hv cfg.four.cd.symm cfg.four.bd.symm
  have hb := eventually_bary_pos (v := v) (x := Z) (u := u) b (cfg.zb_pos hza)
  have hc := eventually_bary_pos (v := v) (x := Z) (u := u) c (cfg.zc_pos hza)
  have hfeas : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      FeasibleTriangle v (X, Y, Z + ε • u) := by
    filter_upwards [hb, hc] with ε hbε hcε
    have hza' : a ∈ faces v (Z + ε • u) := by
      rw [mem_faces, bary_add_smul_eq_of_inner_zero v a hga ε]
      exact mem_faces.mp hza
    have hzd' : d ∈ faces v (Z + ε • u) := by
      rw [mem_faces, bary_add_smul_eq_of_inner_zero v d hgd ε]
      exact mem_faces.mp cfg.zd
    have hz : Inside v (Z + ε • u) := by
      intro i
      rcases four_label_cases cfg.four i with rfl | rfl | rfl | rfl
      · rw [mem_faces.mp hza']
      · exact hbε.le
      · exact hcε.le
      · rw [mem_faces.mp hzd']
    refine ⟨cfg.inside_X, cfg.inside_Y, hz,
      ⟨a, b, cfg.active, cfg.xa, cfg.xb⟩, ?_⟩
    intro i
    rcases four_label_cases cfg.four i with rfl | rfl | rfl | rfl
    · exact Or.inl cfg.xa
    · exact Or.inl cfg.xb
    · exact Or.inr (Or.inl cfg.yc)
    · exact Or.inr (Or.inr hzd')
  have hloc : IsLocalMin (fun ε : ℝ => trianglePerimeter (X, Y, Z + ε • u)) 0 := by
    filter_upwards [hfeas] with ε hε
    simpa using cfg.minimal.2 (X, Y, Z + ε • u) (feasibleTriangle_cycleFeasible hε)
  have hder := hasDerivAt_perimeter_move_Z (X := X) (Y := Y) (Z := Z) (u := u)
    cfg.Y_ne_Z.symm cfg.X_ne_Z.symm
  have hzero := hloc.hasDerivAt_eq_zero hder
  rw [← inner_normalize_right u (Z - Y), ← inner_normalize_right u (Z - X)] at hzero
  linarith

/-- The edge `ad` is not active, because `X` carries the unique active contact. -/
theorem ad_not_active (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) : ¬ ActiveEdge v a d := by
  intro had
  have hactX : ActiveContact v (corner (X, Y, Z) 0) := by
    refine ⟨a, b, cfg.active, ?_, ?_⟩
    · simpa [corner] using cfg.xa
    · simpa [corner] using cfg.xb
  have hactZ : ActiveContact v (corner (X, Y, Z) 2) := by
    refine ⟨a, d, had, ?_, ?_⟩
    · simpa [corner] using hza
    · simpa [corner] using cfg.zd
  have h02 := at_most_one_active_corner cfg.hv cfg.minimal cfg.nondegenerate hactX hactZ
  exact (by decide : (0 : Fin 3) ≠ 2) h02

/-- The opening at `ad` is an image angle. -/
theorem imageAngle_ad (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) : ImageAngle (dihedral v a d) := by
  by_contra h
  exact cfg.ad_not_active hza ⟨cfg.four.ad, h⟩

/-- The opening at `ad` is at most a right angle. -/
theorem dihedral_ad_le_half_pi (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) : dihedral v a d ≤ Real.pi / 2 :=
  dihedral_le_half_pi_of_imageAngle cfg.hv cfg.four.ad (cfg.imageAngle_ad hza)

/-- The opening at `ad` is strictly positive. -/
theorem dihedral_ad_pos (cfg : PlanarHingeConfig v a b c d X Y Z) :
    0 < dihedral v a d :=
  (dihedral_mem_Ioo v cfg.hv a d cfg.four.ad).1

/-- Projection of the first corner onto the normal section at `bc` is along
the ray toward `d`. -/
theorem sectionPoint_bc_X (cfg : PlanarHingeConfig v a b c d X Y Z) :
    sectionPoint (v b) (v c) X =
      bary v d X • sectionPoint (v b) (v c) (v d) := by
  have hdec := point_eq_two_vertices cfg.hv cfg.four cfg.xa cfg.xb
  have h := sectionPoint_affine (v b) (v c) (v c) (v d) cfg.xc_add_xd
  rw [← hdec] at h
  simpa [sectionPoint_right] using h

/-- Projection of the second corner onto the normal section at `bc` is along
the ray toward `d`. -/
theorem sectionPoint_bc_Y (cfg : PlanarHingeConfig v a b c d X Y Z) :
    sectionPoint (v b) (v c) Y =
      bary v d Y • sectionPoint (v b) (v c) (v d) := by
  have f : Four a c b d :=
    ⟨cfg.four.ac, cfg.four.ab, cfg.four.ad, cfg.four.bc.symm, cfg.four.cd, cfg.four.bd⟩
  have hdec := point_eq_two_vertices cfg.hv f cfg.ya cfg.yc
  have h := sectionPoint_affine (v b) (v c) (v b) (v d) cfg.yb_add_yd
  rw [← hdec] at h
  simpa [sectionPoint_left] using h

/-- The third corner has zero projection in the normal section at `bc`. -/
theorem sectionPoint_bc_Z (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) : sectionPoint (v b) (v c) Z = 0 := by
  have f : Four a d b c :=
    ⟨cfg.four.ad, cfg.four.ab, cfg.four.ac, cfg.four.bd.symm, cfg.four.cd.symm,
      cfg.four.bc⟩
  have hdec := point_eq_two_vertices cfg.hv f hza cfg.zd
  have h := sectionPoint_affine (v b) (v c) (v b) (v c) (cfg.zb_add_zc hza)
  rw [← hdec] at h
  simpa [sectionPoint_left, sectionPoint_right] using h

/-- Projection of the interior leg `XZ` onto the normal section at `bc`. -/
theorem transverse_XZ_eq (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) :
    transverse (v c - v b) (X - Z) =
      bary v d X • sectionPoint (v b) (v c) (v d) := by
  have hZ : transverse (v c - v b) (Z - v b) = 0 := by
    simpa [sectionPoint] using cfg.sectionPoint_bc_Z hza
  have hX : transverse (v c - v b) (X - v b) =
      bary v d X • sectionPoint (v b) (v c) (v d) := by
    simpa [sectionPoint] using cfg.sectionPoint_bc_X
  calc
    transverse (v c - v b) (X - Z) =
        transverse (v c - v b) (X - v b) - transverse (v c - v b) (Z - v b) := by
      rw [show X - Z = (X - v b) - (Z - v b) by abel, map_sub]
    _ = bary v d X • sectionPoint (v b) (v c) (v d) := by rw [hX, hZ, sub_zero]

/-- Projection of the interior leg `YZ` onto the normal section at `bc`. -/
theorem transverse_YZ_eq (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) :
    transverse (v c - v b) (Y - Z) =
      bary v d Y • sectionPoint (v b) (v c) (v d) := by
  have hZ : transverse (v c - v b) (Z - v b) = 0 := by
    simpa [sectionPoint] using cfg.sectionPoint_bc_Z hza
  have hY : transverse (v c - v b) (Y - v b) =
      bary v d Y • sectionPoint (v b) (v c) (v d) := by
    simpa [sectionPoint] using cfg.sectionPoint_bc_Y
  calc
    transverse (v c - v b) (Y - Z) =
        transverse (v c - v b) (Y - v b) - transverse (v c - v b) (Z - v b) := by
      rw [show Y - Z = (Y - v b) - (Z - v b) by abel, map_sub]
    _ = bary v d Y • sectionPoint (v b) (v c) (v d) := by rw [hY, hZ, sub_zero]

/-- The normal-section rays at `bc` are nonzero. -/
theorem rayAd_ne_zero (cfg : PlanarHingeConfig v a b c d X Y Z) :
    sectionPoint (v b) (v c) (v d) ≠ 0 := by
  have hreg : RegularSection (v b) (v c) (v d) (v a) :=
    section_regular v cfg.hv b c d a cfg.four.bd cfg.four.ab.symm
      cfg.four.cd cfg.four.ac.symm cfg.four.ad.symm
  exact hreg.1

/-- The normal-section rays at `bc` are nonzero. -/
theorem rayD_ne_zero (cfg : PlanarHingeConfig v a b c d X Y Z) :
    sectionPoint (v b) (v c) (v a) ≠ 0 := by
  have hreg : RegularSection (v b) (v c) (v d) (v a) :=
    section_regular v cfg.hv b c d a cfg.four.bd cfg.four.ab.symm
      cfg.four.cd cfg.four.ac.symm cfg.four.ad.symm
  simpa [zero_smul] using hreg.2 0

/-- The angle between the normal-section rays at `bc` is the opening `ad`. -/
theorem angle_rayD_rayAd (cfg : PlanarHingeConfig v a b c d X Y Z) :
    angle (sectionPoint (v b) (v c) (v a)) (sectionPoint (v b) (v c) (v d)) =
      dihedral v a d := by
  have h := edgeOpening_eq_dihedral v cfg.hv b c d a cfg.four.bc cfg.four.bd
    cfg.four.ab.symm cfg.four.cd cfg.four.ac.symm cfg.four.ad.symm
  have h' : angle (sectionPoint (v b) (v c) (v d))
      (sectionPoint (v b) (v c) (v a)) = dihedral v d a := by
    simpa [edgeOpening, sectionPoint] using h
  rw [angle_comm, h', dihedral_comm]

/-- The barycentric gradient of face `a` pairs with the `a`-ray at `bc` to one. -/
theorem grad_inner_rayD (cfg : PlanarHingeConfig v a b c d X Y Z) :
    ⟪grad v a, sectionPoint (v b) (v c) (v a)⟫ = 1 := by
  let u := v c - v b
  let rD := sectionPoint (v b) (v c) (v a)
  have hnu : ⟪normal v a, u⟫ = 0 := by
    dsimp only [u]
    rw [normal_inner_sub, if_neg cfg.four.ac, if_neg cfg.four.ab]
    simp
  have hnormal : ⟪normal v a, rD⟫ = signedContent v := by
    dsimp only [rD, sectionPoint]
    rw [transverse_apply, inner_sub_right, real_inner_smul_right, hnu, mul_zero, sub_zero,
      normal_inner_sub, if_pos rfl, if_neg cfg.four.ab]
    simp
  calc
    ⟪grad v a, rD⟫ = ⟪(signedContent v)⁻¹ • normal v a, rD⟫ := by rw [grad]
    _ = (signedContent v)⁻¹ * ⟪normal v a, rD⟫ := real_inner_smul_left _ _ _
    _ = 1 := by rw [hnormal, inv_mul_cancel₀ (signedContent_ne_zero v cfg.hv)]

/-- Pushing into face `d` increases the `a`-coordinate. -/
theorem grad_inner_rayD_normalize_pos (cfg : PlanarHingeConfig v a b c d X Y Z) :
    0 < ⟪grad v a, normalize (normalRay v b c a)⟫ := by
  rw [normalRay, inner_normalize_right, cfg.grad_inner_rayD]
  have hpos : 0 < ‖sectionPoint (v b) (v c) (v a)‖ :=
    norm_pos_iff.mpr cfg.rayD_ne_zero
  exact div_pos zero_lt_one hpos

/-- Pushing into face `d` keeps the `d`-coordinate equal to zero. -/
theorem grad_inner_rayD_face_d_zero (cfg : PlanarHingeConfig v a b c d X Y Z) :
    ⟪grad v d, normalize (normalRay v b c a)⟫ = 0 := by
  have h1 : ⟪normal v d, v a - v b⟫ = 0 := by
    rw [normal_inner_sub, if_neg cfg.four.ad.symm, if_neg cfg.four.bd.symm]
    simp
  have h2 : ⟪normal v d, v c - v b⟫ = 0 := by
    rw [normal_inner_sub, if_neg cfg.four.cd.symm, if_neg cfg.four.bd.symm]
    simp
  have hnormal : ⟪normal v d, sectionPoint (v b) (v c) (v a)⟫ = 0 := by
    dsimp only [sectionPoint]
    rw [transverse_apply, inner_sub_right, real_inner_smul_right, h2, mul_zero, sub_zero, h1]
  have hgrad : ⟪grad v d, sectionPoint (v b) (v c) (v a)⟫ = 0 := by
    rw [grad, real_inner_smul_left, hnormal, mul_zero]
  rw [normalRay, inner_normalize_right, hgrad, zero_div]

/-- A small positive push of the third corner into face `d` stays admissible. -/
theorem eventually_feasible_push_Z (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      FeasibleTriangle v (X, Y, Z + ε • normalize (normalRay v b c a)) := by
  let eD := normalize (normalRay v b c a)
  have hga : 0 < ⟪grad v a, eD⟫ := cfg.grad_inner_rayD_normalize_pos
  have hgd : ⟪grad v d, eD⟫ = 0 := cfg.grad_inner_rayD_face_d_zero
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < bary v b (Z + ε • eD) :=
    (eventually_bary_pos (v := v) (x := Z) (u := eD) b (cfg.zb_pos hza)).filter_mono
      nhdsWithin_le_nhds
  have hc : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < bary v c (Z + ε • eD) :=
    (eventually_bary_pos (v := v) (x := Z) (u := eD) c (cfg.zc_pos hza)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hb, hc, self_mem_nhdsWithin] with ε hbε hcε hεpos
  let Z' := Z + ε • eD
  have hza' : bary v a Z' = ε * ⟪grad v a, eD⟫ := by
    dsimp only [Z']
    rw [bary_add_smul v a Z eD ε, mem_faces.mp hza, zero_add]
  have hzd' : bary v d Z' = 0 := by
    dsimp only [Z']
    rw [bary_add_smul_eq_of_inner_zero v d hgd ε]
    exact mem_faces.mp cfg.zd
  have hZinside : Inside v Z' := by
    intro i
    rcases four_label_cases cfg.four i with rfl | rfl | rfl | rfl
    · rw [hza']
      exact (mul_pos hεpos hga).le
    · exact hbε.le
    · exact hcε.le
    · rw [hzd']
  refine ⟨cfg.inside_X, cfg.inside_Y, hZinside,
    ⟨a, b, cfg.active, cfg.xa, cfg.xb⟩, ?_⟩
  intro i
  rcases four_label_cases cfg.four i with rfl | rfl | rfl | rfl
  · exact Or.inl cfg.xa
  · exact Or.inl cfg.xb
  · exact Or.inr (Or.inl cfg.yc)
  · exact Or.inr (Or.inr (mem_faces.mpr hzd'))

/-- At the third corner on `bc`, nonnegativity of the transverse push derivative
forces a right opening at `ad`. -/
theorem right_hinge_ad (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) : dihedral v a d = Real.pi / 2 := by
  let u := v c - v b
  let rA' := sectionPoint (v b) (v c) (v d)
  let rD := sectionPoint (v b) (v c) (v a)
  let eA' := normalize rA'
  let eD := normalize rD
  let pX := normalize (X - Z)
  let pY := normalize (Y - Z)
  let sX := bary v d X * ‖rA'‖ / ‖X - Z‖
  let sY := bary v d Y * ‖rA'‖ / ‖Y - Z‖
  let s := (sX + sY) / 2
  have hstat : ⟪u, pX⟫ + ⟪u, pY⟫ = 0 := by
    have h0 := cfg.stationarity_edge_Z hza
    have hx : normalize (Z - X) = - normalize (X - Z) := by
      rw [show Z - X = -(X - Z) by abel, normalize_neg]
    have hy : normalize (Z - Y) = - normalize (Y - Z) := by
      rw [show Z - Y = -(Y - Z) by abel, normalize_neg]
    rw [hx, hy, inner_neg_right, inner_neg_right] at h0
    dsimp only [pX, pY]
    linarith
  have hTpX : transverse u pX = (bary v d X / ‖X - Z‖) • rA' := by
    dsimp only [pX, rA']
    rw [NormedSpace.normalize, map_smul, cfg.transverse_XZ_eq hza, smul_smul]
    congr 1
    rw [div_eq_mul_inv, mul_comm]
  have hTpY : transverse u pY = (bary v d Y / ‖Y - Z‖) • rA' := by
    dsimp only [pY, rA']
    rw [NormedSpace.normalize, map_smul, cfg.transverse_YZ_eq hza, smul_smul]
    congr 1
    rw [div_eq_mul_inv, mul_comm]
  have hrDu : ⟪u, rD⟫ = 0 := by
    dsimp only [rD, u]
    exact inner_transverse (v c - v b) (v a - v b)
  have hueD : ⟪u, eD⟫ = 0 := by
    dsimp only [eD]
    rw [inner_normalize_right, hrDu, zero_div]
  have hueD' : ⟪eD, u⟫ = 0 := by
    rw [real_inner_comm]
    exact hueD
  have hinner_eD (z : Point) : ⟪eD, z⟫ = ⟪eD, transverse u z⟫ := by
    rw [transverse_apply, inner_sub_right, real_inner_smul_right,
      hueD', mul_zero, sub_zero]
  have hdot_pX : ⟪eD, pX⟫ = sX * ⟪eD, eA'⟫ := by
    rw [hinner_eD, hTpX, real_inner_smul_right]
    have hrAe : rA' = ‖rA'‖ • eA' := by
      dsimp only [eA']
      exact (norm_smul_normalize rA').symm
    rw [hrAe, real_inner_smul_right, ← mul_assoc]
    congr 1
    dsimp only [sX]
    field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr cfg.X_ne_Z)]
  have hdot_pY : ⟪eD, pY⟫ = sY * ⟪eD, eA'⟫ := by
    rw [hinner_eD, hTpY, real_inner_smul_right]
    have hrAe : rA' = ‖rA'‖ • eA' := by
      dsimp only [eA']
      exact (norm_smul_normalize rA').symm
    rw [hrAe, real_inner_smul_right, ← mul_assoc]
    congr 1
    dsimp only [sY]
    field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr cfg.Y_ne_Z)]
  have heD_norm : ‖eD‖ = 1 := norm_normalize cfg.rayD_ne_zero
  have heA_norm : ‖eA'‖ = 1 := norm_normalize cfg.rayAd_ne_zero
  have hcos : ⟪eD, eA'⟫ = Real.cos (dihedral v a d) := by
    rw [inner_eq_cos_angle_of_norm_eq_one heD_norm heA_norm]
    congr 1
    dsimp only [eD, eA', rD, rA']
    simpa using cfg.angle_rayD_rayAd
  have hsX : 0 < sX := by
    dsimp only [sX]
    exact div_pos (mul_pos cfg.xd_pos (norm_pos_iff.mpr cfg.rayAd_ne_zero))
      (norm_pos_iff.mpr (sub_ne_zero.mpr cfg.X_ne_Z))
  have hsY : 0 < sY := by
    dsimp only [sY]
    exact div_pos (mul_pos cfg.yd_pos (norm_pos_iff.mpr cfg.rayAd_ne_zero))
      (norm_pos_iff.mpr (sub_ne_zero.mpr cfg.Y_ne_Z))
  have hs : 0 < s := by
    dsimp only [s]
    linarith
  have hder_eq : (⟪eD, Z - Y⟫ / ‖Z - Y‖ + ⟪eD, Z - X⟫ / ‖Z - X‖) =
      -s * (Real.cos (dihedral v a d) + Real.cos (dihedral v a d - 0)) := by
    rw [sub_zero]
    have hzy : normalize (Z - Y) = -pY := by
      dsimp only [pY]
      rw [show Z - Y = -(Y - Z) by abel, normalize_neg]
    have hzx : normalize (Z - X) = -pX := by
      dsimp only [pX]
      rw [show Z - X = -(X - Z) by abel, normalize_neg]
    rw [← inner_normalize_right eD (Z - Y), ← inner_normalize_right eD (Z - X),
      hzy, hzx, inner_neg_right, inner_neg_right, hdot_pY, hdot_pX, ← hcos]
    dsimp only [s]
    ring
  have hge : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (fun ε : ℝ => trianglePerimeter (X, Y, Z + ε • eD)) 0 ≤
      (fun ε : ℝ => trianglePerimeter (X, Y, Z + ε • eD)) ε := by
    filter_upwards [cfg.eventually_feasible_push_Z hza] with ε hε
    have hmin := cfg.minimal.2 (X, Y, Z + ε • eD) (feasibleTriangle_cycleFeasible hε)
    simpa using hmin
  have hder := hasDerivAt_perimeter_move_Z (X := X) (Y := Y) (Z := Z) (u := eD)
    cfg.Y_ne_Z.symm cfg.X_ne_Z.symm
  rw [hder_eq] at hder
  have hnonneg := nonneg_deriv_of_eventually_ge_nhdsGT hder hge
  exact (transverse_push_right_and_zero hs cfg.dihedral_ad_pos
    (cfg.dihedral_ad_le_half_pi hza) (le_refl (0 : ℝ))
    (le_of_lt cfg.dihedral_ad_pos) hnonneg).1

/-- A point in the solid whose face set has size at most two and contains two
distinct faces is determined by those two face equalities. -/
private theorem openEdge_inside_and_other_faces {v : Face → Point} (hv : AffineIndependent ℝ v)
    {p q : Face} {x : Point} (hpq : p ≠ q) (hx : x ∈ openSegment ℝ (v p) (v q)) :
    Inside v x ∧ ∀ f : Face, f ≠ p → f ≠ q → f ∈ faces v x := by
  obtain ⟨r, s, hr, hs, hrs, hxeq⟩ := hx
  have hbary (f : Face) : bary v f x =
      r * (if f = p then 1 else 0) + s * (if f = q then 1 else 0) := by
    have h := bary_affine_comb v f hrs (v p) (v q)
    rw [hxeq] at h
    rw [h, bary_vertex v hv, bary_vertex v hv]
  constructor
  · intro f
    rw [hbary f]
    by_cases hfp : f = p
    · subst f
      simp [hpq]
      exact hr.le
    · by_cases hfq : f = q
      · subst f
        simp [hfp]
        exact hs.le
      · simp [hfp, hfq]
  · intro f hfp hfq
    rw [mem_faces, hbary f]
    simp [hfp, hfq]

/-- A vector tangent to both faces at a point of an open edge is parallel to
that edge. -/
private theorem tangent_edge_of_openSegment {v : Face → Point} (hv : AffineIndependent ℝ v)
    {p q : Face} (_hpq : p ≠ q) {x w : Point}
    (hx : x ∈ openSegment ℝ (v p) (v q))
    (hw : ∀ f ∈ faces v x, ⟪grad v f, w⟫ = 0) :
    ∃ s : ℝ, w = s • (v q - v p) := by
  let u := v p + w
  let c : Face → ℝ := fun f => bary v f u
  have hother := (openEdge_inside_and_other_faces hv _hpq hx).2
  have hz (f : Face) (hf : f ∉ ({p, q} : Finset Face)) : c f = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
    have hmem : f ∈ faces v x := hother f hf.1 hf.2
    have h := bary_sub v f (v p + w) (v p)
    rw [add_sub_cancel_left, hw f hmem, bary_vertex v hv, if_neg hf.1, sub_zero] at h
    exact h
  have hs : c p + c q = 1 := by
    calc
      _ = ∑ f ∈ ({p, q} : Finset Face), c f := (Finset.sum_pair _hpq).symm
      _ = ∑ f, c f := Finset.sum_subset (Finset.subset_univ _) fun f _ hf => hz f hf
      _ = 1 := bary_sum v u
  have he : c p • v p + c q • v q = v p + w := by
    calc
      _ = ∑ f ∈ ({p, q} : Finset Face), c f • v f := (Finset.sum_pair _hpq).symm
      _ = ∑ f, c f • v f := Finset.sum_subset (Finset.subset_univ _) fun f _ hf => by
        rw [hz f hf, zero_smul]
      _ = u := by
        have h := bary_reconstruct hv u
        rw [Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum v u)] at h
        exact h
  rw [show c p = 1 - c q from eq_sub_of_add_eq hs, sub_smul, one_smul] at he
  refine ⟨c q, add_left_cancel (a := v p) ?_⟩
  rw [← he, smul_sub]
  abel

/-- A marked cyclic triangle has three orderings. -/
private theorem three_rotation {x y z u r : Point} {l : List Point}
    (hr : [x, y, z].IsRotated (u :: r :: l)) :
    (u = x ∧ r = y ∧ l = [z]) ∨ (u = y ∧ r = z ∧ l = [x]) ∨
      (u = z ∧ r = x ∧ l = [y]) := by
  obtain ⟨n, he⟩ := hr
  rw [← List.rotate_mod] at he
  have hlt : n % [x, y, z].length < 3 := Nat.mod_lt _ (by simp)
  have hc : n % [x, y, z].length = 0 ∨ n % [x, y, z].length = 1 ∨
      n % [x, y, z].length = 2 := by omega
  rcases hc with h | h | h
  · rw [h, List.rotate_zero] at he
    exact Or.inl (by simpa only [List.cons.injEq] using he.symm)
  · have he' : [x, y, z].rotate 1 = [y, z, x] := by simp
    rw [h, he'] at he
    exact Or.inr (Or.inl (by simpa only [List.cons.injEq] using he.symm))
  · have he' : [x, y, z].rotate 2 = [z, x, y] := by
      rw [show 2 = 1 + 1 from rfl, ← List.rotate_rotate]
      simp
    rw [h, he'] at he
    exact Or.inr (Or.inr (by simpa only [List.cons.injEq] using he.symm))

/-- A two-element face set is not a singleton. -/
private theorem pair_ne_singleton {p q i : Face} (hpq : p ≠ q) :
    ({p, q} : Finset Face) ≠ {i} := by
  intro h
  have hp : p ∈ ({i} : Finset Face) := by rw [← h]; simp
  have hq : q ∈ ({i} : Finset Face) := by rw [← h]; simp
  simp only [Finset.mem_singleton] at hp hq
  exact hpq (hp.trans hq.symm)

/-- The planar hinge contact triangle is a closed generalized billiard. -/
theorem planar_hinge_closedBrokenRay (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hza : a ∈ faces v Z) : ClosedBrokenRay v [X, Y, Z] := by
  have hxpos := cfg.x_openSegment
  have hypos := cfg.y_openSegment
  have hzpos := cfg.z_openSegment hza
  have hfx := cfg.faces_X
  have hfy := cfg.faces_Y
  have hfz := cfg.faces_Z_of_mem_a hza
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cfg.inside_X
    · exact cfg.inside_Y
    · exact cfg.inside_Z
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨a, by rw [hfx]; simp⟩
    · exact ⟨a, by rw [hfy]; simp⟩
    · exact ⟨a, by rw [hfz]; simp⟩
  · intro x y l hr
    rcases three_rotation hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · exact cfg.X_ne_Y
    · exact cfg.Y_ne_Z
    · exact cfg.X_ne_Z.symm
  · intro x y l hr f hf
    rcases three_rotation hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · rw [hfx] at hf
      exact (pair_ne_singleton cfg.four.ab hf).elim
    · rw [hfy] at hf
      exact (pair_ne_singleton cfg.four.ac hf).elim
    · rw [hfz] at hf
      exact (pair_ne_singleton cfg.four.ad hf).elim
  · intro x y l hr w hw
    rcases three_rotation hr with ⟨hx, hy, hl⟩ | ⟨hx, hy, hl⟩ | ⟨hx, hy, hl⟩
    · subst x
      subst y
      subst l
      have hlast : (Y :: [Z]).getLast (by simp) = Z := by simp
      rw [hlast]
      obtain ⟨t, rfl⟩ := tangent_edge_of_openSegment cfg.hv cfg.four.cd hxpos hw
      simp only [unitFlight]
      rw [show Y - X = -(X - Y) by abel, normalize_neg, inner_neg_right]
      simp only [real_inner_smul_left]
      have hrel : ⟪v d - v c, normalize (X - Z)⟫ =
          -⟪v d - v c, normalize (X - Y)⟫ := by
        linarith [cfg.stationarity_edge_X]
      rw [hrel]
      ring
    · subst x
      subst y
      subst l
      have hlast : (Z :: [X]).getLast (by simp) = X := by simp
      rw [hlast]
      obtain ⟨t, rfl⟩ := tangent_edge_of_openSegment cfg.hv cfg.four.bd hypos hw
      simp only [unitFlight]
      simp only [real_inner_smul_left]
      have hrel : ⟪v d - v b, normalize (Y - X)⟫ =
          ⟪v d - v b, normalize (Z - Y)⟫ := by
        have h := cfg.stationarity_edge_Y
        rw [show Y - Z = -(Z - Y) by abel, normalize_neg, inner_neg_right] at h
        linarith
      rw [hrel]
    · subst x
      subst y
      subst l
      have hlast : (X :: [Y]).getLast (by simp) = Y := by simp
      rw [hlast]
      obtain ⟨t, rfl⟩ := tangent_edge_of_openSegment cfg.hv cfg.four.bc hzpos hw
      simp only [unitFlight]
      rw [show X - Z = -(Z - X) by abel, normalize_neg, inner_neg_right]
      simp only [real_inner_smul_left]
      have hrel : ⟪v c - v b, normalize (Z - Y)⟫ =
          -⟪v c - v b, normalize (Z - X)⟫ := by
        linarith [cfg.stationarity_edge_Z hza]
      rw [hrel]
      ring

/-- The complete planar hinge certificate. -/
structure PlanarHingeCertificate (v : Face → Point) (a b c d : Face) (X Y Z : Point) : Prop where
  /-- The tetrahedron is nondegenerate. -/
  hv : AffineIndependent ℝ v
  /-- The four labels are distinct. -/
  four : Four a b c d
  /-- The first corner carries the unique active edge `ab`. -/
  active : ActiveEdge v a b
  /-- The first corner is an active contact. -/
  active_X : ActiveContact v X
  /-- The face incidences of the first corner. -/
  faces_X : faces v X = {a, b}
  /-- The face incidences of the second corner. -/
  faces_Y : faces v Y = {a, c}
  /-- The face incidences of the third corner. -/
  faces_Z : faces v Z = {a, d}
  /-- The first corner is open on `cd`. -/
  x_open : X ∈ openSegment ℝ (v c) (v d)
  /-- The second corner is open on `bd`. -/
  y_open : Y ∈ openSegment ℝ (v b) (v d)
  /-- The third corner is open on `bc`. -/
  z_open : Z ∈ openSegment ℝ (v b) (v c)
  /-- All three contacts lie in the face `a`. -/
  planar : a ∈ faces v X ∧ a ∈ faces v Y ∧ a ∈ faces v Z
  /-- The opening at `ac` is a right image angle. -/
  right_ac : dihedral v a c = Real.pi / 2
  /-- The opening at `ad` is a right image angle. -/
  right_ad : dihedral v a d = Real.pi / 2
  /-- The opening at `ac` is an image angle. -/
  image_ac : ImageAngle (dihedral v a c)
  /-- The opening at `ad` is an image angle. -/
  image_ad : ImageAngle (dihedral v a d)
  /-- The contact triangle is a closed generalized billiard. -/
  billiard : ClosedBrokenRay v [X, Y, Z]

/-- Every planar hinge configuration yields the full planar certificate. -/
theorem planar_hinge_certificate (cfg : PlanarHingeConfig v a b c d X Y Z) :
    PlanarHingeCertificate v a b c d X Y Z := by
  have hright := cfg.right_hinge_ac_and_zero_azimuth
  have hza := cfg.z_mem_face_a_of_azimuth_zero hright.2
  refine
    ⟨cfg.hv, cfg.four, cfg.active, ⟨a, b, cfg.active, cfg.xa, cfg.xb⟩,
      cfg.faces_X, cfg.faces_Y, cfg.faces_Z_of_mem_a hza,
      cfg.x_openSegment, cfg.y_openSegment, cfg.z_openSegment hza,
      ⟨cfg.xa, cfg.ya, hza⟩, hright.1, cfg.right_hinge_ad hza,
      cfg.imageAngle_ac, cfg.imageAngle_ad hza,
      cfg.planar_hinge_closedBrokenRay hza⟩

end PlanarHingeConfig

end HearingTetrahedra.FirstActive
