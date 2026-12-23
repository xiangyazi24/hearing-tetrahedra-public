import HearingTetrahedra.FirstActive.TwoMirrorGeometry
import HearingTetrahedra.FirstActive.OppositeEdge
import HearingTetrahedra.FirstActive.Diffraction
import HearingTetrahedra.WedgeBounds.FaceSection
import HearingTetrahedra.FourFacePaths.Billiards
import Mathlib.Tactic.Module

/-!
# Planar hinges

A noncollinear minimizing triangle below vertex time has an active open corner `X` on the edge
`ab` and a second open corner `Y` on `ac`; the opposite-edge exclusion removes the edge `cd`.
First variation along the open edge at `Y` balances the axial components of the two outgoing
unit rays.  Since the transverse components have equal positive length, pushing `Y` into the
face `c` gives the derivative `-s (cos θ + cos (θ - φ))`.  Nonnegativity forces the opening `θ`
at `ac` to be a right angle and the azimuth `φ` to vanish, so the third corner `Z` lies on `ad`.
Repeating the argument gives a second right hinge.  The three contacts then form a planar
generalized billiard in the face `a`.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram WedgeBounds
open scoped RealInnerProductSpace Topology
open Filter InnerProductGeometry NormedSpace

/-- A ray in the normal section at the edge through vertices `i,k`, pointing
toward vertex `t`. -/
def normalRay (v : Face → Point) (i k t : Face) : Point :=
  sectionPoint (v i) (v k) (v t)

/-- The transverse speed of the second corner at the opening `ac`. -/
def hingeSpeed (v : Face → Point) (b c d : Face) (X Y : Point) : ℝ :=
  bary v c X * ‖normalRay v b d c‖ / ‖X - Y‖

/-- The azimuth of the outgoing leg at the second corner, measured from the
face `a` in the normal section at `bd`. -/
def hingeAzimuth (v : Face → Point) (b c d : Face) (Y Z : Point) : ℝ :=
  angle (normalize (normalRay v b d c))
    (normalize (transverse (v d - v b) (Z - Y)))

/-- Opposite axial components of two unit vectors give equal transverse speeds. -/
theorem transverse_norm_eq_of_axial_sum_zero {u p q : Point}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : ⟪u, p⟫ + ⟪u, q⟫ = 0) :
    ‖transverse u p‖ = ‖transverse u q‖ := by
  by_cases hu : u = 0
  · subst u
    simp [transverse_apply, hp, hq]
  have hinner : ⟪u, p⟫ ^ 2 = ⟪u, q⟫ ^ 2 := by
    have hqneg : ⟪u, q⟫ = -⟪u, p⟫ := by linarith
    rw [hqneg, neg_sq]
  have hp2 : ‖transverse u p‖ ^ 2 * ‖u‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, p⟫ ^ 2 := by
    have hg := transverse_gram u p
    rw [hp, one_pow, mul_one] at hg
    exact hg
  have hq2 : ‖transverse u q‖ ^ 2 * ‖u‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, q⟫ ^ 2 := by
    have hg := transverse_gram u q
    rw [hq, one_pow, mul_one] at hg
    exact hg
  have hsq : ‖transverse u p‖ ^ 2 = ‖transverse u q‖ ^ 2 := by
    have hmul : ‖transverse u p‖ ^ 2 * ‖u‖ ^ 2 = ‖transverse u q‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [hp2, hq2, hinner]
    exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)) hmul
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A nonnegative right derivative of a function that stays above its value at
zero for small positive parameters is nonnegative. -/
theorem nonneg_deriv_of_eventually_ge_nhdsGT {f : ℝ → ℝ} {d : ℝ}
    (hder : HasDerivAt f d 0)
    (hge : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), f 0 ≤ f ε) : 0 ≤ d := by
  by_contra hneg
  have hd : d < 0 := lt_of_not_ge hneg
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε⁻¹ • (f (0 + ε) - f 0) < 0 :=
    hder.tendsto_slope_zero_right.eventually (Iio_mem_nhds hd)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      f 0 ≤ f ε ∧ ε⁻¹ • (f (0 + ε) - f 0) < 0 ∧ 0 < ε :=
    hge.and (hev.and self_mem_nhdsWithin)
  obtain ⟨ε, hgeε, hevε, hpos⟩ := hall.exists
  have hdiff : 0 ≤ f (0 + ε) - f 0 := by
    simpa using sub_nonneg.mpr hgeε
  have hinv : 0 < ε⁻¹ := inv_pos.mpr hpos
  have hprod : 0 ≤ ε⁻¹ • (f (0 + ε) - f 0) := by
    rw [smul_eq_mul]
    exact mul_nonneg hinv.le hdiff
  exact (not_lt_of_ge hprod hevε)

/-- A point in the solid whose face set has size at most two and contains two
distinct faces has exactly those two faces. -/
theorem faces_eq_pair_of_card_le_two {v : Face → Point} {i k : Face} {P : Point}
    (hik : i ≠ k) (hcard : (faces v P).card ≤ 2)
    (hi : i ∈ faces v P) (hk : k ∈ faces v P) :
    faces v P = {i, k} := by
  have hsub : ({i, k} : Finset Face) ⊆ faces v P := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact hi
    · exact hk
  have hpair : ({i, k} : Finset Face).card = 2 := Finset.card_pair hik
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hpair]; exact hcard)).symm

/-- A nonnegative barycentric coordinate that does not vanish is positive. -/
theorem bary_pos_of_not_mem_faces {v : Face → Point} {P : Point} {i : Face}
    (hP : Inside v P) (hi : i ∉ faces v P) : 0 < bary v i P :=
  lt_of_le_of_ne (hP i) (fun hzero => hi (mem_faces.mpr hzero.symm))

/-- The first-variation data at the second corner. -/
structure PlanarHingeConfig (v : Face → Point) (a b c d : Face) (X Y Z : Point) : Prop where
  /-- The tetrahedron is nondegenerate. -/
  hv : AffineIndependent ℝ v
  /-- The four labels are distinct. -/
  four : Four a b c d
  /-- The first corner lies on the active edge `ab`. -/
  active : ActiveEdge v a b
  /-- The first corner is incident to face `a`. -/
  xa : a ∈ faces v X
  /-- The first corner is incident to face `b`. -/
  xb : b ∈ faces v X
  /-- The second corner is incident to face `a`. -/
  ya : a ∈ faces v Y
  /-- The second corner is incident to face `c`. -/
  yc : c ∈ faces v Y
  /-- The cycle perimeter is least among admissible cycles. -/
  minimal : CycleMinimizer v (X, Y, Z)
  /-- The triangle is nondegenerate. -/
  nondegenerate : Nondegenerate (X, Y, Z)
  /-- No corner is a vertex. -/
  noVertex : ∀ i : Fin 3, (faces v (corner (X, Y, Z) i)).card ≤ 2

namespace PlanarHingeConfig

variable {v : Face → Point} {a b c d : Face} {X Y Z : Point}

/-- The first two corners are distinct. -/
theorem X_ne_Y (cfg : PlanarHingeConfig v a b c d X Y Z) : X ≠ Y :=
  cfg.nondegenerate.1 0 1 (by decide)

/-- The first and third corners are distinct. -/
theorem X_ne_Z (cfg : PlanarHingeConfig v a b c d X Y Z) : X ≠ Z :=
  cfg.nondegenerate.1 0 2 (by decide)

/-- The second and third corners are distinct. -/
theorem Y_ne_Z (cfg : PlanarHingeConfig v a b c d X Y Z) : Y ≠ Z :=
  cfg.nondegenerate.1 1 2 (by decide)

/-- The first corner lies in the closed solid. -/
theorem inside_X (cfg : PlanarHingeConfig v a b c d X Y Z) : Inside v X := by
  simpa [corner] using cfg.minimal.1.1 0

/-- The second corner lies in the closed solid. -/
theorem inside_Y (cfg : PlanarHingeConfig v a b c d X Y Z) : Inside v Y := by
  simpa [corner] using cfg.minimal.1.1 1

/-- The third corner lies in the closed solid. -/
theorem inside_Z (cfg : PlanarHingeConfig v a b c d X Y Z) : Inside v Z := by
  simpa [corner] using cfg.minimal.1.1 2

/-- The face incidences of the first corner. -/
theorem faces_X (cfg : PlanarHingeConfig v a b c d X Y Z) : faces v X = {a, b} := by
  exact faces_eq_pair_of_card_le_two cfg.four.ab (cfg.noVertex 0) cfg.xa cfg.xb

/-- The face incidences of the second corner. -/
theorem faces_Y (cfg : PlanarHingeConfig v a b c d X Y Z) : faces v Y = {a, c} := by
  exact faces_eq_pair_of_card_le_two cfg.four.ac (cfg.noVertex 1) cfg.ya cfg.yc

/-- The third corner is incident to face `d`, by all-face coverage. -/
theorem zd (cfg : PlanarHingeConfig v a b c d X Y Z) : d ∈ faces v Z := by
  obtain ⟨r, hr⟩ := cfg.minimal.1.2.1 d
  fin_cases r
  · change d ∈ faces v X at hr
    rw [cfg.faces_X] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h | h
    · exact (cfg.four.ad h.symm).elim
    · exact (cfg.four.bd h.symm).elim
  · change d ∈ faces v Y at hr
    rw [cfg.faces_Y] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h | h
    · exact (cfg.four.ad h.symm).elim
    · exact (cfg.four.cd h.symm).elim
  · change d ∈ faces v Z at hr
    exact hr

/-- The two complementary coordinates at the first corner are positive. -/
theorem xc_pos (cfg : PlanarHingeConfig v a b c d X Y Z) : 0 < bary v c X := by
  apply bary_pos_of_not_mem_faces cfg.inside_X
  rw [cfg.faces_X]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h => cfg.four.ac h.symm, fun h => cfg.four.bc h.symm⟩

/-- The two complementary coordinates at the first corner are positive. -/
theorem xd_pos (cfg : PlanarHingeConfig v a b c d X Y Z) : 0 < bary v d X := by
  apply bary_pos_of_not_mem_faces cfg.inside_X
  rw [cfg.faces_X]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h => cfg.four.ad h.symm, fun h => cfg.four.bd h.symm⟩

/-- The two complementary coordinates at the second corner are positive. -/
theorem yb_pos (cfg : PlanarHingeConfig v a b c d X Y Z) : 0 < bary v b Y := by
  apply bary_pos_of_not_mem_faces cfg.inside_Y
  rw [cfg.faces_Y]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h => cfg.four.ab h.symm, fun h => cfg.four.bc h⟩

/-- The two complementary coordinates at the second corner are positive. -/
theorem yd_pos (cfg : PlanarHingeConfig v a b c d X Y Z) : 0 < bary v d Y := by
  apply bary_pos_of_not_mem_faces cfg.inside_Y
  rw [cfg.faces_Y]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h => cfg.four.ad h.symm, fun h => cfg.four.cd h.symm⟩

/-- The sum of the two complementary coordinates at the first corner is one. -/
theorem xc_add_xd (cfg : PlanarHingeConfig v a b c d X Y Z) :
    bary v c X + bary v d X = 1 := by
  have hs := bary_sum v X
  rw [sum_four_eq cfg.four (fun i => bary v i X),
    mem_faces.mp cfg.xa, mem_faces.mp cfg.xb] at hs
  linarith

/-- The sum of the two complementary coordinates at the second corner is one. -/
theorem yb_add_yd (cfg : PlanarHingeConfig v a b c d X Y Z) :
    bary v b Y + bary v d Y = 1 := by
  have hs := bary_sum v Y
  rw [sum_four_eq cfg.four (fun i => bary v i Y),
    mem_faces.mp cfg.ya, mem_faces.mp cfg.yc] at hs
  linarith

/-- The first corner is the open point of the edge `cd`. -/
theorem x_openSegment (cfg : PlanarHingeConfig v a b c d X Y Z) :
    X ∈ openSegment ℝ (v c) (v d) := by
  have hdec := point_eq_two_vertices cfg.hv cfg.four cfg.xa cfg.xb
  exact ⟨bary v c X, bary v d X, cfg.xc_pos, cfg.xd_pos, cfg.xc_add_xd, hdec.symm⟩

/-- The second corner is the open point of the edge `bd`. -/
theorem y_openSegment (cfg : PlanarHingeConfig v a b c d X Y Z) :
    Y ∈ openSegment ℝ (v b) (v d) := by
  have f : Four a c b d :=
    ⟨cfg.four.ac, cfg.four.ab, cfg.four.ad, cfg.four.bc.symm, cfg.four.cd, cfg.four.bd⟩
  have hdec := point_eq_two_vertices cfg.hv f cfg.ya cfg.yc
  have hsum : bary v b Y + bary v d Y = 1 := cfg.yb_add_yd
  exact ⟨bary v b Y, bary v d Y, cfg.yb_pos, cfg.yd_pos, hsum, hdec.symm⟩

/-- The cycle minimizer is feasible as a marked triangle with active corner `X`. -/
theorem feasible (cfg : PlanarHingeConfig v a b c d X Y Z) :
    FeasibleTriangle v (X, Y, Z) := by
  refine ⟨cfg.inside_X, cfg.inside_Y, cfg.inside_Z,
    ⟨a, b, cfg.active, cfg.xa, cfg.xb⟩, ?_⟩
  intro i
  rcases four_label_cases cfg.four i with rfl | rfl | rfl | rfl
  · exact Or.inl cfg.xa
  · exact Or.inl cfg.xb
  · exact Or.inr (Or.inl cfg.yc)
  · exact Or.inr (Or.inr cfg.zd)

/-- The derivative of the perimeter under a translation of the second corner along
the open edge `bd` vanishes. -/
theorem stationarity_edge_Y (cfg : PlanarHingeConfig v a b c d X Y Z) :
    ⟪v d - v b, normalize (Y - X)⟫ + ⟪v d - v b, normalize (Y - Z)⟫ = 0 := by
  let u := v d - v b
  have hga : ⟪grad v a, u⟫ = 0 :=
    grad_inner_vertex_sub cfg.hv cfg.four.ad cfg.four.ab
  have hgc : ⟪grad v c, u⟫ = 0 :=
    grad_inner_vertex_sub cfg.hv cfg.four.cd cfg.four.bc.symm
  have hb := eventually_bary_pos (v := v) (x := Y) (u := u) b cfg.yb_pos
  have hd := eventually_bary_pos (v := v) (x := Y) (u := u) d cfg.yd_pos
  have hfeas : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      FeasibleTriangle v (X, Y + ε • u, Z) := by
    filter_upwards [hb, hd] with ε hbε hdε
    have hya : a ∈ faces v (Y + ε • u) := by
      rw [mem_faces, bary_add_smul_eq_of_inner_zero v a hga ε]
      exact mem_faces.mp cfg.ya
    have hyc : c ∈ faces v (Y + ε • u) := by
      rw [mem_faces, bary_add_smul_eq_of_inner_zero v c hgc ε]
      exact mem_faces.mp cfg.yc
    have hy : Inside v (Y + ε • u) := by
      intro i
      rcases four_label_cases cfg.four i with rfl | rfl | rfl | rfl
      · rw [mem_faces.mp hya]
      · exact hbε.le
      · rw [mem_faces.mp hyc]
      · exact hdε.le
    refine ⟨cfg.inside_X, hy, cfg.inside_Z,
      ⟨a, b, cfg.active, cfg.xa, cfg.xb⟩, ?_⟩
    intro i
    rcases four_label_cases cfg.four i with rfl | rfl | rfl | rfl
    · exact Or.inl cfg.xa
    · exact Or.inl cfg.xb
    · exact Or.inr (Or.inl hyc)
    · exact Or.inr (Or.inr cfg.zd)
  have hloc : IsLocalMin (fun ε : ℝ => trianglePerimeter (X, Y + ε • u, Z)) 0 := by
    filter_upwards [hfeas] with ε hε
    simpa using cfg.minimal.2 (X, Y + ε • u, Z) (feasibleTriangle_cycleFeasible hε)
  have hder := hasDerivAt_perimeter_move_Y (X := X) (Y := Y) (Z := Z) (u := u)
    cfg.X_ne_Y.symm cfg.Y_ne_Z
  have hzero := hloc.hasDerivAt_eq_zero hder
  rw [← inner_normalize_right u (Y - X), ← inner_normalize_right u (Y - Z)] at hzero
  exact hzero

/-- The derivative of the perimeter under a translation of the first corner along
the active edge `cd` vanishes. -/
theorem stationarity_edge_X (cfg : PlanarHingeConfig v a b c d X Y Z) :
    ⟪v d - v c, normalize (X - Y)⟫ + ⟪v d - v c, normalize (X - Z)⟫ = 0 := by
  let u := v d - v c
  have hga : ⟪grad v a, u⟫ = 0 :=
    grad_inner_vertex_sub cfg.hv cfg.four.ad cfg.four.ac
  have hgb : ⟪grad v b, u⟫ = 0 :=
    grad_inner_vertex_sub cfg.hv cfg.four.bd cfg.four.bc
  have hc := eventually_bary_pos (v := v) (x := X) (u := u) c cfg.xc_pos
  have hd := eventually_bary_pos (v := v) (x := X) (u := u) d cfg.xd_pos
  have hfeas : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      FeasibleTriangle v (X + ε • u, Y, Z) := by
    filter_upwards [hc, hd] with ε hcε hdε
    have hxa : a ∈ faces v (X + ε • u) := by
      rw [mem_faces, bary_add_smul_eq_of_inner_zero v a hga ε]
      exact mem_faces.mp cfg.xa
    have hxb : b ∈ faces v (X + ε • u) := by
      rw [mem_faces, bary_add_smul_eq_of_inner_zero v b hgb ε]
      exact mem_faces.mp cfg.xb
    have hx : Inside v (X + ε • u) := by
      intro i
      rcases four_label_cases cfg.four i with rfl | rfl | rfl | rfl
      · rw [mem_faces.mp hxa]
      · rw [mem_faces.mp hxb]
      · exact hcε.le
      · exact hdε.le
    refine ⟨hx, cfg.inside_Y, cfg.inside_Z,
      ⟨a, b, cfg.active, hxa, hxb⟩, ?_⟩
    intro i
    rcases four_label_cases cfg.four i with rfl | rfl | rfl | rfl
    · exact Or.inl hxa
    · exact Or.inl hxb
    · exact Or.inr (Or.inl cfg.yc)
    · exact Or.inr (Or.inr cfg.zd)
  have hloc : IsLocalMin (fun ε : ℝ => trianglePerimeter (X + ε • u, Y, Z)) 0 := by
    filter_upwards [hfeas] with ε hε
    simpa using cfg.minimal.2 (X + ε • u, Y, Z) (feasibleTriangle_cycleFeasible hε)
  have hder := hasDerivAt_perimeter_move_X (X := X) (Y := Y) (Z := Z) (u := u)
    cfg.X_ne_Y cfg.X_ne_Z
  have hzero := hloc.hasDerivAt_eq_zero hder
  rw [← inner_normalize_right u (X - Y), ← inner_normalize_right u (X - Z)] at hzero
  exact hzero

/-- The second edge `ac` is not active, because `X` already carries the unique
active contact. -/
theorem ac_not_active (cfg : PlanarHingeConfig v a b c d X Y Z) :
    ¬ ActiveEdge v a c := by
  intro hac
  have hactX : ActiveContact v (corner (X, Y, Z) 0) := by
    refine ⟨a, b, cfg.active, ?_, ?_⟩
    · simpa [corner] using cfg.xa
    · simpa [corner] using cfg.xb
  have hactY : ActiveContact v (corner (X, Y, Z) 1) := by
    refine ⟨a, c, hac, ?_, ?_⟩
    · simpa [corner] using cfg.ya
    · simpa [corner] using cfg.yc
  have h01 := at_most_one_active_corner cfg.hv cfg.minimal cfg.nondegenerate hactX hactY
  exact (by decide : (0 : Fin 3) ≠ 1) h01

/-- The opening at the second edge `ac` is an image angle. -/
theorem imageAngle_ac (cfg : PlanarHingeConfig v a b c d X Y Z) :
    ImageAngle (dihedral v a c) := by
  by_contra h
  exact cfg.ac_not_active ⟨cfg.four.ac, h⟩

/-- An image angle at a nondegenerate edge is at most a right angle. -/
theorem dihedral_le_half_pi_of_imageAngle {v : Face → Point} (hv : AffineIndependent ℝ v)
    {i j : Face} (hij : i ≠ j) (himg : ImageAngle (dihedral v i j)) :
    dihedral v i j ≤ Real.pi / 2 := by
  obtain ⟨n, hnpos, hθ⟩ := himg
  have hlt : Real.pi / n < Real.pi := by
    rw [← hθ]
    exact (dihedral_mem_Ioo v hv i j hij).2
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    simp at hlt
  have hn2 : 2 ≤ n := by omega
  rw [hθ]
  have hpi := Real.pi_pos
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  exact div_le_div_of_nonneg_left hpi.le (by norm_num) hn2r

/-- The opening at the second edge `ac` is at most a right angle. -/
theorem dihedral_ac_le_half_pi (cfg : PlanarHingeConfig v a b c d X Y Z) :
    dihedral v a c ≤ Real.pi / 2 :=
  dihedral_le_half_pi_of_imageAngle cfg.hv cfg.four.ac cfg.imageAngle_ac

/-- The opening at `ac` is strictly positive. -/
theorem dihedral_ac_pos (cfg : PlanarHingeConfig v a b c d X Y Z) :
    0 < dihedral v a c :=
  (dihedral_mem_Ioo v cfg.hv a c cfg.four.ac).1

/-- The displacement of the second corner from vertex `b` lies along the edge `bd`. -/
theorem sub_vertex_b_Y (cfg : PlanarHingeConfig v a b c d X Y Z) :
    Y - v b = bary v d Y • (v d - v b) := by
  have f : Four a c b d :=
    ⟨cfg.four.ac, cfg.four.ab, cfg.four.ad, cfg.four.bc.symm, cfg.four.cd, cfg.four.bd⟩
  have hdec := point_eq_two_vertices cfg.hv f cfg.ya cfg.yc
  have hb : bary v b Y = 1 - bary v d Y := by linarith [cfg.yb_add_yd]
  calc
    Y - v b = (bary v b Y • v b + bary v d Y • v d) - v b := by
      conv_lhs => rw [hdec]
    _ = bary v d Y • (v d - v b) := by
      rw [hb]
      module

/-- The displacement of the first corner from vertex `b` lies in the span of the
two edge directions `bc` and `bd`. -/
theorem sub_vertex_b_X (cfg : PlanarHingeConfig v a b c d X Y Z) :
    X - v b = bary v c X • (v c - v b) + bary v d X • (v d - v b) := by
  have hdec := point_eq_two_vertices cfg.hv cfg.four cfg.xa cfg.xb
  calc
    X - v b = (bary v c X • v c + bary v d X • v d) - v b := by
      conv_lhs => rw [hdec]
    _ = (bary v c X • v c + bary v d X • v d) -
          (bary v c X + bary v d X) • v b := by rw [cfg.xc_add_xd, one_smul]
    _ = bary v c X • (v c - v b) + bary v d X • (v d - v b) := by module

/-- The projection of the interior leg `YX` onto the normal section at `bd`
points along the ray toward `c`. -/
theorem transverse_XY_eq (cfg : PlanarHingeConfig v a b c d X Y Z) :
    transverse (v d - v b) (X - Y) =
      bary v c X • sectionPoint (v b) (v d) (v c) := by
  have hYtr : transverse (v d - v b) (Y - v b) = 0 := by
    rw [cfg.sub_vertex_b_Y, map_smul, transverse_self, smul_zero]
  have hXtr : transverse (v d - v b) (X - v b) =
      bary v c X • sectionPoint (v b) (v d) (v c) := by
    rw [cfg.sub_vertex_b_X, map_add, map_smul, map_smul, transverse_self, smul_zero, add_zero]
    rfl
  calc
    transverse (v d - v b) (X - Y) =
        transverse (v d - v b) (X - v b) - transverse (v d - v b) (Y - v b) := by
      rw [show X - Y = (X - v b) - (Y - v b) by abel, map_sub]
    _ = bary v c X • sectionPoint (v b) (v d) (v c) := by
      rw [hXtr, hYtr, sub_zero]

/-- The projection of the outgoing leg `YZ` onto the normal section at `bd`
is a nonnegative combination of the two boundary rays. -/
theorem transverse_ZY_eq (cfg : PlanarHingeConfig v a b c d X Y Z) :
    transverse (v d - v b) (Z - Y) =
      bary v a Z • sectionPoint (v b) (v d) (v a) +
        bary v c Z • sectionPoint (v b) (v d) (v c) := by
  have hYtr : transverse (v d - v b) (Y - v b) = 0 := by
    rw [cfg.sub_vertex_b_Y, map_smul, transverse_self, smul_zero]
  have hZtr : transverse (v d - v b) (Z - v b) =
      bary v a Z • sectionPoint (v b) (v d) (v a) +
        bary v c Z • sectionPoint (v b) (v d) (v c) := by
    have hrec := bary_reconstruct cfg.hv Z
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum v Z)] at hrec
    have hZsub : Z - v b = ∑ i : Face, bary v i Z • (v i - v b) := by
      calc
        Z - v b = (∑ i : Face, bary v i Z • v i) - v b := by rw [hrec]
        _ = (∑ i : Face, bary v i Z • v i) -
              (∑ i : Face, bary v i Z) • v b := by
          rw [bary_sum v Z, one_smul]
        _ = ∑ i : Face, bary v i Z • (v i - v b) := by
          rw [Finset.sum_smul]
          simp only [smul_sub, Finset.sum_sub_distrib]
    calc
      transverse (v d - v b) (Z - v b) =
          transverse (v d - v b) (∑ i : Face, bary v i Z • (v i - v b)) := by rw [hZsub]
      _ = ∑ i : Face, bary v i Z • transverse (v d - v b) (v i - v b) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [map_smul])
      _ = ∑ i : Face, bary v i Z • sectionPoint (v b) (v d) (v i) := rfl
      _ = bary v a Z • sectionPoint (v b) (v d) (v a) +
            bary v c Z • sectionPoint (v b) (v d) (v c) := by
        rw [sum_four_eq cfg.four (fun i => bary v i Z • sectionPoint (v b) (v d) (v i))]
        simp [sectionPoint_left, sectionPoint_right]
  calc
    transverse (v d - v b) (Z - Y) =
        transverse (v d - v b) (Z - v b) - transverse (v d - v b) (Y - v b) := by
      rw [show Z - Y = (Z - v b) - (Y - v b) by abel, map_sub]
    _ = bary v a Z • sectionPoint (v b) (v d) (v a) +
          bary v c Z • sectionPoint (v b) (v d) (v c) := by
      rw [hZtr, hYtr, sub_zero]

/-- The normal-section rays at `bd` are nonzero. -/
theorem rayA_ne_zero (cfg : PlanarHingeConfig v a b c d X Y Z) :
    sectionPoint (v b) (v d) (v c) ≠ 0 := by
  have hreg : RegularSection (v b) (v d) (v c) (v a) :=
    section_regular v cfg.hv b d c a cfg.four.bc cfg.four.ab.symm
      cfg.four.cd.symm cfg.four.ad.symm cfg.four.ac.symm
  exact hreg.1

/-- The normal-section rays at `bd` are nonzero and nonparallel. -/
theorem rayC_ne_zero (cfg : PlanarHingeConfig v a b c d X Y Z) :
    sectionPoint (v b) (v d) (v a) ≠ 0 := by
  have hreg : RegularSection (v b) (v d) (v c) (v a) :=
    section_regular v cfg.hv b d c a cfg.four.bc cfg.four.ab.symm
      cfg.four.cd.symm cfg.four.ad.symm cfg.four.ac.symm
  simpa [zero_smul] using hreg.2 0

/-- The normal-section rays at `bd` are not parallel. -/
theorem rayC_not_smul_rayA (cfg : PlanarHingeConfig v a b c d X Y Z) (t : ℝ) :
    sectionPoint (v b) (v d) (v a) ≠ t • sectionPoint (v b) (v d) (v c) := by
  have hreg : RegularSection (v b) (v d) (v c) (v a) :=
    section_regular v cfg.hv b d c a cfg.four.bc cfg.four.ab.symm
      cfg.four.cd.symm cfg.four.ad.symm cfg.four.ac.symm
  exact hreg.2 t

/-- The normal-section rays at `bd` are not parallel in the other order. -/
theorem rayA_not_smul_rayC (cfg : PlanarHingeConfig v a b c d X Y Z) (t : ℝ) :
    sectionPoint (v b) (v d) (v c) ≠ t • sectionPoint (v b) (v d) (v a) := by
  have hreg : RegularSection (v b) (v d) (v c) (v a) :=
    section_regular v cfg.hv b d c a cfg.four.bc cfg.four.ab.symm
      cfg.four.cd.symm cfg.four.ad.symm cfg.four.ac.symm
  exact hreg.symm.2 t

/-- The angle between the two normal-section rays at `bd` is the opening `ac`. -/
theorem angle_rayC_rayA (cfg : PlanarHingeConfig v a b c d X Y Z) :
    angle (sectionPoint (v b) (v d) (v a)) (sectionPoint (v b) (v d) (v c)) =
      dihedral v a c := by
  have h := edgeOpening_eq_dihedral v cfg.hv b d a c cfg.four.bd cfg.four.ab.symm
    cfg.four.bc cfg.four.ad.symm cfg.four.cd.symm cfg.four.ac
  simpa [edgeOpening, sectionPoint] using h

/-- The barycentric gradient of face `a` pairs with the `c`-ray to one. -/
theorem grad_inner_rayC (cfg : PlanarHingeConfig v a b c d X Y Z) :
    ⟪grad v a, sectionPoint (v b) (v d) (v a)⟫ = 1 := by
  let u := v d - v b
  let rC := sectionPoint (v b) (v d) (v a)
  have hnu : ⟪normal v a, u⟫ = 0 := by
    dsimp only [u]
    rw [normal_inner_sub, if_neg cfg.four.ad, if_neg cfg.four.ab]
    simp
  have hnormal : ⟪normal v a, rC⟫ = signedContent v := by
    dsimp only [rC, sectionPoint]
    rw [transverse_apply, inner_sub_right, real_inner_smul_right, hnu, mul_zero, sub_zero,
      normal_inner_sub, if_pos rfl, if_neg cfg.four.ab]
    simp
  calc
    ⟪grad v a, rC⟫ = ⟪(signedContent v)⁻¹ • normal v a, rC⟫ := by rw [grad]
    _ = (signedContent v)⁻¹ * ⟪normal v a, rC⟫ := real_inner_smul_left _ _ _
    _ = 1 := by rw [hnormal, inv_mul_cancel₀ (signedContent_ne_zero v cfg.hv)]

/-- Pushing into face `c` increases the `a`-coordinate. -/
theorem grad_inner_rayC_normalize_pos (cfg : PlanarHingeConfig v a b c d X Y Z) :
    0 < ⟪grad v a, normalize (sectionPoint (v b) (v d) (v a))⟫ := by
  rw [inner_normalize_right, cfg.grad_inner_rayC]
  have hpos : 0 < ‖sectionPoint (v b) (v d) (v a)‖ :=
    norm_pos_iff.mpr cfg.rayC_ne_zero
  exact div_pos zero_lt_one hpos

/-- Pushing into face `c` keeps the `c`-coordinate equal to zero. -/
theorem grad_inner_rayC_face_c_zero (cfg : PlanarHingeConfig v a b c d X Y Z) :
    ⟪grad v c, normalize (sectionPoint (v b) (v d) (v a))⟫ = 0 := by
  have h1 : ⟪normal v c, v a - v b⟫ = 0 := by
    rw [normal_inner_sub, if_neg cfg.four.ac.symm, if_neg cfg.four.bc.symm]
    simp
  have h2 : ⟪normal v c, v d - v b⟫ = 0 := by
    rw [normal_inner_sub, if_neg cfg.four.cd, if_neg cfg.four.bc.symm]
    simp
  have hnormal : ⟪normal v c, sectionPoint (v b) (v d) (v a)⟫ = 0 := by
    dsimp only [sectionPoint]
    rw [transverse_apply, inner_sub_right, real_inner_smul_right, h2, mul_zero, sub_zero, h1]
  have hgrad : ⟪grad v c, sectionPoint (v b) (v d) (v a)⟫ = 0 := by
    rw [grad, real_inner_smul_left, hnormal, mul_zero]
  rw [inner_normalize_right, hgrad, zero_div]

/-- The projection of the leg `YZ` onto the normal section at `bd` is nonzero. -/
theorem transverse_ZY_ne_zero (cfg : PlanarHingeConfig v a b c d X Y Z) :
    transverse (v d - v b) (Z - Y) ≠ 0 := by
  intro hzero
  rw [cfg.transverse_ZY_eq] at hzero
  let rC := sectionPoint (v b) (v d) (v a)
  let rA := sectionPoint (v b) (v d) (v c)
  have hindep : ∀ α β : ℝ, α • rC + β • rA = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    constructor
    · by_contra hα
      apply cfg.rayC_not_smul_rayA (-(β * α⁻¹))
      have hαne : α ≠ 0 := hα
      calc
        rC = α⁻¹ • (α • rC) := by
          rw [smul_smul, inv_mul_cancel₀ hαne, one_smul]
        _ = α⁻¹ • (-(β • rA)) := by
          rw [eq_neg_of_add_eq_zero_left h]
        _ = (-(β * α⁻¹)) • rA := by
          rw [smul_neg, smul_smul, ← neg_smul, mul_comm]
    · by_contra hβ
      apply cfg.rayA_not_smul_rayC (-(α * β⁻¹))
      have hβne : β ≠ 0 := hβ
      calc
        rA = β⁻¹ • (β • rA) := by
          rw [smul_smul, inv_mul_cancel₀ hβne, one_smul]
        _ = β⁻¹ • (-(α • rC)) := by
          rw [eq_neg_of_add_eq_zero_right h]
        _ = (-(α * β⁻¹)) • rC := by
          rw [smul_neg, smul_smul, ← neg_smul, mul_comm]
  have hab := hindep (bary v a Z) (bary v c Z) hzero
  have haface : a ∈ faces v Z := mem_faces.mpr hab.1
  have hcface : c ∈ faces v Z := mem_faces.mpr hab.2
  have hcard : (faces v Z).card ≤ 2 := by
    simpa [corner] using cfg.noVertex 2
  have hsub : ({a, c, d} : Finset Face) ⊆ faces v Z := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact haface
    · exact hcface
    · exact cfg.zd
  have h3 : ({a, c, d} : Finset Face).card = 3 := by
    rw [Finset.card_insert_of_notMem]
    · rw [Finset.card_pair cfg.four.cd]
    · simp [cfg.four.ac, cfg.four.ad]
  have hle := Finset.card_le_card hsub
  omega

/-- A small positive push of the second corner into face `c` stays admissible. -/
theorem eventually_feasible_push_Y (cfg : PlanarHingeConfig v a b c d X Y Z) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      FeasibleTriangle v (X, Y + ε • normalize (normalRay v b d a), Z) := by
  let eC := normalize (normalRay v b d a)
  have hga : 0 < ⟪grad v a, eC⟫ := cfg.grad_inner_rayC_normalize_pos
  have hgc : ⟪grad v c, eC⟫ = 0 := cfg.grad_inner_rayC_face_c_zero
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < bary v b (Y + ε • eC) :=
    (eventually_bary_pos (v := v) (x := Y) (u := eC) b cfg.yb_pos).filter_mono
      nhdsWithin_le_nhds
  have hd : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < bary v d (Y + ε • eC) :=
    (eventually_bary_pos (v := v) (x := Y) (u := eC) d cfg.yd_pos).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hb, hd, self_mem_nhdsWithin] with ε hbε hdε hεpos
  let Y' := Y + ε • eC
  have hya : bary v a Y' = ε * ⟪grad v a, eC⟫ := by
    dsimp only [Y']
    rw [bary_add_smul v a Y eC ε, mem_faces.mp cfg.ya, zero_add]
  have hyc : bary v c Y' = 0 := by
    dsimp only [Y']
    rw [bary_add_smul_eq_of_inner_zero v c hgc ε]
    exact mem_faces.mp cfg.yc
  have hYinside : Inside v Y' := by
    intro i
    rcases four_label_cases cfg.four i with rfl | rfl | rfl | rfl
    · rw [hya]
      exact (mul_pos hεpos hga).le
    · exact hbε.le
    · rw [hyc]
    · exact hdε.le
  refine ⟨cfg.inside_X, hYinside, cfg.inside_Z,
    ⟨a, b, cfg.active, cfg.xa, cfg.xb⟩, ?_⟩
  intro i
  rcases four_label_cases cfg.four i with rfl | rfl | rfl | rfl
  · exact Or.inl cfg.xa
  · exact Or.inl cfg.xb
  · exact Or.inr (Or.inl (mem_faces.mpr hyc))
  · exact Or.inr (Or.inr cfg.zd)

/-- The perimeter derivative under the transverse push at `Y` is
`-s (cos θ + cos (θ - φ))`, with positive speed `s`, azimuth `φ ∈ [0, θ]`,
and θ the opening at `ac`. -/
theorem push_Y_derivative_formula (cfg : PlanarHingeConfig v a b c d X Y Z) :
    0 < hingeSpeed v b c d X Y ∧
      0 ≤ hingeAzimuth v b c d Y Z ∧
      hingeAzimuth v b c d Y Z ≤ dihedral v a c ∧
      HasDerivAt (fun ε : ℝ =>
        trianglePerimeter (X, Y + ε • normalize (normalRay v b d a), Z))
        (-(hingeSpeed v b c d X Y) *
          (Real.cos (dihedral v a c) +
            Real.cos (dihedral v a c - hingeAzimuth v b c d Y Z))) 0 := by
  let u := v d - v b
  let rA := sectionPoint (v b) (v d) (v c)
  let rC := sectionPoint (v b) (v d) (v a)
  let eA := normalize rA
  let eC := normalize rC
  let w := transverse u (Z - Y)
  let s := bary v c X * ‖rA‖ / ‖X - Y‖
  let φ := angle eA (normalize w)
  let pX := normalize (X - Y)
  let pZ := normalize (Z - Y)
  have hstat : ⟪u, pX⟫ + ⟪u, pZ⟫ = 0 := by
    have h0 := cfg.stationarity_edge_Y
    have hx : normalize (Y - X) = - normalize (X - Y) := by
      rw [show Y - X = -(X - Y) by abel, normalize_neg]
    have hz : normalize (Y - Z) = - normalize (Z - Y) := by
      rw [show Y - Z = -(Z - Y) by abel, normalize_neg]
    rw [hx, hz, inner_neg_right, inner_neg_right] at h0
    dsimp only [pX, pZ]
    linarith
  have hspeed : ‖transverse u pX‖ = ‖transverse u pZ‖ :=
    transverse_norm_eq_of_axial_sum_zero
      (u := u) (p := pX) (q := pZ)
      (by dsimp only [pX]; exact norm_normalize (sub_ne_zero.mpr cfg.X_ne_Y))
      (by dsimp only [pZ]; exact norm_normalize (sub_ne_zero.mpr cfg.Y_ne_Z.symm))
      hstat
  have hTpX : transverse u pX = (bary v c X / ‖X - Y‖) • rA := by
    dsimp only [pX, rA]
    rw [NormedSpace.normalize, map_smul, cfg.transverse_XY_eq, smul_smul]
    congr 1
    rw [div_eq_mul_inv, mul_comm]
  have hTpZ : transverse u pZ = ‖Z - Y‖⁻¹ • w := by
    dsimp only [pZ, w]
    rw [NormedSpace.normalize, map_smul, cfg.transverse_ZY_eq]
  have hnormX : ‖transverse u pX‖ = s := by
    rw [hTpX, norm_smul, Real.norm_eq_abs]
    have hcoef : 0 < bary v c X / ‖X - Y‖ :=
      div_pos cfg.xc_pos (norm_pos_iff.mpr (sub_ne_zero.mpr cfg.X_ne_Y))
    rw [abs_of_pos hcoef]
    dsimp only [s]
    rw [div_eq_mul_inv]
    ring
  have hnormZ : ‖transverse u pZ‖ = s := hspeed.symm.trans hnormX
  have hnormZp : ‖transverse u pZ‖ = ‖w‖ / ‖Z - Y‖ := by
    rw [hTpZ, norm_smul, Real.norm_eq_abs]
    have hinv : 0 < ‖Z - Y‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr cfg.Y_ne_Z.symm))
    rw [abs_of_pos hinv, div_eq_mul_inv]
    ring
  have hsw : s = ‖w‖ / ‖Z - Y‖ := hnormZ.symm.trans hnormZp
  have hrCu : ⟪u, rC⟫ = 0 := by
    dsimp only [rC, u]
    exact inner_transverse (v d - v b) (v a - v b)
  have hueC : ⟪u, eC⟫ = 0 := by
    dsimp only [eC]
    rw [inner_normalize_right, hrCu, zero_div]
  have hueC' : ⟪eC, u⟫ = 0 := by
    rw [real_inner_comm]
    exact hueC
  have hinner_eC (z : Point) : ⟪eC, z⟫ = ⟪eC, transverse u z⟫ := by
    rw [transverse_apply, inner_sub_right, real_inner_smul_right,
      hueC', mul_zero, sub_zero]
  have hdot_pX : ⟪eC, pX⟫ = s * ⟪eC, eA⟫ := by
    rw [hinner_eC, hTpX, real_inner_smul_right]
    have hrAe : rA = ‖rA‖ • eA := by
      dsimp only [eA]
      exact (norm_smul_normalize rA).symm
    rw [hrAe, real_inner_smul_right, ← mul_assoc]
    congr 1
    dsimp only [s]
    field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr cfg.X_ne_Y)]
  have hdot_pZ : ⟪eC, pZ⟫ = s * ⟪eC, normalize w⟫ := by
    rw [hinner_eC, hTpZ, real_inner_smul_right]
    have hinner_w : ⟪eC, w⟫ = ‖w‖ * ⟪eC, normalize w⟫ := by
      calc
        ⟪eC, w⟫ = ⟪eC, ‖w‖ • normalize w⟫ := by rw [norm_smul_normalize]
        _ = ‖w‖ * ⟪eC, normalize w⟫ := real_inner_smul_right _ _ _
    rw [hinner_w, ← mul_assoc, hsw, div_eq_mul_inv]
    ring
  have hsplit : angle rC rA = angle rC w + angle w rA := by
    apply angle_eq_angle_add_add_angle_add_of_mem_span cfg.transverse_ZY_ne_zero
    rw [Submodule.mem_span_pair]
    exact ⟨⟨bary v a Z, cfg.inside_Z a⟩, ⟨bary v c Z, cfg.inside_Z c⟩,
      cfg.transverse_ZY_eq.symm⟩
  have hθ_split : dihedral v a c = angle eC (normalize w) + φ := by
    have h1 : angle rC w = angle eC (normalize w) := by
      dsimp only [eC]
      simp
    have h2 : angle w rA = φ := by
      dsimp only [φ, eA]
      rw [angle_comm]
      simp
    rw [show angle rC rA = dihedral v a c from cfg.angle_rayC_rayA, h1, h2] at hsplit
    exact hsplit
  have hφ_le : φ ≤ dihedral v a c := by
    rw [hθ_split]
    exact le_add_of_nonneg_left (angle_nonneg _ _)
  have heC_norm : ‖eC‖ = 1 := norm_normalize cfg.rayC_ne_zero
  have heA_norm : ‖eA‖ = 1 := norm_normalize cfg.rayA_ne_zero
  have hw_norm : ‖normalize w‖ = 1 := norm_normalize cfg.transverse_ZY_ne_zero
  have hcosθ : ⟪eC, eA⟫ = Real.cos (dihedral v a c) := by
    rw [inner_eq_cos_angle_of_norm_eq_one heC_norm heA_norm]
    congr 1
    dsimp only [eC, eA, rC, rA]
    simpa using cfg.angle_rayC_rayA
  have hang : angle eC (normalize w) = dihedral v a c - φ := by
    linarith [hθ_split]
  have hcosφ : ⟪eC, normalize w⟫ = Real.cos (dihedral v a c - φ) := by
    rw [inner_eq_cos_angle_of_norm_eq_one heC_norm hw_norm, hang]
  have hs_pos : 0 < s := by
    dsimp only [s]
    exact div_pos (mul_pos cfg.xc_pos (norm_pos_iff.mpr cfg.rayA_ne_zero))
      (norm_pos_iff.mpr (sub_ne_zero.mpr cfg.X_ne_Y))
  have hφ_nonneg : 0 ≤ φ := angle_nonneg _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hingeSpeed, normalRay, s, rA] using hs_pos
  · simpa [hingeAzimuth, normalRay, φ, eA, w, u, rA] using hφ_nonneg
  · simpa [hingeAzimuth, normalRay, φ, eA, w, u, rA] using hφ_le
  · have hder := hasDerivAt_perimeter_move_Y (X := X) (Y := Y) (Z := Z) (u := eC)
      cfg.X_ne_Y.symm cfg.Y_ne_Z
    have hder_eq : (⟪eC, Y - X⟫ / ‖Y - X‖ + ⟪eC, Y - Z⟫ / ‖Y - Z‖) =
        -s * (Real.cos (dihedral v a c) + Real.cos (dihedral v a c - φ)) := by
      have hyx : normalize (Y - X) = -pX := by
        dsimp only [pX]
        rw [show Y - X = -(X - Y) by abel, normalize_neg]
      have hyz : normalize (Y - Z) = -pZ := by
        dsimp only [pZ]
        rw [show Y - Z = -(Z - Y) by abel, normalize_neg]
      rw [← inner_normalize_right eC (Y - X), ← inner_normalize_right eC (Y - Z),
        hyx, hyz, inner_neg_right, inner_neg_right, hdot_pX, hdot_pZ,
        ← hcosθ, ← hcosφ]
      ring
    rw [hder_eq] at hder
    simpa [hingeSpeed, hingeAzimuth, normalRay, s, φ, eC, eA, w, u, rA, rC] using hder

end PlanarHingeConfig

end HearingTetrahedra.FirstActive
