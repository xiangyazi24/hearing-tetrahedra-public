import HearingTetrahedra.FirstActive.ProductEndpoint.OpenFeet

/-!
# The altitude contact in the product endpoint list

Equality in the two-mirror lower bound places the marked point at a common perpendicular foot.
For the planar product pair, the unique such foot is the apex.  The exclusion of vertices then
identifies the whole closed path as the altitude retrace, including paths with closed or
nonactive additional incidences.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive.ProductEndpoint

open FirstActive
open FourFacePaths TetraGram WedgeBounds
open InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace

/-- A distance-minimizing point on an affine line has perpendicular displacement. -/
private theorem inner_eq_zero_of_min_distance' (x y u : Point)
    (hmin : ∀ t : ℝ, dist x y ≤ dist (x + t • u) y) : ⟪u, y - x⟫ = 0 := by
  by_cases hu : u = 0
  · rw [hu, inner_zero_left]
  let d := y - x
  let a := ⟪u, d⟫
  let b := ‖u‖ ^ 2
  let t := a / b
  have hb : 0 < b := pow_pos (norm_pos_iff.mpr hu) 2
  have htb : t * b = a := div_mul_cancel₀ a hb.ne'
  have hdist : ‖d‖ ≤ ‖d - t • u‖ := by
    have h := hmin t
    rw [dist_comm x y, dist_comm (x + t • u) y, dist_eq_norm, dist_eq_norm,
      show y - (x + t • u) = d - t • u by dsimp only [d]; abel] at h
    exact h
  have hsq := pow_le_pow_left₀ (norm_nonneg d) hdist 2
  have hmul : t ^ 2 * b = t * a := by rw [← htb]; ring
  have hdrop : ‖d - t • u‖ ^ 2 = ‖d‖ ^ 2 - t * a := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm u d, show ‖u‖ ^ 2 = b from rfl, hmul]
    change _ = ‖d‖ ^ 2 - t * ⟪u, d⟫
    ring
  change a = 0
  by_contra ha
  have hpositive : 0 < t * a := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, ← sq]
    exact div_pos (sq_pos_of_ne_zero ha) hb
  linarith only [hsq, hdrop, hpositive]

/-- The reflection lower bound before replacing the marked distance by the
minimum distance between the two lines. -/
theorem markedTriangle_foot_lower_bound {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} {X Y Z : Point} (t : MarkedTriangle v a b c d X Y Z) :
    2 * Real.sin (dihedral v c d) * dist X (oppositeFoot v a b X) ≤
      trianglePerimeter (X, Y, Z) := by
  have hdist := dist_faceMirror_sub_eq hv t.four X
  have hY : faceMirror v c Y = Y := faceMirror_eq_self_of_mem_faces v c t.yc
  have hZ : faceMirror v d Z = Z := faceMirror_eq_self_of_mem_faces v d t.zd
  have hXY : dist (faceMirror v c X) Y = dist X Y := by
    have h := dist_faceMirror hv c X Y
    rw [hY] at h
    exact h
  have hZX : dist Z (faceMirror v d X) = dist Z X := by
    have h := dist_faceMirror hv d X Z
    rw [hZ] at h
    simpa only [dist_comm] using h
  have hchain : dist (faceMirror v c X) (faceMirror v d X) ≤
      dist (faceMirror v c X) Y + dist Y Z + dist Z (faceMirror v d X) := by
    have h₁ := dist_triangle (faceMirror v c X) Y (faceMirror v d X)
    have h₂ := dist_triangle Y Z (faceMirror v d X)
    linarith
  rw [hXY, hZX] at hchain
  rw [dist_oppositeFoot, ← hdist]
  exact hchain

/-- Equality in the marked lower bound forces the marked point and its
projection to attain the opposite-line distance. -/
theorem markedTriangle_oppositeFoot_dist_eq {v : Face → Point}
    (hv : AffineIndependent ℝ v) {a b c d : Face} {X Y Z : Point}
    (t : MarkedTriangle v a b c d X Y Z) (hs : 0 < Real.sin (dihedral v c d))
    (hp : trianglePerimeter (X, Y, Z) =
      2 * Real.sin (dihedral v c d) * pairWidth v a b) :
    dist X (oppositeFoot v a b X) = pairWidth v a b := by
  have hmin : pairWidth v a b ≤ dist X (oppositeFoot v a b X) := by
    apply (pairWidth_isLeast v hv a b t.four.ab).2
    refine ⟨X, ?_, oppositeFoot v a b X, oppositeFoot_mem_complement hv X, rfl⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact mem_faces.mp t.xa
    · rw [Finset.mem_singleton] at hl
      subst l
      exact mem_faces.mp t.xb
  apply le_antisymm ?_ hmin
  have hb := markedTriangle_foot_lower_bound hv t
  rw [hp] at hb
  exact le_of_mul_le_mul_left hb (mul_pos (by norm_num) hs)

/-- Equality in the marked lower bound gives both common-perpendicular
conditions on the two closed opposite-edge lines. -/
theorem markedTriangle_common_perpendicular {v : Face → Point}
    (hv : AffineIndependent ℝ v) {a b c d : Face} {X Y Z : Point}
    (t : MarkedTriangle v a b c d X Y Z) (hs : 0 < Real.sin (dihedral v c d))
    (hp : trianglePerimeter (X, Y, Z) =
      2 * Real.sin (dihedral v c d) * pairWidth v a b) :
    dist X (oppositeFoot v a b X) = pairWidth v a b ∧
      ⟪X - oppositeFoot v a b X, v b - v a⟫ = 0 ∧
      ∀ u : Point, (∀ l ∈ ({a, b} : Finset Face), ⟪grad v l, u⟫ = 0) →
        ⟪u, oppositeFoot v a b X - X⟫ = 0 := by
  let F := oppositeFoot v a b X
  have hd : dist X F = pairWidth v a b := markedTriangle_oppositeFoot_dist_eq hv t hs hp
  have hX : X ∈ edgeLine v ({a, b} : Finset Face) := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact mem_faces.mp t.xa
    · rw [Finset.mem_singleton] at hl
      subst l
      exact mem_faces.mp t.xb
  have hF : F ∈ edgeLine v ({a, b} : Finset Face)ᶜ := oppositeFoot_mem_complement hv X
  have hmin : ∀ x' ∈ edgeLine v ({a, b} : Finset Face),
      ∀ y' ∈ edgeLine v ({a, b} : Finset Face)ᶜ, dist X F ≤ dist x' y' := by
    intro x' hx' y' hy'
    exact hd.le.trans ((pairWidth_isLeast v hv a b t.four.ab).2 ⟨x', hx', y', hy', rfl⟩)
  refine ⟨hd, oppositeFoot_inner_normal v a b X, ?_⟩
  intro u hu
  apply inner_eq_zero_of_min_distance'
  intro r
  apply hmin
  · intro l hl
    have h := bary_sub v l (X + r • u) X
    rw [add_sub_cancel_left, real_inner_smul_right, hu l hl, mul_zero,
      hX l hl, sub_zero] at h
    exact h
  · exact hF

/-- The sine of the base–axial opening is the planar resultant length. -/
theorem product_sin_zero_axial {v : Face → Point} (G : ProductGeometry v) :
    Real.sin (dihedral v 0 G.i.succ) = ‖altitudeNormals v G.j + altitudeNormals v G.k‖ := by
  have hs := Real.sin_sq_add_cos_sq (dihedral v 0 G.i.succ)
  rw [product_cos_zero_axial G] at hs
  have hu := product_scale_sq_add_planar_sq G
  rw [← cap_planar_norm_sq G] at hu
  have hspos : 0 < Real.sin (dihedral v 0 G.i.succ) :=
    sin_dihedral_pos v G.independent 0 G.i.succ (Fin.succ_ne_zero G.i).symm
  have hq : 0 ≤ ‖altitudeNormals v G.j + altitudeNormals v G.k‖ := norm_nonneg _
  nlinarith

/-- The planar opposite width is the reciprocal planar resultant length. -/
theorem pairWidth_planar {v : Face → Point} (G : ProductGeometry v) :
    pairWidth v G.j.succ G.k.succ = ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹ := by
  rfl

/-- The two-mirror bound at the planar product pair is exactly two. -/
theorem product_altitude_lower_bound {v : Face → Point} (G : ProductGeometry v)
    {X Y Z : Point} (t : MarkedTriangle v G.j.succ G.k.succ G.i.succ 0 X Y Z) :
    2 ≤ trianglePerimeter (X, Y, Z) := by
  have hb := markedTriangle_perimeter_lower_bound G.independent t
  rw [dihedral_comm v G.i.succ 0, product_sin_zero_axial G, pairWidth_planar G] at hb
  have hq : 0 < ‖altitudeNormals v G.j + altitudeNormals v G.k‖ :=
    norm_pos_iff.mpr (product_planar_ne_zero G)
  calc
    2 = 2 * ‖altitudeNormals v G.j + altitudeNormals v G.k‖ *
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹ := by field_simp
    _ ≤ trianglePerimeter (X, Y, Z) := hb

end HearingTetrahedra.FirstActive.ProductEndpoint
