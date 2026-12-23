import HearingTetrahedra.FirstActive.NonDiametral

/-!
# Explicit open two-mirror triangles

The two contact points are affine interpolants between the reflected marked point and its second
reflection. Negative mirror pairing and positive mirror projections place the crossings in
order.  The other-face sign guards make both contacts open, and the contact triangle has exactly
the developed reflection length.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

/-- The affine interpolant of two points. -/
def lerp (A B : Point) (t : ℝ) : Point := (1 - t) • A + t • B

/-- The distance from the first endpoint to an affine interpolant. -/
theorem dist_lerp_left (A B : Point) (t : ℝ) :
    dist A (lerp A B t) = |t| * dist A B := by
  rw [dist_eq_norm, dist_eq_norm, lerp]
  rw [show A - ((1 - t) • A + t • B) = t • (A - B) by module, norm_smul,
    Real.norm_eq_abs]

/-- The distance from an affine interpolant to the second endpoint. -/
theorem dist_lerp_right (A B : Point) (t : ℝ) :
    dist (lerp A B t) B = |1 - t| * dist A B := by
  rw [dist_eq_norm, dist_eq_norm, lerp]
  rw [show (1 - t) • A + t • B - B = (1 - t) • (A - B) by module,
    norm_smul, Real.norm_eq_abs]

/-- The distance between two affine interpolants of the same endpoints. -/
theorem dist_lerp_lerp (A B : Point) (s t : ℝ) :
    dist (lerp A B s) (lerp A B t) = |t - s| * dist A B := by
  rw [dist_eq_norm, dist_eq_norm, lerp, lerp]
  rw [show (1 - s) • A + s • B - ((1 - t) • A + t • B) =
    (t - s) • (A - B) by module, norm_smul, Real.norm_eq_abs]

/-- Geometric sign data for an open two-mirror contact at `X`. -/
structure MirrorSigns (v : Face → Point) (a b c d : Face) (X : Point) : Prop where
  /-- The tetrahedron is nondegenerate. -/
  independent : AffineIndependent ℝ v
  /-- The four face labels are distinct. -/
  four : Four a b c d
  /-- The marked edge is active. -/
  active : ActiveEdge v a b
  /-- The marked point is incident to the active faces. -/
  xa : a ∈ faces v X
  /-- The marked point is incident to the second active face. -/
  xb : b ∈ faces v X
  /-- The marked point is open on the complementary edge. -/
  xc : 0 < bary v c X
  /-- The second complementary coordinate is positive. -/
  xd : 0 < bary v d X
  /-- The mirror normals have negative pairing. -/
  mirror_inner : ⟪grad v c, grad v d⟫ < 0
  /-- The first mirror projection onto the resultant is positive. -/
  projection_c : 0 < ⟪grad v c, grad v c + grad v d⟫
  /-- The second mirror projection onto the resultant is positive. -/
  projection_d : 0 < ⟪grad v d, grad v c + grad v d⟫
  /-- The first remaining face has nonpositive mirror pairings. -/
  a_c : ⟪grad v a, grad v c⟫ ≤ 0
  /-- The first remaining face has nonpositive second-mirror pairing. -/
  a_d : ⟪grad v a, grad v d⟫ ≤ 0
  /-- At least one of these pairings is strict. -/
  a_strict : ⟪grad v a, grad v c⟫ < 0 ∨ ⟪grad v a, grad v d⟫ < 0
  /-- The second remaining face has nonpositive mirror pairings. -/
  b_c : ⟪grad v b, grad v c⟫ ≤ 0
  /-- The second remaining face has nonpositive second-mirror pairing. -/
  b_d : ⟪grad v b, grad v d⟫ ≤ 0
  /-- At least one of these pairings is strict. -/
  b_strict : ⟪grad v b, grad v c⟫ < 0 ∨ ⟪grad v b, grad v d⟫ < 0

namespace MirrorSigns

variable {v : Face → Point} {a b c d : Face} {X : Point}

/-- The marked point belongs to the closed solid. -/
theorem inside_X (G : MirrorSigns v a b c d X) : Inside v X := by
  intro i
  rcases four_label_cases G.four i with rfl | rfl | rfl | rfl
  · rw [mem_faces.mp G.xa]
  · rw [mem_faces.mp G.xb]
  · exact G.xc.le
  · exact G.xd.le

/-- The first crossing parameter on the developed segment. -/
def tY (_G : MirrorSigns v a b c d X) : ℝ :=
  bary v c X / (bary v c X + bary v c (faceMirror v d X))

/-- The second crossing parameter on the developed segment. -/
def tZ (_G : MirrorSigns v a b c d X) : ℝ :=
  bary v d (faceMirror v c X) / (bary v d (faceMirror v c X) + bary v d X)

/-- The first open mirror contact. -/
def Y (G : MirrorSigns v a b c d X) : Point :=
  lerp (faceMirror v c X) (faceMirror v d X) G.tY

/-- The second open mirror contact. -/
def Z (G : MirrorSigns v a b c d X) : Point :=
  lerp (faceMirror v c X) (faceMirror v d X) G.tZ

/-- The second reflected coordinate is strictly larger than the marked one. -/
theorem cB_pos (G : MirrorSigns v a b c d X) :
    bary v c X < bary v c (faceMirror v d X) := by
  rw [bary_faceMirror_eq]
  have hd : 0 < bary v d X / ‖grad v d‖ ^ 2 :=
    div_pos G.xd (sq_pos_of_pos (norm_pos_iff.mpr (grad_ne_zero G.independent d)))
  have hp : 0 < -(2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v c, grad v d⟫) := by
    have hm := mul_pos hd (neg_pos.mpr G.mirror_inner)
    linarith
  simp only [sub_eq_add_neg, mul_div_assoc]
  exact lt_add_of_pos_right _ hp

/-- The first reflected coordinate is strictly larger than the marked one. -/
theorem dA_pos (G : MirrorSigns v a b c d X) :
    bary v d X < bary v d (faceMirror v c X) := by
  rw [bary_faceMirror_eq]
  have hc : 0 < bary v c X / ‖grad v c‖ ^ 2 :=
    div_pos G.xc (sq_pos_of_pos (norm_pos_iff.mpr (grad_ne_zero G.independent c)))
  have hcomm : ⟪grad v d, grad v c⟫ = ⟪grad v c, grad v d⟫ := real_inner_comm _ _
  rw [hcomm]
  have hp : 0 < -(2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v c, grad v d⟫) := by
    have hm := mul_pos hc (neg_pos.mpr G.mirror_inner)
    linarith
  simp only [sub_eq_add_neg, mul_div_assoc]
  exact lt_add_of_pos_right _ hp

/-- The crossing parameters are ordered and lie strictly between the two
reflected endpoints. -/
theorem tY_lt_tZ (G : MirrorSigns v a b c d X) :
    0 < G.tY ∧ G.tY < 1 / 2 ∧ 1 / 2 < G.tZ ∧ G.tZ < 1 := by
  have hc := G.xc
  have hd := G.xd
  have hB := G.cB_pos
  have hA := G.dA_pos
  have htY0 : 0 < G.tY := div_pos hc (by linarith)
  have htYhalf : G.tY < 1 / 2 := by
    change bary v c X / (bary v c X + bary v c (faceMirror v d X)) < 1 / 2
    have hden : 0 < bary v c X + bary v c (faceMirror v d X) := by linarith
    rw [div_lt_iff₀ hden]
    have hdiff : 0 < bary v c (faceMirror v d X) - bary v c X := by linarith
    nlinarith only [hdiff]
  have htZhalf : 1 / 2 < G.tZ := by
    change 1 / 2 < bary v d (faceMirror v c X) / (bary v d (faceMirror v c X) + bary v d X)
    have hden : 0 < bary v d (faceMirror v c X) + bary v d X := by linarith
    rw [lt_div_iff₀ hden]
    have hdiff : 0 < bary v d (faceMirror v c X) - bary v d X := by linarith
    nlinarith only [hdiff]
  have htZ1 : G.tZ < 1 := by
    dsimp only [tZ]
    apply (div_lt_one (by linarith : 0 < bary v d (faceMirror v c X) + bary v d X)).mpr
    nlinarith
  exact ⟨htY0, htYhalf, htZhalf, htZ1⟩

/-- The first crossing lies in the first mirror plane. -/
theorem bary_c_Y (G : MirrorSigns v a b c d X) : bary v c G.Y = 0 := by
  have hsum : (1 - G.tY) + G.tY = 1 := by ring
  rw [Y, lerp, bary_affine_comb v c hsum (faceMirror v c X) (faceMirror v d X)]
  have hA : bary v c (faceMirror v c X) = -bary v c X := bary_faceMirror_self G.independent _ _
  rw [hA]
  dsimp only [tY]
  have hden : bary v c X + bary v c (faceMirror v d X) ≠ 0 := by
    have hc := G.xc
    have hB := G.cB_pos
    linarith
  field_simp [hden]
  ring

/-- The second crossing lies in the second mirror plane. -/
theorem bary_d_Z (G : MirrorSigns v a b c d X) : bary v d G.Z = 0 := by
  have hsum : (1 - G.tZ) + G.tZ = 1 := by ring
  rw [Z, lerp, bary_affine_comb v d hsum (faceMirror v c X) (faceMirror v d X)]
  have hB : bary v d (faceMirror v d X) = -bary v d X := bary_faceMirror_self G.independent _ _
  rw [hB]
  dsimp only [tZ]
  have hden : bary v d (faceMirror v c X) + bary v d X ≠ 0 := by
    have hd := G.xd
    have hA := G.dA_pos
    linarith
  field_simp [hden]
  ring

/-- The second crossing has positive first-mirror coordinate. -/
theorem bary_c_Z_pos (G : MirrorSigns v a b c d X) : 0 < bary v c G.Z := by
  have hsum : (1 - G.tZ) + G.tZ = 1 := by ring
  rw [Z, lerp, bary_affine_comb v c hsum (faceMirror v c X) (faceMirror v d X)]
  have hA : bary v c (faceMirror v c X) = -bary v c X := bary_faceMirror_self G.independent _ _
  rw [hA]
  have hT := G.tY_lt_tZ
  have hnum : bary v c X < G.tZ * (bary v c X + bary v c (faceMirror v d X)) := by
    have hpos : 0 < bary v c X + bary v c (faceMirror v d X) := by
      have hc := G.xc
      have hB := G.cB_pos
      linarith
    have hlt : G.tY < G.tZ := by linarith [G.tY_lt_tZ.2.1, G.tY_lt_tZ.2.2.1]
    have hmul := mul_lt_mul_of_pos_right hlt hpos
    dsimp only [tY] at hmul
    rwa [div_mul_cancel₀ _ hpos.ne'] at hmul
  nlinarith

/-- The first crossing has positive second-mirror coordinate. -/
theorem bary_d_Y_pos (G : MirrorSigns v a b c d X) : 0 < bary v d G.Y := by
  have hsum : (1 - G.tY) + G.tY = 1 := by ring
  rw [Y, lerp, bary_affine_comb v d hsum (faceMirror v c X) (faceMirror v d X)]
  have hB : bary v d (faceMirror v d X) = -bary v d X := bary_faceMirror_self G.independent _ _
  rw [hB]
  have hnum : G.tY * (bary v d (faceMirror v c X) + bary v d X) <
      bary v d (faceMirror v c X) := by
    have hpos : 0 < bary v d (faceMirror v c X) + bary v d X := by
      have hd := G.xd
      have hA := G.dA_pos
      linarith
    have hlt : G.tY < G.tZ := by linarith [G.tY_lt_tZ.2.1, G.tY_lt_tZ.2.2.1]
    have hmul := mul_lt_mul_of_pos_right hlt hpos
    dsimp only [tZ] at hmul
    rwa [div_mul_cancel₀ _ hpos.ne'] at hmul
  nlinarith

/-- On either remaining face, both contact coordinates are strictly positive
when the marked coordinate vanishes and the mirror pairings have the required
signs. -/
theorem bary_other_pos (G : MirrorSigns v a b c d X) {e : Face}
    (heX : bary v e X = 0)
    (hec : ⟪grad v e, grad v c⟫ ≤ 0) (hed : ⟪grad v e, grad v d⟫ ≤ 0)
    (hstrict : ⟪grad v e, grad v c⟫ < 0 ∨ ⟪grad v e, grad v d⟫ < 0) :
    0 < bary v e G.Y ∧ 0 < bary v e G.Z := by
  have hgc : 0 < bary v c X / ‖grad v c‖ ^ 2 :=
    div_pos G.xc (sq_pos_of_pos (norm_pos_iff.mpr (grad_ne_zero G.independent c)))
  have hgd : 0 < bary v d X / ‖grad v d‖ ^ 2 :=
    div_pos G.xd (sq_pos_of_pos (norm_pos_iff.mpr (grad_ne_zero G.independent d)))
  have hTY := G.tY_lt_tZ.1
  have hTZ : 0 < G.tZ := by linarith [G.tY_lt_tZ.2.2.1]
  have hYpos : 0 < bary v e G.Y := by
    have hsum : (1 - G.tY) + G.tY = 1 := by ring
    rw [Y, lerp, bary_affine_comb v e hsum (faceMirror v c X) (faceMirror v d X), bary_faceMirror_eq,
      bary_faceMirror_eq, heX]
    have hfirst : 0 ≤ -(2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) := by
      have hm := mul_nonneg hgc.le (neg_nonneg.mpr hec)
      linarith
    have hsecond : 0 ≤ -(2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) := by
      have hm := mul_nonneg hgd.le (neg_nonneg.mpr hed)
      linarith
    have hone : 0 < -(2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) ∨
        0 < -(2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) := by
      rcases hstrict with hs | hs
      · exact Or.inl (by
          have hm := mul_pos hgc (neg_pos.mpr hs)
          linarith)
      · exact Or.inr (by
          have hm := mul_pos hgd (neg_pos.mpr hs)
          linarith)
    rcases hone with hs | hs
    · have hcoef : 0 < 1 - G.tY := by linarith [G.tY_lt_tZ.2.1]
      have hprod := mul_pos hcoef hs
      have hposSum := add_pos_of_pos_of_nonneg hprod (mul_nonneg hTY.le hsecond)
      simp only [mul_div_assoc]
      have heq : (1 - G.tY) * (0 - 2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) +
          G.tY * (0 - 2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) =
        (1 - G.tY) * -(2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) +
          G.tY * -(2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) := by ring
      rw [heq]
      exact hposSum
    · have hprod := mul_pos hTY hs
      have hposSum := add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [G.tY_lt_tZ.2.1] : 0 ≤ 1 - G.tY) hfirst) hprod
      simp only [mul_div_assoc]
      have heq : (1 - G.tY) * (0 - 2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) +
          G.tY * (0 - 2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) =
        (1 - G.tY) * -(2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) +
          G.tY * -(2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) := by ring
      rw [heq]
      exact hposSum
  refine ⟨hYpos, ?_⟩
  have hsum : (1 - G.tZ) + G.tZ = 1 := by ring
  rw [Z, lerp, bary_affine_comb v e hsum (faceMirror v c X) (faceMirror v d X), bary_faceMirror_eq,
    bary_faceMirror_eq, heX]
  have hfirst : 0 ≤ -(2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) := by
    have hm := mul_nonneg hgc.le (neg_nonneg.mpr hec)
    linarith
  have hsecond : 0 ≤ -(2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) := by
    have hm := mul_nonneg hgd.le (neg_nonneg.mpr hed)
    linarith
  have hone : 0 < -(2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) ∨
      0 < -(2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) := by
    rcases hstrict with hs | hs
    · exact Or.inl (by
        have hm := mul_pos hgc (neg_pos.mpr hs)
        linarith)
    · exact Or.inr (by
        have hm := mul_pos hgd (neg_pos.mpr hs)
        linarith)
  rcases hone with hs | hs
  · have hcoef : 0 < 1 - G.tZ := by linarith [G.tY_lt_tZ.2.2.2]
    have hprod := mul_pos hcoef hs
    have hposSum := add_pos_of_pos_of_nonneg hprod (mul_nonneg hTZ.le hsecond)
    simp only [mul_div_assoc]
    have heq : (1 - G.tZ) * (0 - 2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) +
          G.tZ * (0 - 2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) =
        (1 - G.tZ) * -(2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) +
          G.tZ * -(2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) := by ring
    rw [heq]
    exact hposSum
  · have hprod := mul_pos hTZ hs
    have hposSum := add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith [G.tY_lt_tZ.2.2.2] : 0 ≤ 1 - G.tZ) hfirst) hprod
    simp only [mul_div_assoc]
    have heq : (1 - G.tZ) * (0 - 2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) +
          G.tZ * (0 - 2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) =
        (1 - G.tZ) * -(2 * (bary v c X / ‖grad v c‖ ^ 2) * ⟪grad v e, grad v c⟫) +
          G.tZ * -(2 * (bary v d X / ‖grad v d‖ ^ 2) * ⟪grad v e, grad v d⟫) := by ring
    rw [heq]
    exact hposSum

/-- Both contacts lie in the solid and are open in their respective mirror
faces. -/
theorem contacts_open (G : MirrorSigns v a b c d X) :
    Inside v G.Y ∧ Inside v G.Z ∧
      (∀ i : Face, i ≠ c → 0 < bary v i G.Y) ∧
      (∀ i : Face, i ≠ d → 0 < bary v i G.Z) := by
  have hYa := (G.bary_other_pos (mem_faces.mp G.xa) G.a_c G.a_d G.a_strict).1
  have hYb := (G.bary_other_pos (mem_faces.mp G.xb) G.b_c G.b_d G.b_strict).1
  have hZa := (G.bary_other_pos (mem_faces.mp G.xa) G.a_c G.a_d G.a_strict).2
  have hZb := (G.bary_other_pos (mem_faces.mp G.xb) G.b_c G.b_d G.b_strict).2
  have hYin : Inside v G.Y := by
    intro i
    rcases four_label_cases G.four i with rfl | rfl | rfl | rfl
    · exact hYa.le
    · exact hYb.le
    · rw [G.bary_c_Y]
    · exact G.bary_d_Y_pos.le
  have hZin : Inside v G.Z := by
    intro i
    rcases four_label_cases G.four i with rfl | rfl | rfl | rfl
    · exact hZa.le
    · exact hZb.le
    · exact G.bary_c_Z_pos.le
    · rw [G.bary_d_Z]
  refine ⟨hYin, hZin, ?_, ?_⟩
  · intro i hi
    rcases four_label_cases G.four i with rfl | rfl | rfl | rfl
    · exact hYa
    · exact hYb
    · exact (hi rfl).elim
    · exact G.bary_d_Y_pos
  · intro i hi
    rcases four_label_cases G.four i with rfl | rfl | rfl | rfl
    · exact hZa
    · exact hZb
    · exact G.bary_c_Z_pos
    · exact (hi rfl).elim

/-- The explicit two-mirror triangle is admissible and has exactly the
developed reflection length. -/
theorem feasible_and_perimeter (G : MirrorSigns v a b c d X) :
    FeasibleTriangle v (X, G.Y, G.Z) ∧
      trianglePerimeter (X, G.Y, G.Z) =
        2 * Real.sin (dihedral v c d) * dist X (oppositeFoot v a b X) := by
  obtain ⟨hYin, hZin, hYo, hZo⟩ := G.contacts_open
  have hfeas : FeasibleTriangle v (X, G.Y, G.Z) := by
    refine ⟨G.inside_X, hYin, hZin, ⟨a, b, G.active, G.xa, G.xb⟩, ?_⟩
    intro i
    rcases four_label_cases G.four i with rfl | rfl | rfl | rfl
    · exact Or.inl G.xa
    · exact Or.inl G.xb
    · exact Or.inr (Or.inl (mem_faces.mpr G.bary_c_Y))
    · exact Or.inr (Or.inr (mem_faces.mpr G.bary_d_Z))
  refine ⟨hfeas, ?_⟩
  have hYc : faceMirror v c G.Y = G.Y := faceMirror_eq_self_of_mem_faces v c
    (mem_faces.mpr G.bary_c_Y)
  have hZd : faceMirror v d G.Z = G.Z := faceMirror_eq_self_of_mem_faces v d
    (mem_faces.mpr G.bary_d_Z)
  have hXY : dist X G.Y = dist (faceMirror v c X) G.Y := by
    have h := dist_faceMirror G.independent c X G.Y
    rw [hYc] at h
    exact h.symm
  have hXZ : dist G.Z X = dist G.Z (faceMirror v d X) := by
    have h := dist_faceMirror G.independent d X G.Z
    rw [hZd] at h
    simpa only [dist_comm] using h.symm
  have hT := G.tY_lt_tZ
  have htY0 : 0 < G.tY := hT.1
  have htZ0 : 0 < G.tZ := by linarith [hT.2.2.1]
  have htZ1 : G.tZ < 1 := hT.2.2.2
  have htYZ : G.tY < G.tZ := by linarith [hT.2.1, hT.2.2.1]
  change dist X G.Y + dist G.Y G.Z + dist G.Z X = _
  rw [hXY, hXZ, Y, Z, dist_lerp_left, dist_lerp_right,
    dist_lerp_lerp, abs_of_pos htY0, abs_of_pos (sub_pos.mpr htYZ),
    abs_of_nonneg (by linarith : 0 ≤ 1 - G.tZ), dist_faceMirror_sub_eq G.independent G.four X,
    dist_oppositeFoot]
  ring

end MirrorSigns

end HearingTetrahedra.FirstActive
