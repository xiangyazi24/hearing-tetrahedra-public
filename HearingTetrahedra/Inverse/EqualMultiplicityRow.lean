import HearingTetrahedra.Inverse.EqualMultiplicityWedge
import HearingTetrahedra.Inverse.FrozenGeometry
import HearingTetrahedra.Inverse.PhysicalAssignment
import HearingTetrahedra.CumulativeOrders.ExcursionNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Angular data of a physical row

The contact triangle of a first-active row starts at the common foot on the
active edge, touches both mirror faces, and has the length of the developed
mirror chord.  The wedge inequality then makes the mirror opening at most a
right angle, and the reflected leg directions put the opposite foot on the
inner side of the first active face, so that the frozen angle is nonnegative.
Neither fact uses the geometric type of the tetrahedron.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open Matrix WithLp TetraGram AreaNormals ActiveRow
open Rigidity FourFacePaths FirstActive
open scoped RealInnerProductSpace

/-- The Euclidean form of a period-normalized outward normal of a row. -/
def rowNormal {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) : Point :=
  toLp 2 (Geometry.baryNormal (periodVertices v L hL) (P.ρ i))

/-- The outward barycentric normal is the negative barycentric gradient. -/
theorem toLp_baryNormal (w : Face → Point) (hw : AffineIndependent ℝ w) (i : Face) :
    (toLp 2 (Geometry.baryNormal w i) : Point) = -grad w i := by
  have hs := signedContent_ne_zero w hw
  have hn : normal w i = toLp 2 (faceCross w i) := rfl
  unfold Geometry.baryNormal outwardAreaVector areaVector volume grad
  rw [hn]
  by_cases h : 0 < signedContent w
  · rw [if_pos h, abs_of_pos h, toLp_smul, toLp_neg, toLp_smul, smul_neg, smul_smul]
    congr 2
    field_simp
    norm_num
  · have h' : signedContent w < 0 := lt_of_le_of_ne (le_of_not_gt h) hs
    rw [if_neg h, abs_of_neg h', toLp_smul, toLp_smul, smul_smul, ← neg_smul]
    congr 1
    field_simp
    norm_num

/-- Pairing a row normal with a normalized displacement gives a barycentric
difference on the original tetrahedron. -/
theorem rowNormal_inner {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) (p x : Point) :
    ⟪(2 / L) • (p - x), rowNormal P i⟫ = bary v (P.ρ i) x - bary v (P.ρ i) p := by
  have hc : 0 < 2 / L := div_pos (by norm_num) hL
  have hg : grad (periodVertices v L hL) (P.ρ i) = (2 / L)⁻¹ • grad v (P.ρ i) :=
    CumulativeOrders.grad_dilate hc _
  rw [rowNormal, toLp_baryNormal _ (affineIndependent_periodVertices hv L hL), hg,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm, ← bary_sub]
  field_simp
  ring

/-- Barycentric coordinates are affine along a line. -/
theorem bary_affine_line (v : Face → Point) (i : Face) (x y : Point) (s : ℝ) :
    bary v i (x + s • (y - x)) = (1 - s) * bary v i x + s * bary v i y := by
  have h := bary_sub v i (x + s • (y - x)) x
  rw [add_sub_cancel_left, real_inner_smul_right, ← bary_sub] at h
  linarith

/-- A path through three corners of a triangle is no longer than its perimeter. -/
theorem corner_path_le (c : Triple) (p r : Point)
    (hp : p = c.1 ∨ p = c.2.1 ∨ p = c.2.2) (hr : r = c.1 ∨ r = c.2.1 ∨ r = c.2.2) :
    dist p c.1 + dist p r + dist r c.1 ≤ trianglePerimeter c := by
  obtain ⟨x, y, z⟩ := c
  dsimp only at hp hr ⊢
  unfold trianglePerimeter
  dsimp only
  have h1 := dist_triangle x y z
  have h2 := dist_triangle y z x
  have h3 := dist_triangle x z y
  have e1 := dist_comm x y
  have e2 := dist_comm y z
  have e3 := dist_comm z x
  have p1 : 0 ≤ dist x y := dist_nonneg
  have p2 : 0 ≤ dist y z := dist_nonneg
  have p3 : 0 ≤ dist z x := dist_nonneg
  rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
    (try simp only [dist_self]) <;> linarith

/-- The two contacts on the mirror faces, displaced from the marked contact
and rescaled to period two. -/
theorem exists_mirror_contacts {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    ∃ p r : Point, ⟪p, rowNormal P 2⟫ = 1 - P.s ∧ ⟪r, rowNormal P 3⟫ = P.s ∧
      ⟪p, rowNormal P 0⟫ ≤ 0 ∧ ⟪r, rowNormal P 0⟫ ≤ 0 ∧
      ‖p‖ + ‖p - r‖ + ‖r‖ ≤ 2 ∧ 0 ≤ 1 - P.s ∧ 0 ≤ P.s := by
  obtain ⟨hin1, hin2, hin3, -, hall⟩ := P.cycle_feasible
  have pick (i : Face) : ∃ p, (p = P.cycle.1 ∨ p = P.cycle.2.1 ∨ p = P.cycle.2.2) ∧
      Inside v p ∧ bary v i p = 0 := by
    rcases hall i with h | h | h
    · exact ⟨_, Or.inl rfl, hin1, mem_faces.mp h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), hin2, mem_faces.mp h⟩
    · exact ⟨_, Or.inr (Or.inr rfl), hin3, mem_faces.mp h⟩
  obtain ⟨p, hpc, hpin, hp⟩ := pick (P.ρ 2)
  obtain ⟨r, hrc, hrin, hr⟩ := pick (P.ρ 3)
  have hX (i : Face) : bary v (P.ρ i) P.cycle.1 =
      (1 - P.s) * (if i = 2 then 1 else 0) + P.s * (if i = 3 then 1 else 0) := by
    rw [P.cycle_contact, mirrorFoot, bary_affine_line, bary_vertex v hv, bary_vertex v hv]
    simp only [P.ρ.injective.eq_iff]
  have h0 : bary v (P.ρ 0) P.cycle.1 = 0 := by
    rw [hX]; simp
  have h2 : bary v (P.ρ 2) P.cycle.1 = 1 - P.s := by
    rw [hX]; simp
  have h3 : bary v (P.ρ 3) P.cycle.1 = P.s := by
    rw [hX]; simp
  have hc : 0 < 2 / L := div_pos (by norm_num) hL
  refine ⟨(2 / L) • (p - P.cycle.1), (2 / L) • (r - P.cycle.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rowNormal_inner, h2, hp, sub_zero]
  · rw [rowNormal_inner, h3, hr, sub_zero]
  · rw [rowNormal_inner, h0]
    linarith [hpin (P.ρ 0)]
  · rw [rowNormal_inner, h0]
    linarith [hrin (P.ρ 0)]
  · have hpath := corner_path_le P.cycle p r hpc hrc
    rw [P.cycle_clock] at hpath
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← mul_add, ← mul_add]
    calc
      2 / L * (dist p P.cycle.1 + dist p r + dist r P.cycle.1) ≤ 2 / L * L :=
        mul_le_mul_of_nonneg_left hpath hc.le
      _ = 2 := by field_simp
  · rw [← h2]
    exact hin1 _
  · rw [← h3]
    exact hin1 _

/-- The period-normalized displacement between the two common feet. -/
def rowDisplacement {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) : Point :=
  toLp 2 (footDisplacement (periodVertices v L hL) P.ρ P.s P.t)

/-- Pairings of the common displacement with the row normals. -/
theorem rowDisplacement_inner {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    ⟪rowDisplacement P, rowNormal P 2⟫ = 1 - P.s ∧
      ⟪rowDisplacement P, rowNormal P 3⟫ = P.s := by
  have hw := affineIndependent_periodVertices hv L hL
  obtain ⟨-, -, h2, h3⟩ := footDisplacement_products (periodVertices v L hL) P.ρ P.s P.t
  have hs := abs_pos.mpr (signedContent_ne_zero _ hw)
  constructor
  · rw [rowDisplacement, rowNormal, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    rw [Geometry.baryNormal, dotProduct_smul, h2, volume, smul_eq_mul]
    field_simp
    ring
  · rw [rowDisplacement, rowNormal, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    rw [Geometry.baryNormal, dotProduct_smul, h3, volume, smul_eq_mul]
    field_simp
    ring

/-- The unit normal of a row face. -/
def rowUnit {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) : Point :=
  ‖rowNormal P i‖⁻¹ • rowNormal P i

/-- The row area is the norm of its normal. -/
theorem norm_rowNormal {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) :
    ‖rowNormal P i‖ = rowArea P i := (len_eq_norm _).symm

/-- Row normals have positive norm. -/
theorem norm_rowNormal_pos {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) : 0 < ‖rowNormal P i‖ := by
  rw [norm_rowNormal]
  exact rowArea_pos P i

/-- Unit normals have norm one. -/
theorem norm_rowUnit {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) : ‖rowUnit P i‖ = 1 := by
  rw [rowUnit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_rowNormal_pos P i).ne']

/-- The radial coefficient of the common displacement is positive. -/
theorem exists_radial_pos {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    ∃ μ : ℝ, 0 < μ ∧ rowDisplacement P = μ • (rowNormal P 2 + rowNormal P 3) := by
  obtain ⟨μ, hμ⟩ := P.radial
  have hV : rowDisplacement P = μ • (rowNormal P 2 + rowNormal P 3) := by
    rw [rowDisplacement, hμ]
    rfl
  refine ⟨μ, ?_, hV⟩
  have h := rowDisplacement_inner P
  have h1 : ⟪rowDisplacement P, rowNormal P 2 + rowNormal P 3⟫ = 1 := by
    rw [inner_add_right, h.1, h.2]
    ring
  rw [hV, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
  by_contra hn
  have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn)
    (sq_nonneg ‖rowNormal P 2 + rowNormal P 3‖)
  linarith

/-- The common displacement in the unit mirror normals. -/
theorem rowDisplacement_units {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) {μ : ℝ}
    (h : rowDisplacement P = μ • (rowNormal P 2 + rowNormal P 3)) :
    rowDisplacement P =
      (μ * ‖rowNormal P 2‖) • rowUnit P 2 + (μ * ‖rowNormal P 3‖) • rowUnit P 3 := by
  rw [h, rowUnit, rowUnit, smul_smul, smul_smul, mul_assoc, mul_assoc,
    mul_inv_cancel₀ (norm_rowNormal_pos P 2).ne', mul_inv_cancel₀ (norm_rowNormal_pos P 3).ne',
    mul_one, smul_add]

/-- The cosine of the mirror opening is minus the product of the unit normals. -/
theorem rowUnit_inner {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    ⟪rowUnit P 2, rowUnit P 3⟫ = -Real.cos (rowMirrorAngle P) := by
  rw [rowUnit, rowUnit, real_inner_smul_left, real_inner_smul_right, rowMirrorAngle, cos_opening,
    norm_rowNormal, norm_rowNormal, rowNormal, rowNormal, EuclideanSpace.inner_toLp_toLp,
    star_trivial, dotProduct_comm]
  have h2 := (rowArea_pos P 2).ne'
  have h3 := (rowArea_pos P 3).ne'
  unfold rowArea at h2 h3 ⊢
  field_simp

/-- The measured chord has half-length one in Euclidean form. -/
theorem row_chord_unit {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    ‖⟪rowDisplacement P, rowUnit P 3⟫ • rowUnit P 3 -
      ⟪rowDisplacement P, rowUnit P 2⟫ • rowUnit P 2‖ = 1 := by
  have h := P.measured
  have hu (i : Face) : rowUnit P i = toLp 2 (Geometry.unitVec
      (Geometry.baryNormal (periodVertices v L hL) (P.ρ i))) := by
    rw [rowUnit, norm_rowNormal, Geometry.unitVec, toLp_smul]
    rfl
  have he : (toLp 2 (Geometry.mirrorChord
      (Geometry.unitVec (Geometry.baryNormal (periodVertices v L hL) (P.ρ 2)))
      (Geometry.unitVec (Geometry.baryNormal (periodVertices v L hL) (P.ρ 3)))
      (footDisplacement (periodVertices v L hL) P.ρ P.s P.t)) : Point) =
      (2 : ℝ) • (⟪rowDisplacement P, rowUnit P 3⟫ • rowUnit P 3 -
        ⟪rowDisplacement P, rowUnit P 2⟫ • rowUnit P 2) := by
    rw [hu, hu, rowDisplacement, EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp,
      star_trivial, dotProduct_comm (Geometry.unitVec _),
      dotProduct_comm (Geometry.unitVec _), Geometry.mirrorChord, toLp_sub, toLp_smul,
      toLp_smul, smul_sub, smul_smul, smul_smul]
  rw [len_eq_norm, he, norm_smul] at h
  norm_num at h
  exact h

/-- Pairings with a unit normal follow from pairings with the normal. -/
theorem inner_rowUnit_eq {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) {p q : Point}
    (h : ⟪p, rowNormal P i⟫ = ⟪q, rowNormal P i⟫) : ⟪p, rowUnit P i⟫ = ⟪q, rowUnit P i⟫ := by
  rw [rowUnit, real_inner_smul_right, real_inner_smul_right, h]

/-- The mirror opening of every physical row is positive. -/
theorem rowMirrorAngle_pos {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) : 0 < rowMirrorAngle P := by
  rw [rowMirrorAngle_eq_dihedral]
  exact (dihedral_mem_Ioo v hv _ _ (P.ρ.injective.ne (by decide : (2 : Face) ≠ 3))).1

/-- The mirror opening of every physical row is at most a right angle: in an
obtuse wedge the contact triangle would be longer than the developed chord. -/
theorem rowMirrorAngle_le {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) : rowMirrorAngle P ≤ Real.pi / 2 := by
  by_contra hγ
  have hγ' := lt_of_not_ge hγ
  have hπ : rowMirrorAngle P < Real.pi := by
    rw [rowMirrorAngle_eq_dihedral]
    exact (dihedral_mem_Ioo v hv _ _ (P.ρ.injective.ne (by decide : (2 : Face) ≠ 3))).2
  have hcos : Real.cos (rowMirrorAngle P) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hγ' (by linarith)
  obtain ⟨p, r, hp, hr, -, -, hlen, -, -⟩ := exists_mirror_contacts P
  obtain ⟨μ, hμ, hV⟩ := exists_radial_pos P
  have hd := rowDisplacement_inner P
  have hb := two_mul_norm_le_of_wide_wedge (P := p) (R := r)
    (norm_rowUnit P 2) (norm_rowUnit P 3)
    (mul_nonneg hμ.le (norm_nonneg (rowNormal P 2)))
    (mul_nonneg hμ.le (norm_nonneg (rowNormal P 3)))
    (rowDisplacement_units P hV) (by rw [rowUnit_inner]; linarith)
    (inner_rowUnit_eq P 2 (hp.trans hd.1.symm)) (inner_rowUnit_eq P 3 (hr.trans hd.2.symm))
  have hV1 : ‖rowDisplacement P‖ ≤ 1 := by linarith
  have hQ : ‖rowNormal P 2 + rowNormal P 3‖ = Real.sin (rowMirrorAngle P) := by
    rw [← row_key_mirror_sin, row_key_Q, len_eq_norm]
    rfl
  have h1 : (1 : ℝ) ≤ ‖rowDisplacement P‖ * ‖rowNormal P 2 + rowNormal P 3‖ := by
    refine le_trans (le_of_eq ?_) (real_inner_le_norm _ _)
    rw [inner_add_right, hd.1, hd.2]
    ring
  have hs : 1 ≤ Real.sin (rowMirrorAngle P) := by
    rw [← hQ]
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hV1)
  nlinarith [Real.sin_sq_add_cos_sq (rowMirrorAngle P)]

/-- At perpendicular skew the two pair planes are perpendicular. -/
theorem dot_products_of_unit_skew {A B C D : Vec}
    (hAB : 0 < len (A ⨯₃ B)) (hCD : 0 < len (C ⨯₃ D))
    (h : Geometry.edgeSkew A B C D = 1) :
    (A ⬝ᵥ C) * (B ⬝ᵥ D) = (A ⬝ᵥ D) * (B ⬝ᵥ C) := by
  unfold Geometry.edgeSkew at h
  rw [div_eq_one_iff_eq (mul_pos hAB hCD).ne'] at h
  have hs := congrArg (fun x : ℝ => x ^ 2) h
  rw [mul_pow, len_sq, len_sq, len_sq, cross_dot_cross (A ⨯₃ B) (C ⨯₃ D) (A ⨯₃ B) (C ⨯₃ D),
    dotProduct_comm (C ⨯₃ D) (A ⨯₃ B)] at hs
  have hz : ((A ⨯₃ B) ⬝ᵥ (C ⨯₃ D)) ^ 2 = 0 := by linear_combination -hs
  have hz' := pow_eq_zero_iff (two_ne_zero) |>.mp hz
  rw [cross_dot_cross] at hz'
  linear_combination hz'

/-- For a balanced quadruple with perpendicular pair planes, a mirror normal
orthogonal to the resultant is orthogonal to the first active normal. -/
theorem dot_eq_zero_of_unit_skew {A B C D : Vec} (hbal : A + B + C + D = 0)
    (hCD0 : 0 < len (C + D))
    (h : (A ⬝ᵥ C) * (B ⬝ᵥ D) = (A ⬝ᵥ D) * (B ⬝ᵥ C)) (hC : C ⬝ᵥ (C + D) = 0) :
    C ⬝ᵥ A = 0 := by
  have hB : B = -(A + (C + D)) := by
    rw [eq_neg_iff_add_eq_zero, ← hbal]
    abel
  have hBC : B ⬝ᵥ C = -(A ⬝ᵥ C) := by
    rw [hB, neg_dotProduct, add_dotProduct, dotProduct_comm (C + D) C, hC, add_zero]
  have hq : 0 < (C + D) ⬝ᵥ (C + D) := by
    rw [← len_sq]
    positivity
  have hBD : B ⬝ᵥ D = -(A ⬝ᵥ D) - (C + D) ⬝ᵥ (C + D) := by
    have : (C + D) ⬝ᵥ (C + D) = (C + D) ⬝ᵥ D := by
      rw [dotProduct_add (C + D) C D, dotProduct_comm (C + D) C, hC, zero_add]
    rw [this, hB, neg_dotProduct, add_dotProduct]
    ring
  rw [hBC, hBD] at h
  have hz : (A ⬝ᵥ C) * ((C + D) ⬝ᵥ (C + D)) = 0 := by linear_combination -h
  rw [dotProduct_comm]
  exact (mul_eq_zero.mp hz).resolve_right hq.ne'

/-- The perpendicular-skew product relation on a row. -/
theorem row_dot_products_of_unit_skew {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (h : P.row.key.skew = 1) :
    let a := fun i : Face => Geometry.baryNormal (periodVertices v L hL) (P.ρ i)
    (a 0 ⬝ᵥ a 2) * (a 1 ⬝ᵥ a 3) = (a 0 ⬝ᵥ a 3) * (a 1 ⬝ᵥ a 2) := by
  have hw := affineIndependent_periodVertices hv L hL
  have cross_pos {i j k : Face} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      0 < len (Geometry.baryNormal (periodVertices v L hL) (P.ρ j) ⨯₃
        Geometry.baryNormal (periodVertices v L hL) (P.ρ k)) := by
    apply len_pos
    intro hz
    have hd := Geometry.bary_abs_det (periodVertices v L hL) hw
      (P.ρ.injective.ne hij) (P.ρ.injective.ne hik) (P.ρ.injective.ne hjk)
    rw [hz, dotProduct_zero, abs_zero] at hd
    have hp : 0 < 1 / (6 * volume (periodVertices v L hL)) :=
      div_pos one_pos (mul_pos (by norm_num) (volume_pos _ hw))
    linarith
  apply dot_products_of_unit_skew
    (cross_pos (by decide : (2 : Face) ≠ 0) (by decide) (by decide))
    (cross_pos (by decide : (0 : Face) ≠ 2) (by decide) (by decide))
  rw [← h, P.key_computed]
  rfl

/-- The first active projection is nonnegative on a perpendicular-skew row. -/
theorem row_projection_nonneg_of_unit_skew {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (h : P.row.key.skew = 1) :
    0 ≤ axialProjections (periodVertices v L hL) P.ρ 0 := by
  let a := fun i : Face => Geometry.baryNormal (periodVertices v L hL) (P.ρ i)
  have hrel : (a 0 ⬝ᵥ a 2) * (a 1 ⬝ᵥ a 3) = (a 0 ⬝ᵥ a 3) * (a 1 ⬝ᵥ a 2) :=
    row_dot_products_of_unit_skew P h
  have hbal : a 0 + a 1 + a 2 + a 3 = 0 := Geometry.bary_balance _ P.ρ
  have hQ : 0 < len (a 2 + a 3) := by
    have := P.row.key.Qpos
    rwa [row_key_Q] at this
  obtain ⟨p, r, hp, hr, hp0, hr0, hlen, hs0, hs1⟩ := exists_mirror_contacts P
  obtain ⟨μ, hμ, hV⟩ := exists_radial_pos P
  have hd := rowDisplacement_inner P
  have hip (i j : Face) : ⟪rowNormal P i, rowNormal P j⟫ = a i ⬝ᵥ a j := by
    rw [rowNormal, rowNormal, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have hunit_zero (i : Face) (h0 : ⟪rowDisplacement P, rowUnit P i⟫ = 0) :
      a i ⬝ᵥ (a 2 + a 3) = 0 := by
    rw [rowUnit, real_inner_smul_right, hV, real_inner_smul_left, inner_add_left, hip, hip] at h0
    have hz := (mul_eq_zero.mp h0).resolve_left (inv_pos.mpr (norm_rowNormal_pos P i)).ne'
    rw [dotProduct_add, dotProduct_comm (a i), dotProduct_comm (a i)]
    exact (mul_eq_zero.mp hz).resolve_left hμ.ne'
  have hside := foot_side_of_chord (P := p) (R := r) (q := rowNormal P 0)
    (norm_rowUnit P 2) (norm_rowUnit P 3)
    (mul_nonneg hμ.le (norm_nonneg (rowNormal P 2)))
    (mul_nonneg hμ.le (norm_nonneg (rowNormal P 3)))
    (rowDisplacement_units P hV) (row_chord_unit P)
    (by
      rw [rowUnit, real_inner_smul_right, hd.1]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hs0)
    (by
      rw [rowUnit, real_inner_smul_right, hd.2]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hs1)
    (inner_rowUnit_eq P 2 (hp.trans hd.1.symm)) (inner_rowUnit_eq P 3 (hr.trans hd.2.symm))
    hlen hp0 hr0
    (by
      intro h0
      have hz := dot_eq_zero_of_unit_skew hbal hQ hrel (hunit_zero 2 h0)
      rw [rowUnit, real_inner_smul_left, hip, hz, mul_zero])
    (by
      intro h0
      have hbal' : a 0 + a 1 + a 3 + a 2 = 0 := by rw [← hbal]; abel
      have h3 := hunit_zero 3 h0
      rw [add_comm (a 2) (a 3)] at h3 hQ
      have hz := dot_eq_zero_of_unit_skew hbal' hQ hrel.symm h3
      rw [rowUnit, real_inner_smul_left, hip, hz, mul_zero])
  have hax : activeAxis (periodVertices v L hL) P.ρ = -(a 2 + a 3) := by
    rw [activeAxis, barycentricNormal_eq_baryNormal, barycentricNormal_eq_baryNormal]
    rw [eq_neg_iff_add_eq_zero, ← hbal]
    dsimp only [a]
    abel
  rw [hV, real_inner_smul_left, inner_add_left, hip, hip] at hside
  have hdot : a 2 ⬝ᵥ a 0 + a 3 ⬝ᵥ a 0 ≤ 0 := by
    by_contra hn
    linarith [mul_pos hμ (lt_of_not_ge hn)]
  simp only [axialProjections, Matrix.cons_val_zero]
  apply div_nonneg
  · rw [hax, barycentricNormal_eq_baryNormal, dotProduct_neg]
    change 0 ≤ -(a 0 ⬝ᵥ (a 2 + a 3))
    rw [dotProduct_add, dotProduct_comm (a 0), dotProduct_comm (a 0)]
    linarith
  · rw [resultantSq, ← len_sq]
    positivity

/-- The area-computed frozen angle of every physical row is nonnegative. -/
theorem row_frozen_angle_nonneg {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    0 ≤ areaFrozenAngle v L hL P.ρ P.row.key := by
  have hs := P.row.shape
  cases ho : P.row.owner with
  | c3 => exact row_frozen_angle_nonneg_of_openFeet P (by simp [OpenRowSlot, ho])
  | ordinaryHA => exact row_frozen_angle_nonneg_of_openFeet P (by simp [OpenRowSlot, ho])
  | tieI => exact row_frozen_angle_nonneg_of_openFeet P (by simp [OpenRowSlot, ho])
  | tieK => exact row_frozen_angle_nonneg_of_openFeet P (by simp [OpenRowSlot, ho])
  | ordinaryPlanar => exact (row_frozen_angle_eq_zero_of_planar P (Or.inl ho)).ge
  | capPlanar => exact (row_frozen_angle_eq_zero_of_planar P (Or.inr ho)).ge
  | apex =>
    rw [ho] at hs
    exact row_frozen_angle_nonneg_of_projection P (row_projection_nonneg_of_unit_skew P hs.2.1)

end HearingTetrahedra.Inverse
