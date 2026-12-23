import HearingTetrahedra.Wave.RowEvaluation.RetracedFeet

/-!
# The half-turn at the mirror edge

Two orthogonal faces generate a group of four isometries. The product of the two reflections is
the half-turn about the edge. It turns the ray along the perpendicular around, and no other
element of the group does this.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.OrbitCover
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The product of the two reflections. -/
def turnElement : (WaveModel.image 1).images.Element := (DihedralGroup.r 1 : DihedralGroup (1 + 1))

/-- The half-turn about the edge of a placed quadrant. -/
def halfTurn (e : Point ≃ᵃⁱ[ℝ] Point) : Point ≃ᵃⁱ[ℝ] Point :=
  imageMotion (WaveModel.image 1).images e turnElement

/-- The image motion in coordinates. -/
theorem apply_imageMotion (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point) (g : I.Element) (z : Point) :
    e (imageMotion I e g z) = I.action g (e z) :=
  e.apply_symm_apply _

/-- The rotation by the angle `π`. -/
theorem rotation_two (z : ℂ) : DihedralPlane.action (1 + 1) (DihedralGroup.r 1) z = -z := by
  have h1 : DihedralPlane.angleHom (1 + 1) 1 = ((Real.pi : ℝ) : Real.Angle) := by
    have h2 := DihedralPlane.angleHom_intCast (1 + 1) 1
    rw [Int.cast_one, Int.cast_one, mul_one] at h2
    rw [h2]
    congr 1
    push_cast
    ring
  change DihedralPlane.rotation (1 + 1) 1 z = -z
  rw [DihedralPlane.rotation, h1, _root_.rotation_apply, Real.Angle.toCircle_coe, Circle.coe_exp,
    Complex.exp_pi_mul_I, neg_one_mul]

/-- The half-turn in coordinates. -/
theorem halfTurn_coords (e : Point ≃ᵃⁱ[ℝ] Point) (z : Point) :
    e (halfTurn e z) 0 = -e z 0 ∧ e (halfTurn e z) 1 = -e z 1 ∧ e (halfTurn e z) 2 = e z 2 := by
  have h1 : e (halfTurn e z) =
      spaceIsometry (DihedralPlane.action (1 + 1) (DihedralGroup.r 1)) (e z) :=
    apply_imageMotion _ e turnElement z
  have h2 := planePart_space (DihedralPlane.action (1 + 1) (DihedralGroup.r 1)) (e z)
  rw [← h1, rotation_two] at h2
  have h3 (x : Point) : (planePart x).re = x 0 ∧ (planePart x).im = x 1 := by simp [planePart]
  refine ⟨?_, ?_, ?_⟩
  · rw [← (h3 _).1, h2, Complex.neg_re, (h3 _).1]
  · rw [← (h3 _).2, h2, Complex.neg_im, (h3 _).2]
  · rw [h1]
    rfl

/-- The sign of the half-turn is one. -/
theorem sign_turnElement : imageSign (WaveModel.image 1).images turnElement = 1 := by
  have h1 : (WaveModel.image 1).images.sign turnElement = 1 := rfl
  rw [imageSign, h1]
  simp

/-- Two elements with the same image of a point differ by an element that fixes the point. -/
theorem action_inv_mul {n : ℕ} [NeZero n] {a b : DihedralGroup n} {p : ℂ}
    (h : DihedralPlane.action n a p = DihedralPlane.action n b p) :
    DihedralPlane.action n (b⁻¹ * a) p = p := by
  rw [map_mul, map_inv]
  change (DihedralPlane.action n b).symm (DihedralPlane.action n a p) = p
  rw [h, LinearIsometryEquiv.symm_apply_apply]

/-- The images of an interior point of the quadrant are different. -/
theorem image_ne {e : Point ≃ᵃⁱ[ℝ] Point} {z : Point}
    (hz : e z ∈ (WaveModel.image 1).images.chamber) {h g : (WaveModel.image 1).images.Element}
    (hne : h ≠ g) : imageMotion (WaveModel.image 1).images e h z ≠
      imageMotion (WaveModel.image 1).images e g z := by
  intro heq
  apply hne
  have h1 := congrArg e heq
  rw [apply_imageMotion, apply_imageMotion] at h1
  have h2 (a : DihedralGroup (1 + 1)) : planePart ((WaveModel.image 1).images.action a (e z)) =
      DihedralPlane.action (1 + 1) a (planePart (e z)) := planePart_space _ _
  have h3 := (h2 h).symm.trans ((congrArg planePart h1).trans (h2 g))
  have h4 := action_inv_mul h3
  exact (inv_mul_eq_one.mp (eq_one_of_apply_eq_self 1 hz h4)).symm

namespace RetracedFeet

variable {v : Fin 4 → Point} {i j k l : Face} {A B d : Point} {row : Row} {L : ℝ}
  {e e' : Point ≃ᵃⁱ[ℝ] Point} {φ c : ℝ} {ε : Point}
  (F : RetracedFeet v i j k l A B d row L e e' φ c ε)

include F

/-- The mirror edge is orthogonal to the perpendicular. -/
theorem inner_dir : ⟪ε, d⟫ = 0 := by
  rw [real_inner_comm, ← e.linearIsometryEquiv.inner_map_map, F.ray, inner_azimuthVector, F.skew.1]

/-- The half-turn as a formula. -/
theorem halfTurn_eq (z : Point) :
    halfTurn e' z = B + ((2 * ⟪ε, z - B⟫) • ε - (z - B)) := by
  apply e'.injective
  obtain ⟨h1, h2, h3⟩ := halfTurn_coords e' z
  have h4 : e' (B + ((2 * ⟪ε, z - B⟫) • ε - (z - B))) =
      (2 * ⟪ε, z - B⟫) • e'.linearIsometryEquiv ε - e' z := by
    rw [F.passive.apply (B + _), add_sub_cancel_left, map_sub, map_smul, ← F.passive.apply]
  have h5 : (2 * ⟪ε, z - B⟫) • e'.linearIsometryEquiv ε = (2 * e' z 2) • edgeAxis := by
    rw [← e'.linearIsometryEquiv.inner_map_map, ← F.passive.apply]
    rcases F.edge with h | h
    · rw [h, inner_edgeAxis]
    · rw [h, inner_neg_left, inner_edgeAxis]
      module
  rw [h4, h5]
  ext m
  fin_cases m
  · simp [h1, edgeAxis]
  · simp [h2, edgeAxis]
  · simp only [Fin.reduceFinMk, h3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, edgeAxis,
      PiLp.single_apply, if_true]
    ring

/-- The half-turn turns the line of the perpendicular around. -/
theorem halfTurn_line (T : ℝ) : halfTurn e' (A + T • d) = A + (L - T) • d := by
  have h1 : A + T • d - B = (T - L / 2) • d := by
    rw [F.direction]
    module
  rw [F.halfTurn_eq, h1, real_inner_smul_right, F.inner_dir, F.direction]
  module

/-- The half-turn in the coordinates of the active edge. -/
theorem isHalfTurn : IsHalfTurn e φ row.key.skew c L (halfTurn e') := by
  intro z
  obtain ⟨h1, h2, h3⟩ := F.skew
  have hB : e.linearIsometryEquiv (B - A) = (L / 2) • azimuthVector φ := by
    rw [F.direction, add_sub_cancel_left, map_smul, F.ray]
  obtain ⟨b1, b2, b3⟩ := azimuthVector_parts φ (L / 2)
  have h4 : z - B = (z - A) - (B - A) := by abel
  have hs : ⟪ε, z - B⟫ = -row.key.skew * angularPart φ (e z) + c * e z 2 := by
    have h5 (w : Point) : ⟪ε, w⟫ = -row.key.skew * angularPart φ (e.linearIsometryEquiv w) +
        c * e.linearIsometryEquiv w 2 := by
      rw [← e.linearIsometryEquiv.inner_map_map]
      have h6 (x y : Point) : ⟪x, y⟫ = radialPart φ x * radialPart φ y +
          angularPart φ x * angularPart φ y + x 2 * y 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [RCLike.inner_apply, conj_trivial, radialPart, angularPart]
        linear_combination -(x 0 * y 0 + x 1 * y 1) * Real.sin_sq_add_cos_sq φ
      rw [h6, h1, h2, h3]
      ring
    rw [h4, inner_sub_right, h5, h5, hB, b2, b3, ← F.active.apply]
    ring
  have h5 : e (halfTurn e' z) = 0 + ((2 : ℝ) • (L / 2) • azimuthVector φ +
      ((2 * ⟪ε, z - B⟫) • e.linearIsometryEquiv ε + (-1 : ℝ) • e z)) := by
    have h6 : halfTurn e' z - A = (2 : ℝ) • (B - A) +
        ((2 * ⟪ε, z - B⟫) • ε + (-1 : ℝ) • (z - A)) := by
      rw [F.halfTurn_eq]
      module
    rw [F.active.apply (halfTurn e' z), h6, map_add, map_add, map_smul, map_smul, map_smul, hB,
      ← F.active.apply, zero_add]
  obtain ⟨p1, p2, p3⟩ := parts_add_smul φ 0 ((L / 2) • azimuthVector φ)
    (e.linearIsometryEquiv ε) (e z) 2 (2 * ⟪ε, z - B⟫) (-1)
  rw [← h5] at p1 p2 p3
  rw [p1, p2, p3, b1, b2, b3, h1, h2, h3, hs]
  have z1 : radialPart φ (0 : Point) = 0 := by simp [radialPart]
  have z2 : angularPart φ (0 : Point) = 0 := by simp [angularPart]
  have z3 : (0 : Point) 2 = 0 := rfl
  rw [z1, z2, z3]
  exact ⟨by ring, by ring, by ring⟩

end RetracedFeet

end HearingTetrahedra.Wave.RowEvaluation
