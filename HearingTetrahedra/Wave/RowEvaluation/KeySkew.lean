import HearingTetrahedra.Inverse.PhysicalAssignment
import HearingTetrahedra.FirstActive.Scale
import HearingTetrahedra.Wave.FirstArrival.OrdinaryClockBridge

/-!
# The skew of a row

The skew of the key of a row is the sine of the angle between the two edges that carry the feet.
-/

noncomputable section

open Matrix WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Rigidity HearingTetrahedra.ActiveRow.Geometry
open HearingTetrahedra.AreaNormals
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A cross product is parallel to a unit vector that is orthogonal to both factors. -/
theorem cross_parallel {A X Y : Vec} (hA : A ⬝ᵥ A = 1) (hX : A ⬝ᵥ X = 0) (hY : A ⬝ᵥ Y = 0) :
    X ⨯₃ Y = (A ⬝ᵥ (X ⨯₃ Y)) • A := by
  rw [vec3_dotProduct] at hA hX hY
  ext i
  simp only [vec3_dotProduct, Pi.smul_apply, smul_eq_mul, cross_apply]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val]
    linear_combination -(X 1 * Y 2 - X 2 * Y 1) * hA + (-A 1 * X 2 + A 2 * X 1) * hY +
      (A 1 * Y 2 - A 2 * Y 1) * hX
  · simp only [Fin.mk_one, Matrix.cons_val]
    linear_combination -(X 2 * Y 0 - X 0 * Y 2) * hA + (-A 2 * X 0 + A 0 * X 2) * hY +
      (A 2 * Y 0 - A 0 * Y 2) * hX
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    linear_combination -(X 0 * Y 1 - X 1 * Y 0) * hA + (-A 0 * X 1 + A 1 * X 0) * hY +
      (A 0 * Y 1 - A 1 * Y 0) * hX

/-- The skew of four normals in terms of unit vectors of the two edges. -/
theorem edgeSkew_sq {A B X Y Z W : Vec} (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1) (h1 : A ⬝ᵥ X = 0)
    (h2 : A ⬝ᵥ Y = 0) (h3 : B ⬝ᵥ Z = 0) (h4 : B ⬝ᵥ W = 0) (h0 : edgeSkew X Y Z W ≠ 0) :
    edgeSkew X Y Z W ^ 2 = 1 - (A ⬝ᵥ B) ^ 2 := by
  have h5 := cross_parallel hA h1 h2
  have h6 := cross_parallel hB h3 h4
  set a := A ⬝ᵥ (X ⨯₃ Y)
  set b := B ⬝ᵥ (Z ⨯₃ W)
  have h7 : len (X ⨯₃ Y) * len (Z ⨯₃ W) ≠ 0 := by
    intro h
    exact h0 (by rw [edgeSkew, h, div_zero])
  have h8 : len (X ⨯₃ Y) ^ 2 = a ^ 2 := by
    rw [len_sq, h5, smul_dotProduct, dotProduct_smul, hA, smul_eq_mul, smul_eq_mul]
    ring
  have h9 : len (Z ⨯₃ W) ^ 2 = b ^ 2 := by
    rw [len_sq, h6, smul_dotProduct, dotProduct_smul, hB, smul_eq_mul, smul_eq_mul]
    ring
  have h10 : len ((X ⨯₃ Y) ⨯₃ (Z ⨯₃ W)) ^ 2 = a ^ 2 * b ^ 2 * (1 - (A ⬝ᵥ B) ^ 2) := by
    rw [len_sq, cross_dot_cross, h5, h6]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hA, hB, dotProduct_comm B A]
    ring
  have h11 : a ^ 2 * b ^ 2 ≠ 0 := by
    rw [← h8, ← h9, ← mul_pow]
    exact pow_ne_zero _ h7
  rw [edgeSkew, div_pow, mul_pow, h8, h9, h10, mul_div_cancel_left₀ _ h11]

/-- **The skew of a row.** Here `a` and `b` are unit vectors on the edge of the first two faces and
on the edge of the last two faces. -/
theorem row_skew_sq {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (P : PhysicalRow v hv L hL) {a b : Point} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h0 : ⟪grad v (P.ρ 0), a⟫ = 0) (h1 : ⟪grad v (P.ρ 1), a⟫ = 0)
    (h2 : ⟪grad v (P.ρ 2), b⟫ = 0) (h3 : ⟪grad v (P.ρ 3), b⟫ = 0) :
    P.row.key.skew ^ 2 = 1 - ⟪a, b⟫ ^ 2 := by
  have hwi := affineIndependent_periodVertices hv L hL
  have hN (m : Face) : baryNormal (periodVertices v L hL) m = ofLp (-((L / 2) • grad v m)) := by
    have h4 : grad (periodVertices v L hL) m = (2 / L)⁻¹ • grad v m :=
      HearingTetrahedra.FirstActive.grad_smul v hv (by positivity) m
    rw [inv_div] at h4
    rw [Wave.FirstArrival.baryNormal_eq_outwardGradient _ hwi, CumulativeOrders.outwardGradient, h4]
  have hdot (x y : Point) : ofLp x ⬝ᵥ ofLp y = ⟪x, y⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three, vec3_dotProduct]
    simp [mul_comm]
  have horth {x : Point} {m : Face} (h : ⟪grad v m, x⟫ = 0) :
      ofLp x ⬝ᵥ baryNormal (periodVertices v L hL) m = 0 := by
    rw [hN, hdot, inner_neg_right, real_inner_smul_right, real_inner_comm, h, mul_zero, neg_zero]
  have hunit {x : Point} (h : ‖x‖ = 1) : ofLp x ⬝ᵥ ofLp x = 1 := by
    rw [hdot, real_inner_self_eq_norm_sq, h, one_pow]
  have hkey : P.row.key.skew = edgeSkew (baryNormal (periodVertices v L hL) (P.ρ 0))
      (baryNormal (periodVertices v L hL) (P.ρ 1)) (baryNormal (periodVertices v L hL) (P.ρ 2))
        (baryNormal (periodVertices v L hL) (P.ρ 3)) := by
    rw [P.key_computed]
    rfl
  have hne := P.row.key.skewPos.ne'
  rw [hkey] at hne ⊢
  rw [edgeSkew_sq (hunit ha) (hunit hb) (horth h0) (horth h1) (horth h2) (horth h3) hne, hdot]

end HearingTetrahedra.Wave.RowEvaluation
