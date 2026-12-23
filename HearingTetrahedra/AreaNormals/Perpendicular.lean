import HearingTetrahedra.AreaNormals.Chart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Opposite-edge perpendiculars and signed tilts

The perpendicular direction between the two edges of an opposite partition is determined by the
sum of its two incident area vectors, with sign fixed by the open feet.
-/

noncomputable section

namespace HearingTetrahedra.AreaNormals

open Matrix WithLp
open scoped RealInnerProductSpace

/-- Euclidean length of a Cartesian vector. -/
def len (A : Vec) : ℝ := Real.sqrt (A ⬝ᵥ A)

/-- The length agrees with the Euclidean-space norm. -/
theorem len_eq_norm (A : Vec) : len A = ‖toLp 2 A‖ := by
  rw [len, norm_eq_sqrt_real_inner, EuclideanSpace.inner_toLp_toLp, star_trivial]

/-- The square of the length is the scalar product with itself. -/
theorem len_sq (A : Vec) : len A ^ 2 = A ⬝ᵥ A := by
  rw [len_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]

/-- Cartesian length is nonnegative. -/
theorem len_nonneg (A : Vec) : 0 ≤ len A := Real.sqrt_nonneg _

/-- A nonzero Cartesian vector has strictly positive Euclidean length. -/
theorem len_pos {A : Vec} (h : A ≠ 0) : 0 < len A := by
  apply lt_of_le_of_ne (len_nonneg A)
  intro he
  apply h
  apply dotProduct_self_eq_zero.mp
  rw [← len_sq, ← he]
  norm_num

/-- Simultaneous reversal of direction preserves length. -/
private theorem len_neg (A : Vec) : len (-A) = len A := by
  rw [len, len, neg_dotProduct_neg]

/-- Cauchy–Schwarz bounds the normalized scalar product for all vectors. -/
private theorem abs_normalized_dot_le_one (A B : Vec) :
    |(A ⬝ᵥ B) / (len A * len B)| ≤ 1 := by
  have h := abs_real_inner_div_norm_mul_norm_le_one (toLp 2 A) (toLp 2 B)
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm B A] at h
  simpa only [len_eq_norm] using h

/-- Interior opening between faces with consistently oriented area vectors. -/
def opening (A B : Vec) : ℝ := Real.arccos (-(A ⬝ᵥ B) / (len A * len B))

/-- The tilt from the face of area vector `A` toward the opposite edge. -/
def tilt (A B : Vec) : ℝ := Real.arcsin ((A ⬝ᵥ (A + B)) / (len A * len (A + B)))

/-- The interior opening has cosine equal to the negative normalized scalar product. -/
theorem cos_opening (A B : Vec) :
    Real.cos (opening A B) = -(A ⬝ᵥ B) / (len A * len B) := by
  have h : |-(A ⬝ᵥ B) / (len A * len B)| ≤ 1 := by
    rw [abs_div, abs_neg, ← abs_div]
    exact abs_normalized_dot_le_one A B
  exact Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2

/-- Reversing both area vectors preserves the signed tilt. -/
theorem tilt_neg (A B : Vec) : tilt (-A) (-B) = tilt A B := by
  simp only [tilt, ← neg_add, neg_dotProduct_neg, len_neg]

/-- For four balanced area vectors, the cross product of the two opposite-edge
directions is a scalar multiple of the sum of either incident pair. -/
theorem opposite_cross {A B C D : Vec} (h : A + B + C + D = 0) :
    (A ⨯₃ B) ⨯₃ (C ⨯₃ D) = (A ⬝ᵥ (B ⨯₃ C)) • (A + B) := by
  have hD : D = -(A + B + C) := eq_neg_of_add_eq_zero_right h
  have hCD : C + D = -(A + B) := eq_neg_of_add_eq_zero_right (by
    simpa only [← add_assoc] using h)
  have hc : C ⬝ᵥ (A ⨯₃ B) = A ⬝ᵥ (B ⨯₃ C) := triple_product_permutation C A B
  have hd : (A ⨯₃ B) ⬝ᵥ D = -(A ⬝ᵥ (B ⨯₃ C)) := by
    rw [dotProduct_comm (A ⨯₃ B) D, hD]
    simp only [neg_dotProduct, add_dotProduct, dot_self_cross, dot_cross_self, zero_add, hc]
  rw [cross_cross_eq_smul_sub_smul', hd, hc]
  calc
    _ = -((A ⬝ᵥ (B ⨯₃ C)) • (C + D)) := by
      rw [smul_add, neg_smul]
      abel
    _ = _ := by rw [hCD, smul_neg, neg_neg]

/-- Orthogonality to two vectors with nonzero cross product forces a vector to
lie along that cross product. -/
private theorem perpendicular_multiple {X Y U : Vec} (hXY : X ⨯₃ Y ≠ 0)
    (hx : U ⬝ᵥ X = 0) (hy : U ⬝ᵥ Y = 0) : ∃ q : ℝ, q • (X ⨯₃ Y) = U := by
  have he : X ⨯₃ Y ⨯₃ U = 0 := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm X, dotProduct_comm Y, hx, hy,
      zero_smul, zero_smul, sub_zero]
  exact not_forall_not.mp fun hh =>
    crossProduct_ne_zero_iff_linearIndependent.mpr
      ((LinearIndependent.pair_iff' hXY).mpr hh) he

/-- A unit perpendicular directed into both incident faces is the normalized
negative sum of their area vectors. Its angle to the incident face is the signed tilt. -/
theorem signed_tilt {A B C D U : Vec}
    (hbal : A + B + C + D = 0) (hdet : A ⬝ᵥ (B ⨯₃ C) ≠ 0)
    (hunit : U ⬝ᵥ U = 1) (hx : U ⬝ᵥ (A ⨯₃ B) = 0) (hy : U ⬝ᵥ (C ⨯₃ D) = 0)
    (ha : U ⬝ᵥ A < 0) (hb : U ⬝ᵥ B < 0) :
    U = -(len (A + B))⁻¹ • (A + B) ∧ Real.arcsin (-(A ⬝ᵥ U) / len A) = tilt A B := by
  have hsum : U ⬝ᵥ (A + B) < 0 := by
    rw [dotProduct_add]
    exact add_neg ha hb
  have hsum_ne : A + B ≠ 0 := by
    intro he
    rw [he, dotProduct_zero] at hsum
    exact (lt_irrefl _) hsum
  have hlen := len_pos hsum_ne
  have hcross : (A ⨯₃ B) ⨯₃ (C ⨯₃ D) ≠ 0 := by
    rw [opposite_cross hbal]
    exact smul_ne_zero hdet hsum_ne
  obtain ⟨a, he⟩ := perpendicular_multiple hcross hx hy
  rw [opposite_cross hbal, smul_smul] at he
  let q := a * (A ⬝ᵥ (B ⨯₃ C))
  have hq : q • (A + B) = U := he
  have hq_neg : q < 0 := by
    rw [← hq, smul_dotProduct, smul_eq_mul, ← len_sq] at hsum
    exact neg_of_mul_neg_left hsum (sq_nonneg _)
  have hs : q ^ 2 * len (A + B) ^ 2 = 1 := by
    calc
      q ^ 2 * len (A + B) ^ 2 = (q • (A + B)) ⬝ᵥ (q • (A + B)) := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, len_sq]
        ring
      _ = 1 := by simpa only [hq] using hunit
  have hprod : (q * len (A + B)) ^ 2 = 1 := by rw [mul_pow, hs]
  have hprod_neg : q * len (A + B) < 0 := mul_neg_of_neg_of_pos hq_neg hlen
  have hprod_eq : q * len (A + B) = -1 := by
    rcases sq_eq_one_iff.mp hprod with h | h
    · linarith only [h, hprod_neg]
    · exact h
  have hq_eq : q = -(len (A + B))⁻¹ := by
    apply mul_right_cancel₀ hlen.ne'
    rw [hprod_eq, neg_mul, inv_mul_cancel₀ hlen.ne']
  have hU : U = -(len (A + B))⁻¹ • (A + B) := by
    rw [← hq, hq_eq]
  refine ⟨hU, ?_⟩
  rw [hU, dotProduct_smul, smul_eq_mul, tilt, neg_mul, neg_neg]
  congr 1
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end HearingTetrahedra.AreaNormals
