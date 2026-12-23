import HearingTetrahedra.TetraGram.Geometry

/-!
# Volume from oriented face areas

The absolute value of the scalar triple product of three oriented area vectors is nine halves of
the squared tetrahedral volume, including degenerate tetrahedra.
-/

noncomputable section

namespace HearingTetrahedra.AreaNormals

open Matrix TetraGram

/-- The oriented face-area vector is half the oriented cross product. -/
def areaVector (w : Face → Point) (i : Face) : Fin 3 → ℝ :=
  (2 : ℝ)⁻¹ • faceCross w i

/-- Interchanging the last two arguments preserves the magnitude of the scalar triple product. -/
private theorem abs_det_swap_last (a b c : Fin 3 → ℝ) :
    |a ⬝ᵥ (b ⨯₃ c)| = |a ⬝ᵥ (c ⨯₃ b)| := by
  rw [← cross_anticomm b c, dotProduct_neg, abs_neg]

/-- Interchanging the first two arguments also preserves the determinant magnitude. -/
private theorem abs_det_swap_first (a b c : Fin 3 → ℝ) :
    |a ⬝ᵥ (b ⨯₃ c)| = |b ⬝ᵥ (a ⨯₃ c)| := by
  rw [triple_product_permutation a b c, abs_det_swap_last b c a]

/-- Replacing one vector by the negative sum leaves the absolute determinant invariant. -/
private theorem abs_det_neg_sum (a b c : Fin 3 → ℝ) :
    |(-(a + b + c)) ⬝ᵥ (a ⨯₃ b)| = |a ⬝ᵥ (b ⨯₃ c)| := by
  simp only [neg_dotProduct, abs_neg, add_dotProduct, dot_self_cross, dot_cross_self, zero_add]
  rw [triple_product_permutation c a b]

/-- The three cofactors of the edges based at vertex zero have determinant equal
to the square of the signed content. -/
private theorem faceCross_det_base (w : Face → Point) :
    |faceCross w 1 ⬝ᵥ (faceCross w 2 ⨯₃ faceCross w 3)| = signedContent w ^ 2 := by
  change |(side w 2 ⨯₃ side w 3) ⬝ᵥ
    ((side w 3 ⨯₃ side w 1) ⨯₃ (side w 1 ⨯₃ side w 2))| = _
  rw [cross_cross_eq_smul_sub_smul, dot_self_cross, zero_smul, sub_zero,
    dotProduct_smul, dotProduct_comm (side w 2 ⨯₃ side w 3) (side w 1)]
  rw [← triple_product_permutation (side w 2) (side w 3) (side w 1),
    ← triple_product_permutation (side w 1) (side w 2) (side w 3)]
  change |signedContent w * signedContent w| = signedContent w ^ 2
  rw [abs_mul_self, pow_two]

/-- Any increasing triple of distinct face indices has the same determinant magnitude,
by the negative-sum relation among the four cofactor vectors. -/
private theorem faceCross_det_ordered (w : Face → Point) {i j k : Face}
    (hij : i < j) (hjk : j < k) :
    |faceCross w i ⬝ᵥ (faceCross w j ⨯₃ faceCross w k)| = signedContent w ^ 2 := by
  have hbase := faceCross_det_base w
  have hzero : faceCross w 0 = -(faceCross w 1 + faceCross w 2 + faceCross w 3) := rfl
  have hzero' : faceCross w 0 = -(faceCross w 2 + faceCross w 3 + faceCross w 1) := by
    rw [hzero]
    abel
  have hzero'' : faceCross w 0 = -(faceCross w 3 + faceCross w 1 + faceCross w 2) := by
    rw [hzero]
    abel
  have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
      (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by
    have h₁ : i.val < j.val := hij
    have h₂ : j.val < k.val := hjk
    have h₃ : k.val < 4 := k.isLt
    simp only [Fin.ext_iff]
    change (i.val = 0 ∧ j.val = 1 ∧ k.val = 2) ∨ (i.val = 0 ∧ j.val = 1 ∧ k.val = 3) ∨
      (i.val = 0 ∧ j.val = 2 ∧ k.val = 3) ∨ (i.val = 1 ∧ j.val = 2 ∧ k.val = 3)
    omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [hzero, abs_det_neg_sum, hbase]
  · rw [abs_det_swap_last (faceCross w 0) (faceCross w 1) (faceCross w 3), hzero'',
      abs_det_neg_sum,
      triple_product_permutation (faceCross w 3) (faceCross w 1) (faceCross w 2), hbase]
  · rw [hzero', abs_det_neg_sum,
      ← triple_product_permutation (faceCross w 1) (faceCross w 2) (faceCross w 3), hbase]
  · exact hbase

/-- The absolute value of the determinant of any three distinct double-area vectors
is the square of the signed content. -/
private theorem faceCross_det (w : Face → Point) {i j k : Face}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |faceCross w i ⬝ᵥ (faceCross w j ⨯₃ faceCross w k)| = signedContent w ^ 2 := by
  rcases lt_or_gt_of_ne hij with hij' | hji
  · rcases lt_or_gt_of_ne hjk with hjk' | hkj
    · exact faceCross_det_ordered w hij' hjk'
    · rcases lt_or_gt_of_ne hik with hik' | hki
      · rw [abs_det_swap_last (faceCross w i) (faceCross w j) (faceCross w k)]
        exact faceCross_det_ordered w hik' hkj
      · rw [← triple_product_permutation (faceCross w k) (faceCross w i) (faceCross w j)]
        exact faceCross_det_ordered w hki hij'
  · rcases lt_or_gt_of_ne hik with hik' | hki
    · rw [abs_det_swap_first (faceCross w i) (faceCross w j) (faceCross w k)]
      exact faceCross_det_ordered w hji hik'
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj
      · rw [triple_product_permutation (faceCross w i) (faceCross w j) (faceCross w k)]
        exact faceCross_det_ordered w hjk' hki
      · rw [abs_det_swap_first (faceCross w i) (faceCross w j) (faceCross w k),
          abs_det_swap_last (faceCross w j) (faceCross w i) (faceCross w k),
          ← abs_det_swap_first (faceCross w k) (faceCross w j) (faceCross w i)]
        exact faceCross_det_ordered w hkj hji

/-- Any three distinct oriented area vectors have absolute determinant equal to
nine halves of the squared tetrahedral volume. -/
theorem areaVector_det (w : Face → Point) {i j k : Face}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |areaVector w i ⬝ᵥ (areaVector w j ⨯₃ areaVector w k)| = 9 * volume w ^ 2 / 2 := by
  unfold areaVector
  rw [LinearMap.map_smul₂, map_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  rw [faceCross_det w hij hik hjk, volume, div_pow, ← abs_pow, abs_sq]
  ring

end HearingTetrahedra.AreaNormals
