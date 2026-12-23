import HearingTetrahedra.TetraGram.Areas
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Dihedral angles, edge lengths and face products

Take the four consistently oriented double-area vectors. The cross product of two such vectors
is the signed sixfold volume times their common edge vector, up to orientation. Taking norms
gives the required sine formula.
-/

noncomputable section

namespace HearingTetrahedra.TetraGram

open Matrix WithLp InnerProductGeometry
open scoped RealInnerProductSpace

/-- The ambient Euclidean three-space of the tetrahedron. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

variable (v : Face → Point)

/-- The length of the edge common to faces `i` and `j`. Its two endpoints are the
vertices outside `{i,j}`. The sum counts both orientations, independently of their order. -/
def edgeLength (i j : Face) : ℝ :=
  (∑ k ∈ ({i, j} : Finset Face)ᶜ, ∑ l ∈ ({i, j} : Finset Face)ᶜ, dist (v k) (v l)) / 2

/-- Opposite vertex labels give the two endpoints of the common edge. -/
theorem edgeLength_eq_dist {i j k l : Face} (hk : k ≠ l)
    (h : ({i, j} : Finset Face)ᶜ = {k, l}) :
    edgeLength v i j = dist (v k) (v l) := by
  rw [edgeLength, h]
  simp only [Finset.sum_pair hk, dist_self, dist_comm (v l) (v k)]
  ring

/-- Interchanging the two faces does not change their common edge length. -/
theorem edgeLength_comm (i j : Face) : edgeLength v i j = edgeLength v j i := by
  unfold edgeLength
  rw [Finset.pair_comm i j]

/-- A simultaneous permutation of faces and opposite vertices preserves incidence. -/
theorem edgeLength_reindex (σ : Equiv.Perm Face) (i j : Face) :
    edgeLength (v ∘ σ) i j = edgeLength v (σ i) (σ j) := by
  have hc : (({i, j} : Finset Face)ᶜ).map σ.toEmbedding = ({σ i, σ j} : Finset Face)ᶜ := by
    ext k
    simp only [Finset.mem_map_equiv, Finset.mem_compl, Finset.mem_insert,
      Finset.mem_singleton, Equiv.symm_apply_eq]
  simp only [edgeLength, ← hc, Finset.sum_map, Equiv.coe_toEmbedding, Function.comp_apply]

/-- A symmetric assertion on two distinct faces follows from the six unordered cases. -/
theorem on_distinct_faces {P : Face → Face → Prop} (hs : ∀ i j, P i j → P j i)
    (h₀₁ : P 0 1) (h₀₂ : P 0 2) (h₀₃ : P 0 3)
    (h₁₂ : P 1 2) (h₁₃ : P 1 3) (h₂₃ : P 2 3) :
    ∀ i j, i ≠ j → P i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | assumption | (apply hs; assumption)

/-- The complement of a pair of distinct indices is another pair of distinct indices. -/
theorem opposite_pair {i j : Face} (hij : i ≠ j) :
    ∃ k l, k ≠ l ∧ ({i, j} : Finset Face)ᶜ = {k, l} := by
  apply Finset.card_eq_two.mp
  rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]

/-- All six common edges of a nondegenerate tetrahedron have positive length. -/
theorem edgeLength_pos (hv : AffineIndependent ℝ v) (i j : Face) (hij : i ≠ j) :
    0 < edgeLength v i j := by
  obtain ⟨k, l, hk, hc⟩ := opposite_pair hij
  rw [edgeLength_eq_dist v hk hc]
  exact dist_pos.mpr (hv.injective.ne hk)

/-- Coordinates of an edge vector based at vertex zero. -/
def side (i : Face) : Fin 3 → ℝ := ofLp (v i - v 0)

/-- Subtracting the two based sides cancels their common origin. -/
private theorem side_difference (i j : Face) : ofLp (v i - v j) = side v i - side v j :=
  congrArg (fun x : Point => ofLp x) (sub_sub_sub_cancel_right (v i) (v j) (v 0)).symm

/-- The scalar triple product of the three edges at vertex zero. -/
def signedContent : ℝ := side v 1 ⬝ᵥ (side v 2 ⨯₃ side v 3)

/-- Euclidean volume, with the orientation of the vertices forgotten. -/
def volume : ℝ := |signedContent v| / 6

/-- The scalar triple product is nonzero exactly on the affinely independent families. -/
theorem signedContent_ne_zero_iff : signedContent v ≠ 0 ↔ AffineIndependent ℝ v := by
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hh : ![side v 1, side v 2, side v 3] =
      e.toLinearMap ∘ ((fun j : {x : Face // x ≠ 0} => v j -ᵥ v 0) ∘
        finSuccAboveEquiv (0 : Face)) := by
    funext i
    fin_cases i <;> rfl
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![side v 1, side v 2, side v 3]
  rw [signedContent, triple_product_eq_det, ← isUnit_iff_ne_zero]
  change IsUnit M.det ↔ AffineIndependent ℝ v
  rw [← M.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  change LinearIndependent ℝ ![side v 1, side v 2, side v 3] ↔ _
  rw [hh, e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective),
    linearIndependent_equiv, affineIndependent_iff_linearIndependent_vsub ℝ v 0]

/-- The three independent edges have nonzero scalar triple product. -/
theorem signedContent_ne_zero (hv : AffineIndependent ℝ v) : signedContent v ≠ 0 :=
  (signedContent_ne_zero_iff v).mpr hv

/-- Nondegeneracy implies strictly positive volume. -/
theorem volume_pos (hv : AffineIndependent ℝ v) : 0 < volume v :=
  div_pos (abs_pos.mpr (signedContent_ne_zero v hv)) (by norm_num)

/-- Oriented cross products of two sides of each face. The four
orientations are simultaneous, all inward or all outward. -/
def faceCross : Face → Fin 3 → ℝ :=
  let x := side v 1
  let y := side v 2
  let z := side v 3
  ![-(y ⨯₃ z + z ⨯₃ x + x ⨯₃ y), y ⨯₃ z, z ⨯₃ x, x ⨯₃ y]

/-- The first cross product is the oriented one on the face opposite vertex zero. -/
theorem faceCross_zero :
    faceCross v 0 = -(ofLp (v 2 - v 1) ⨯₃ ofLp (v 3 - v 1)) := by
  rw [side_difference v 2 1, side_difference v 3 1, LinearMap.map_sub₂,
    map_sub, map_sub, cross_self,
    ← cross_anticomm (side v 1) (side v 2), ← cross_anticomm (side v 3) (side v 1)]
  change -(side v 2 ⨯₃ side v 3 + side v 3 ⨯₃ side v 1 + side v 1 ⨯₃ side v 2) = _
  abel

/-- A normal to the face opposite `i`, of norm twice the face area. -/
def normal (i : Face) : Point := toLp 2 (faceCross v i)

/-- The Euclidean area of the triangular face opposite vertex `i`. -/
def faceArea (i : Face) : ℝ := ‖normal v i‖ / 2

/-- Total surface area of the four faces. -/
def surfaceArea : ℝ := ∑ i, faceArea v i

/-- The interior dihedral angle, supplementary to the angle between like-oriented normals. -/
def dihedral (i j : Face) : ℝ := Real.pi - angle (normal v i) (normal v j)

/-- The six interior dihedral angles paired with the lengths of their own edges. -/
def angleLengthPairs : Multiset (ℝ × ℝ) :=
  edges fun i j => (dihedral v i j, edgeLength v i j)

/-- The orientations of the four faces give a closed sum of area vectors. -/
theorem normal_sum : ∑ i, normal v i = 0 := by
  rw [Fin.sum_univ_four]
  change -(normal v 1 + normal v 2 + normal v 3) + normal v 1 + normal v 2 + normal v 3 = 0
  abel

/-- Each cofactor paired with a based side gives the signed content times
the difference of two vertex indicators. -/
private theorem side_dot_faceCross (i j : Face) :
    side v j ⬝ᵥ faceCross v i = (if i = j then signedContent v else 0) -
      (if i = 0 then signedContent v else 0) := by
  have h₀ : side v 0 = 0 := by simp [side]
  have h₁ : side v 1 ⬝ᵥ (side v 2 ⨯₃ side v 3) = signedContent v := rfl
  have h₂ : side v 2 ⬝ᵥ (side v 3 ⨯₃ side v 1) = signedContent v :=
    (triple_product_permutation _ _ _).symm
  have h₃ : side v 3 ⬝ᵥ (side v 1 ⨯₃ side v 2) = signedContent v :=
    triple_product_permutation _ _ _
  fin_cases i <;> fin_cases j <;>
    simp +decide [faceCross, -cross_anticomm, h₀, h₁, h₂, h₃]

/-- Each normal is perpendicular to its face. Its pairing with a vector from any
point of that face to the opposite vertex has the same sign for all four faces. -/
theorem normal_inner_sub (i j k : Face) :
    ⟪normal v i, v j - v k⟫ = (if i = j then signedContent v else 0) -
      (if i = k then signedContent v else 0) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, normal, ofLp_toLp,
    side_difference, sub_dotProduct, side_dot_faceCross, side_dot_faceCross,
    sub_sub_sub_cancel_right]

/-- Interchanging adjacent faces preserves the interior angle. -/
theorem dihedral_comm (i j : Face) : dihedral v i j = dihedral v j i := by
  unfold dihedral
  rw [angle_comm]

/-- Two consecutive cofactors have cross product equal to the remaining edge
scaled by the scalar triple product. -/
private theorem cross_cofactors (x y z : Fin 3 → ℝ) :
    (y ⨯₃ z) ⨯₃ (z ⨯₃ x) = (x ⬝ᵥ (y ⨯₃ z)) • z := by
  rw [cross_cross_eq_smul_sub_smul, dot_self_cross, zero_smul, sub_zero,
    ← triple_product_permutation x y z]

/-- The fourth cofactor is the negative sum of the others, giving an edge difference. -/
private theorem cross_remaining {a b c x y : Fin 3 → ℝ} {d : ℝ}
    (hab : a ⨯₃ b = d • x) (hca : c ⨯₃ a = d • y) :
    (-(a + b + c)) ⨯₃ a = d • (x - y) := by
  simp only [LinearMap.map_neg₂, LinearMap.map_add₂, cross_self,
    ← cross_anticomm a b, hab, hca, smul_sub]
  abel

/-- The signed cross products at the three faces through vertex zero. -/
private theorem cyclic_cross :
    faceCross v 1 ⨯₃ faceCross v 2 = signedContent v • side v 3 ∧
    faceCross v 2 ⨯₃ faceCross v 3 = signedContent v • side v 1 ∧
    faceCross v 3 ⨯₃ faceCross v 1 = signedContent v • side v 2 := by
  refine ⟨cross_cofactors (side v 1) (side v 2) (side v 3), ?_, ?_⟩
  · rw [signedContent, triple_product_permutation]
    exact cross_cofactors (side v 2) (side v 3) (side v 1)
  · rw [signedContent, triple_product_permutation, triple_product_permutation]
    exact cross_cofactors (side v 3) (side v 1) (side v 2)

/-- From an oriented edge vector to the corresponding common-edge length. -/
private theorem norm_cross_of_edge {i j k l : Face} (hk : k ≠ l)
    (hc : ({i, j} : Finset Face)ᶜ = {k, l})
    (h : faceCross v i ⨯₃ faceCross v j = signedContent v • ofLp (v k - v l)) :
    ‖toLp 2 (faceCross v i ⨯₃ faceCross v j)‖ = |signedContent v| * edgeLength v i j := by
  rw [h, toLp_smul, toLp_ofLp, norm_smul, Real.norm_eq_abs, edgeLength_eq_dist v hk hc,
    dist_eq_norm]

/-- The cross product of the two double-area normals is six times the volume
times the common edge in norm. -/
theorem norm_cross_faces :
    ∀ i j, i ≠ j → ‖toLp 2 (faceCross v i ⨯₃ faceCross v j)‖ =
      |signedContent v| * edgeLength v i j := by
  have hs (i j : Face) (h : ‖toLp 2 (faceCross v i ⨯₃ faceCross v j)‖ =
      |signedContent v| * edgeLength v i j) :
      ‖toLp 2 (faceCross v j ⨯₃ faceCross v i)‖ = |signedContent v| * edgeLength v j i := by
    rw [← cross_anticomm (faceCross v i) (faceCross v j), toLp_neg, norm_neg,
      edgeLength_comm v j i, h]
  obtain ⟨h₁₂, h₂₃, h₃₁⟩ := cyclic_cross v
  have h₀ : faceCross v 0 = -(faceCross v 1 + faceCross v 2 + faceCross v 3) := rfl
  refine on_distinct_faces hs ?_ ?_ ?_ ?_ ?_ ?_
  · refine norm_cross_of_edge v (k := 3) (l := 2) (by decide) (by decide) ?_
    rw [h₀, side_difference]
    exact cross_remaining h₁₂ h₃₁
  · refine norm_cross_of_edge v (k := 1) (l := 3) (by decide) (by decide) ?_
    have h₀' : faceCross v 0 = -(faceCross v 2 + faceCross v 3 + faceCross v 1) := by
      rw [h₀]
      abel
    rw [h₀', side_difference]
    exact cross_remaining h₂₃ h₁₂
  · refine norm_cross_of_edge v (k := 2) (l := 1) (by decide) (by decide) ?_
    have h₀' : faceCross v 0 = -(faceCross v 3 + faceCross v 1 + faceCross v 2) := by
      rw [h₀]
      abel
    rw [h₀', side_difference]
    exact cross_remaining h₃₁ h₂₃
  · exact norm_cross_of_edge v (k := 3) (l := 0) (by decide) (by decide) h₁₂
  · exact hs 3 1 (norm_cross_of_edge v (k := 2) (l := 0) (by decide) (by decide) h₃₁)
  · exact norm_cross_of_edge v (k := 1) (l := 0) (by decide) (by decide) h₂₃

/-- For the edge shared by faces `i` and `j`, the product of their areas times the sine
of the interior dihedral angle equals three halves of the volume times the edge length. -/
theorem faceArea_mul_sin (i j : Face) (hij : i ≠ j) :
    faceArea v i * faceArea v j * Real.sin (dihedral v i j) =
      3 / 2 * volume v * edgeLength v i j := by
  have h := norm_cross_faces v i j hij
  rw [norm_toLp_symm_crossProduct] at h
  rw [faceArea, faceArea, dihedral, Real.sin_pi_sub, volume]
  unfold normal
  linarith only [h]

/-- A nondegenerate tetrahedron has nonzero face products and nonzero dihedral sines. -/
private theorem faceProduct_sin_pos (hv : AffineIndependent ℝ v) (i j : Face) (hij : i ≠ j) :
    0 < faceArea v i * faceArea v j * Real.sin (dihedral v i j) := by
  rw [faceArea_mul_sin v i j hij]
  exact mul_pos (mul_pos (by norm_num) (volume_pos v hv)) (edgeLength_pos v hv i j hij)

/-- All four faces of a nondegenerate tetrahedron have strictly positive area. -/
theorem faceArea_pos (hv : AffineIndependent ℝ v) (i : Face) : 0 < faceArea v i := by
  obtain ⟨j, hj⟩ := exists_ne i
  have h := faceProduct_sin_pos v hv i j hj.symm
  refine lt_of_le_of_ne (div_nonneg (norm_nonneg _) (by norm_num)) ?_
  intro he
  rw [← he, zero_mul, zero_mul] at h
  exact (lt_irrefl _) h

/-- The sine can safely be divided out on every edge of a nondegenerate tetrahedron. -/
theorem sin_dihedral_pos (hv : AffineIndependent ℝ v) (i j : Face) (hij : i ≠ j) :
    0 < Real.sin (dihedral v i j) :=
  pos_of_mul_pos_right (faceProduct_sin_pos v hv i j hij)
    (mul_pos (faceArea_pos v hv i) (faceArea_pos v hv j)).le

/-- The interior dihedral angles lie strictly between zero and π. -/
theorem dihedral_mem_Ioo (hv : AffineIndependent ℝ v) (i j : Face) (hij : i ≠ j) :
    dihedral v i j ∈ Set.Ioo 0 Real.pi := by
  have hs := sin_dihedral_pos v hv i j hij
  have h₀ : 0 ≤ dihedral v i j := sub_nonneg.mpr (angle_le_pi _ _)
  have hπ : dihedral v i j ≤ Real.pi := sub_le_self _ (angle_nonneg _ _)
  constructor
  · exact h₀.lt_of_ne (fun h => hs.ne' (by rw [← h, Real.sin_zero]))
  · exact hπ.lt_of_ne (fun h => hs.ne' (by rw [h, Real.sin_pi]))

/-- The matched angle, length and volume recover the area product on that edge. -/
theorem faceArea_product (hv : AffineIndependent ℝ v) (i j : Face) (hij : i ≠ j) :
    faceArea v i * faceArea v j =
      3 / 2 * volume v * edgeLength v i j / Real.sin (dihedral v i j) :=
  (eq_div_iff (sin_dihedral_pos v hv i j hij).ne').mpr (faceArea_mul_sin v i j hij)

end HearingTetrahedra.TetraGram
