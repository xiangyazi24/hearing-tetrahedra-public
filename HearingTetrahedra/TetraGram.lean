import HearingTetrahedra.TetraGram.Geometry
import HearingTetrahedra.TetraGram.Matrix
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Reconstruction of a tetrahedron from six angle–length pairs

Reconstruction from data labelled by the areas. Equal volume, total area and the multiset of six
paired observations suffice. First recover the Gram matrix of unit face normals and the face
areas up to a simultaneous permutation. The matched lengths then give an isometry of the ambient
Euclidean space taking one closed tetrahedron onto the other.

For the five-pair reconstruction lemma, the unique four-cycle condition
recovers the missing sixth pair and the surface area.

Dividing the weighted matrix by volume also gives a version of each
congruence theorem using only the paired observations. The row sums
determine the sum of the four areas divided by the square root of volume.
-/

noncomputable section

namespace HearingTetrahedra.TetraGram

open InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace

variable (v : Face → Point)

/-- The Gram matrix of the four consistently oriented unit face normals. -/
def normalGram : Matrix Face Face ℝ :=
  Matrix.of fun i j => ⟪normalize (normal v i), normalize (normal v j)⟫

/-- A triangular face with positive area has a nonzero normal. -/
theorem normal_ne_zero (hv : AffineIndependent ℝ v) (i : Face) : normal v i ≠ 0 := by
  intro h
  have hp := faceArea_pos v hv i
  rw [faceArea, h, norm_zero, zero_div] at hp
  exact (lt_irrefl _) hp

/-- The inner product of two unit normals is the negative cosine of the interior angle. -/
theorem normalGram_eq_neg_cos (hv : AffineIndependent ℝ v) (i j : Face) :
    normalGram v i j = -Real.cos (dihedral v i j) := by
  rw [normalGram, Matrix.of_apply, inner_eq_cos_angle_of_norm_eq_one
    (norm_normalize (normal_ne_zero v hv i)) (norm_normalize (normal_ne_zero v hv j)),
    angle_normalize_left, angle_normalize_right, dihedral, Real.cos_pi_sub, neg_neg]

/-- The Gram matrix weighted by face areas has zero row sums. -/
def areaGram (hv : AffineIndependent ℝ v) : FaceGram where
  area := faceArea v
  gram i j := ⟪normal v i, normal v j⟫ / 4
  pos := faceArea_pos v hv
  symm i j := by rw [real_inner_comm]
  diag i := by
    rw [real_inner_self_eq_norm_sq, faceArea]
    ring
  balance i := by
    rw [← Finset.sum_div, ← inner_sum, normal_sum, inner_zero_right, zero_div]

/-- The weighted matrix has the product of the two areas times the unit-normal entry. -/
theorem areaGram_entry (hv : AffineIndependent ℝ v) (i j : Face) :
    (areaGram v hv).gram i j = faceArea v i * faceArea v j * normalGram v i j := by
  change ⟪normal v i, normal v j⟫ / 4 = _
  rw [normalGram_eq_neg_cos v hv, dihedral, Real.cos_pi_sub, neg_neg, faceArea, faceArea,
    ← cos_angle_mul_norm_mul_norm]
  ring

/-- The area product and weighted Gram entry computed from one observed angle and length. -/
def edgeObservation (V : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let p := 3 / 2 * V * q.2 / Real.sin q.1
  (p, p * -Real.cos q.1)

/-- An angle and its own edge length recover the corresponding weighted entry. -/
theorem edgeObservation_eq (hv : AffineIndependent ℝ v) (i j : Face) (hij : i ≠ j) :
    edgeObservation (volume v) (dihedral v i j, edgeLength v i j) =
      (faceArea v i * faceArea v j, (areaGram v hv).gram i j) := by
  rw [areaGram_entry, normalGram_eq_neg_cos v hv, faceArea_product v hv i j hij]
  rfl

/-- Edge multisets depend only on values at distinct indices. -/
private theorem edges_congr {α : Type*} {f g : Face → Face → α}
    (h : ∀ i j, i ≠ j → f i j = g i j) : edges f = edges g := by
  simp only [edges, h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide),
    h 1 2 (by decide), h 1 3 (by decide), h 2 3 (by decide)]

variable {v w : Face → Point}

/-- A Gram alignment matches the interior angles because cosine is injective on [0, π]. -/
theorem dihedral_eq_of_gram (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    {i j k l : Face} (h : normalGram v i j = normalGram w k l) :
    dihedral v i j = dihedral w k l := by
  rw [normalGram_eq_neg_cos v hv, normalGram_eq_neg_cos w hw, neg_inj] at h
  refine Real.injOn_cos ?_ ?_ h
  · exact ⟨sub_nonneg.mpr (angle_le_pi _ _), sub_le_self _ (angle_nonneg _ _)⟩
  · exact ⟨sub_nonneg.mpr (angle_le_pi _ _), sub_le_self _ (angle_nonneg _ _)⟩

/-- The permutation matching the edges at face intersections also matches the
distances between the oppositely labelled vertices. -/
theorem distances_of_edgeLengths (σ : Equiv.Perm Face)
    (hl : ∀ i j, i ≠ j → edgeLength v i j = edgeLength w (σ i) (σ j)) :
    ∀ k l, dist (v k) (v l) = dist ((w ∘ σ) k) ((w ∘ σ) l) := by
  intro k l
  by_cases hkl : k = l
  · subst l
    rw [dist_self, dist_self]
  obtain ⟨i, j, hij, hc⟩ := opposite_pair hkl
  have hc' : ({i, j} : Finset Face)ᶜ = {k, l} := by rw [← hc, compl_compl]
  rw [← edgeLength_eq_dist v hkl hc', ← edgeLength_eq_dist (w ∘ σ) hkl hc',
    edgeLength_reindex, hl i j hij]

/-- A common scale and the reconstructed face data give the matching vertex distances. -/
theorem distances_of_gram (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (hV : volume v = volume w) (σ : Equiv.Perm Face)
    (ha : ∀ i, faceArea v i = faceArea w (σ i))
    (hg : ∀ i j, normalGram v i j = normalGram w (σ i) (σ j)) :
    ∀ k l, dist (v k) (v l) = dist ((w ∘ σ) k) ((w ∘ σ) l) := by
  apply distances_of_edgeLengths
  intro i j hij
  apply mul_left_cancel₀ (mul_pos (show (0 : ℝ) < 3 / 2 by norm_num) (volume_pos v hv)).ne'
  rw [← faceArea_mul_sin v i j hij, hV, ← faceArea_mul_sin w _ _ (σ.injective.ne hij),
    ha i, ha j, dihedral_eq_of_gram hv hw (hg i j)]

section Barycentric

variable (b c : AffineBasis Face ℝ Point)

/-- Transfer a point between two affine bases using the same barycentric coordinates. -/
private def transfer (x : Point) : Point :=
  Finset.univ.affineCombination ℝ c (fun i => b.coord i x)

/-- The destination coordinates are the source coordinates. -/
private theorem coord_transfer (x : Point) (i : Face) :
    c.coord i (transfer b c x) = b.coord i x :=
  c.coord_apply_combination_of_mem (Finset.mem_univ i) (b.sum_coord_apply_eq_one x)

/-- Transferring back to the original basis is the inverse transformation. -/
private theorem transfer_cancel (x : Point) : transfer c b (transfer b c x) = x := by
  apply b.ext_elem
  intro i
  rw [coord_transfer, coord_transfer]

/-- Transport of barycentric coordinates preserves distances when all distances
between corresponding basis points agree. -/
private theorem transfer_isometry
    (hd : ∀ i j, dist (b i) (b j) = dist (c i) (c j)) :
    Isometry (transfer b c) := by
  refine Isometry.of_dist_eq fun x y => ?_
  have hb := EuclideanGeometry.dist_affineCombination b
    (b.sum_coord_apply_eq_one x) (b.sum_coord_apply_eq_one y)
  have hc := EuclideanGeometry.dist_affineCombination c
    (b.sum_coord_apply_eq_one x) (b.sum_coord_apply_eq_one y)
  simp only [b.affineCombination_coord_eq_self, hd] at hb
  exact (mul_self_inj_of_nonneg dist_nonneg dist_nonneg).mp (hc.trans hb.symm)

end Barycentric

/-- Equality of the distances of two affinely independent families extends to a
bijective isometry of the whole three-dimensional space, with the given vertex map. -/
theorem isometry_of_distances (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (hd : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) :
    ∃ e : Point ≃ᵢ Point, ∀ i, e (v i) = w i := by
  have hdim : Fintype.card Face = Module.finrank ℝ Point + 1 := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let b : AffineBasis Face ℝ Point :=
    ⟨v, hv, hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hdim⟩
  let c : AffineBasis Face ℝ Point :=
    ⟨w, hw, hw.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hdim⟩
  let e : Point ≃ᵢ Point :=
    { toFun := transfer b c
      invFun := transfer c b
      left_inv := transfer_cancel b c
      right_inv := transfer_cancel c b
      isometry_toFun := transfer_isometry b c hd }
  refine ⟨e, fun i => ?_⟩
  change transfer b c (b i) = c i
  apply c.ext_elem
  intro j
  rw [coord_transfer, b.coord_apply, c.coord_apply]

/-- An isometry matching the vertices also matches the closed convex hulls. -/
theorem image_hull_of_vertices {σ : Equiv.Perm Face} {e : Point ≃ᵢ Point}
    (he : ∀ i, e (v i) = w (σ i)) :
    e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  have h : e ∘ v = w ∘ σ := funext he
  calc
    e '' convexHull ℝ (Set.range v) = convexHull ℝ (e '' Set.range v) :=
      e.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _
    _ = convexHull ℝ (Set.range w) := by rw [← Set.range_comp, h, σ.surjective.range_comp]

/-!
## Reconstruction from five common occurrences

In the five-pair lemma the four-cycle must be identifiable among the five
occurrences by equal products. No surface area is supplied, and the
equal-product partition on that four-set need not be unique.
-/

/-- At known volume the area product and weighted inner product give the original pair. -/
def angleLengthOfObservation (V : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let θ := Real.arccos (-(z.2 / z.1))
  (θ, z.1 * Real.sin θ / (3 / 2 * V))

/-- Encoding and decoding at any common positive scale leaves each pair unchanged. -/
theorem decode_edge (hv : AffineIndependent ℝ v) {V : ℝ} (hV : 0 < V)
    (i j : Face) (hij : i ≠ j) :
    angleLengthOfObservation V (edgeObservation V (dihedral v i j, edgeLength v i j)) =
      (dihedral v i j, edgeLength v i j) := by
  have hc : 0 < 3 / 2 * V := mul_pos (by norm_num) hV
  have hs := sin_dihedral_pos v hv i j hij
  have hp := div_pos (mul_pos hc (edgeLength_pos v hv i j hij)) hs
  have ht := dihedral_mem_Ioo v hv i j hij
  dsimp only [angleLengthOfObservation, edgeObservation]
  rw [mul_div_cancel_left₀ _ hp.ne', neg_neg, Real.arccos_cos ht.1.le ht.2.le,
    div_mul_cancel₀ _ hs.ne', mul_div_cancel_left₀ _ hc.ne']

/-- Decoding the observation from an edge recovers precisely its angle and length. -/
theorem angleLengthOfObservation_eq (hv : AffineIndependent ℝ v)
    (i j : Face) (hij : i ≠ j) :
    angleLengthOfObservation (volume v)
      (faceArea v i * faceArea v j, (areaGram v hv).gram i j) =
      (dihedral v i j, edgeLength v i j) := by
  rw [← edgeObservation_eq v hv i j hij]
  exact decode_edge hv (volume_pos v hv) i j hij

/-- The multiset of weighted observations loses no angle or length information. -/
theorem pairs_eq_map_observations (hv : AffineIndependent ℝ v) :
    angleLengthPairs v =
      (areaGram v hv).observations.map (angleLengthOfObservation (volume v)) := by
  rw [angleLengthPairs, FaceGram.observations, map_edges]
  symm
  apply edges_congr
  intro i j hij
  exact angleLengthOfObservation_eq hv i j hij

/-!
## Reconstruction using the pairs alone

The products of normalized areas are `3ℓ / (2 sin θ)`. Both these products
and their corresponding Gram entries are independent of any volume input.
-/

/-- The face areas divided by the square root of the volume, with their
Gram matrix divided by the volume. -/
def normalizedAreaGram (v : Face → Point) (hv : AffineIndependent ℝ v) : FaceGram where
  area i := faceArea v i / Real.sqrt (volume v)
  gram i j := (areaGram v hv).gram i j / volume v
  pos i := div_pos (faceArea_pos v hv i) (Real.sqrt_pos.mpr (volume_pos v hv))
  symm i j := by rw [(areaGram v hv).symm i j]
  diag i := by rw [(areaGram v hv).diag, div_pow, Real.sq_sqrt (volume_pos v hv).le]; rfl
  balance i := by rw [← Finset.sum_div, (areaGram v hv).balance, zero_div]

/-- Changing the volume input scales every recovered area product by a common factor. -/
theorem area_product_at_scale (hv : AffineIndependent ℝ v) (V : ℝ)
    (i j : Face) (hij : i ≠ j) :
    (edgeObservation V (dihedral v i j, edgeLength v i j)).1 =
      V / volume v * (faceArea v i * faceArea v j) := by
  change 3 / 2 * V * edgeLength v i j / Real.sin (dihedral v i j) = _
  rw [faceArea_product v hv i j hij, ← mul_div_assoc, ← mul_assoc,
    mul_left_comm (V / volume v) (3 / 2), div_mul_cancel₀ _ (volume_pos v hv).ne']

/-- At scale one a pair encodes the area product and Gram entry after normalization. -/
theorem normalized_edge (hv : AffineIndependent ℝ v) (i j : Face) (hij : i ≠ j) :
    edgeObservation 1 (dihedral v i j, edgeLength v i j) =
      ((normalizedAreaGram v hv).area i * (normalizedAreaGram v hv).area j,
        (normalizedAreaGram v hv).gram i j) := by
  have hp := area_product_at_scale hv 1 i j hij
  rw [div_mul_eq_mul_div, one_mul] at hp
  change edgeObservation 1 _ =
    (faceArea v i / Real.sqrt (volume v) * (faceArea v j / Real.sqrt (volume v)),
      (areaGram v hv).gram i j / volume v)
  rw [div_mul_div_comm, Real.mul_self_sqrt (volume_pos v hv).le, areaGram_entry,
    normalGram_eq_neg_cos v hv, mul_div_right_comm _ (-Real.cos (dihedral v i j)), ← hp]
  rfl

/-- The six pairs determine the unordered normalized observations. -/
theorem normalized_observations (hv : AffineIndependent ℝ v) :
    (normalizedAreaGram v hv).observations = (angleLengthPairs v).map (edgeObservation 1) := by
  rw [FaceGram.observations, angleLengthPairs, map_edges]
  exact (edges_congr (normalized_edge hv)).symm

/-- The multiset of six paired angles and lengths alone determines the tetrahedron
up to an ambient isometry, without prior knowledge of volume or surface area. -/
theorem reconstruct_of_pairs (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (hp : angleLengthPairs v = angleLengthPairs w) :
    ∃ e : Point ≃ᵢ Point,
      e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  have ho : (normalizedAreaGram v hv).observations = (normalizedAreaGram w hw).observations := by
    rw [normalized_observations hv, normalized_observations hw, hp]
  obtain ⟨σ, ha, hg⟩ := FaceGram.matches_of_observations (FaceGram.sum_area_eq ho) ho
  have hl (i j : Face) (hij : i ≠ j) : edgeLength v i j = edgeLength w (σ i) (σ j) := by
    have he : edgeObservation 1 (dihedral v i j, edgeLength v i j) =
        edgeObservation 1 (dihedral w (σ i) (σ j), edgeLength w (σ i) (σ j)) := by
      rw [normalized_edge hv i j hij, normalized_edge hw _ _ (σ.injective.ne hij), ha, ha, hg]
    have h := congrArg (angleLengthOfObservation 1) he
    rw [decode_edge hv one_pos i j hij, decode_edge hw one_pos _ _ (σ.injective.ne hij)] at h
    exact congrArg Prod.snd h
  obtain ⟨e, he⟩ := isometry_of_distances hv (hw.comp_embedding σ.toEmbedding)
    (distances_of_edgeLengths σ hl)
  exact ⟨e, image_hull_of_vertices (w := w) (σ := σ) he⟩

end HearingTetrahedra.TetraGram
