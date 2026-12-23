import HearingTetrahedra.ContactTypes.Certificates
import HearingTetrahedra.TetraGram
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
# Congruent tetrahedra have the same outward Gram matrix

An ambient isometry between two closed tetrahedra permutes their vertices, because these are the
extreme points.  At equal volume its linear part carries the outward area vectors to outward
area vectors, since these vectors are characterized by their products with the edge differences.
This converts a congruence into the Gram form.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram ContactTypes WithLp Set
open scoped RealInnerProductSpace Matrix

/-- A vertex of a nondegenerate tetrahedron is an extreme point of its hull. -/
theorem vertex_eq_of_openSegment {v : Face → Point} (hv : AffineIndependent ℝ v) (i : Face)
    {x y : Point} (hx : x ∈ convexHull ℝ (range v)) (hy : y ∈ convexHull ℝ (range v))
    (h : v i ∈ openSegment ℝ x y) : x = v i := by
  have hdim : Fintype.card Face = Module.finrank ℝ Point + 1 := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let b : AffineBasis Face ℝ Point :=
    ⟨v, hv, hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hdim⟩
  have hb : convexHull ℝ (range v) = {p | ∀ j, 0 ≤ b.coord j p} := b.convexHull_eq_nonneg_coord
  rw [hb] at hx hy
  have hbi : b i = v i := rfl
  have hzero (j : Face) (hj : j ≠ i) : b.coord j x = 0 := by
    have himage : b.coord j (v i) ∈ openSegment ℝ (b.coord j x) (b.coord j y) := by
      rw [← image_openSegment]
      exact mem_image_of_mem _ h
    rw [← hbi, b.coord_apply_ne hj] at himage
    obtain ⟨s, t, hs, ht, _, he⟩ := himage
    have hx0 : 0 ≤ b.coord j x := hx j
    have hy0 : 0 ≤ b.coord j y := hy j
    simp only [smul_eq_mul] at he
    have h1 := mul_nonneg hs.le hx0
    have h2 := mul_nonneg ht.le hy0
    exact (mul_eq_zero.mp (by linarith : s * b.coord j x = 0)).resolve_left hs.ne'
  have hone : b.coord i x = 1 := by
    have hs := b.sum_coord_apply_eq_one x
    rwa [Finset.sum_eq_single i (fun j _ hj => hzero j hj)
      (fun hi => (hi (Finset.mem_univ i)).elim)] at hs
  rw [← hbi]
  apply b.ext_elem
  intro j
  by_cases hj : j = i
  · rw [hj, hone, b.coord_apply_eq]
  · rw [hzero j hj, b.coord_apply_ne hj]

/-- An isometry between two closed nondegenerate tetrahedra permutes the vertices. -/
theorem vertex_perm_of_hull {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (e : Point ≃ᵢ Point) (he : e '' convexHull ℝ (range v) = convexHull ℝ (range w)) :
    ∃ σ : Equiv.Perm Face, ∀ i, e (v i) = w (σ i) := by
  let f := e.toRealAffineIsometryEquiv
  have hmem (i : Face) : e (v i) ∈ range w := by
    apply extremePoints_convexHull_subset (𝕜 := ℝ)
    rw [mem_extremePoints_iff_left, ← he]
    refine ⟨mem_image_of_mem _ (subset_convexHull ℝ _ (mem_range_self i)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hseg
    have himage : e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) :=
      image_openSegment ℝ f.toAffineEquiv.toAffineMap x y
    rw [← himage] at hseg
    obtain ⟨z, hz, hez⟩ := hseg
    rw [e.injective hez] at hz
    rw [vertex_eq_of_openSegment hv i hx hy hz]
  choose s hs using hmem
  have hinj : Function.Injective s := by
    intro i j hij
    apply hv.injective
    apply e.injective
    rw [← hs i, ← hs j, hij]
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp hinj), fun i => (hs i).symm⟩

/-- The outward area vectors pair with edge differences by endpoint indicators. -/
theorem steps_inner_sub (v : Face → Point) (i j k : Face) :
    ⟪steps v i, v j - v k⟫ =
      -(6 * volume v) / 2 * ((if i = j then 1 else 0) - (if i = k then 1 else 0)) := by
  have h := AreaNormals.outward_dot_sub v i j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, steps, ofLp_toLp, h, volume]
  ring

/-- A vector orthogonal to all edge differences of a nondegenerate tetrahedron is zero. -/
theorem eq_zero_of_inner_edges {w : Face → Point} (hw : AffineIndependent ℝ w) {x : Point}
    (h : ∀ i j, ⟪x, w i - w j⟫ = 0) : x = 0 := by
  have hdim : Fintype.card Face = Module.finrank ℝ Point + 1 := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  have hx : x ∈ vectorSpan ℝ (range w) := by
    rw [hw.vectorSpan_eq_top_of_card_eq_finrank_add_one hdim]
    exact Submodule.mem_top
  have hall : ∀ y ∈ vectorSpan ℝ (range w), ⟪x, y⟫ = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ (inner_zero_right x) ?_ ?_ hy
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact h i j
    · intro a b _ _ ha hb
      rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha
      rw [real_inner_smul_right, ha, mul_zero]
  exact inner_self_eq_zero.mp (hall x hx)

/-- At equal volume, congruent closed tetrahedra have the same outward area
Gram matrix after a face permutation. -/
theorem outward_gram_of_hull {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hV : volume v = volume w)
    (h : ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (range v) = convexHull ℝ (range w)) :
    ∃ ρ : Equiv.Perm Face, ∀ i j,
      ⟪steps v i, steps v j⟫ = ⟪steps w (ρ i), steps w (ρ j)⟫ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨σ, hσ⟩ := vertex_perm_of_hull hv e he
  let L := e.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hL (j k : Face) : L (v j - v k) = w (σ j) - w (σ k) := by
    rw [← hσ j, ← hσ k]
    exact e.toRealAffineIsometryEquiv.map_vsub (v j) (v k)
  have hstep (i : Face) : L (steps v i) = steps w (σ i) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_inner_edges hw
    intro a b
    obtain ⟨j, rfl⟩ := σ.surjective a
    obtain ⟨k, rfl⟩ := σ.surjective b
    rw [inner_sub_left, steps_inner_sub w, ← hL, L.inner_map_map, steps_inner_sub v, hV]
    simp only [σ.injective.eq_iff, sub_self]
  exact ⟨σ, fun i j => by rw [← hstep, ← hstep, L.inner_map_map]⟩

end HearingTetrahedra.HeatPairs
