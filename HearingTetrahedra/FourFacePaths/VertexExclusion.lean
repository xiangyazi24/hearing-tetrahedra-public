import HearingTetrahedra.FourFacePaths.Contacts
import Mathlib.Data.List.Induction
import HearingTetrahedra.FourFacePaths.Split
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

/-!
# Vertex exclusion and separation of polygonal billiards

A closed path of length at most the least doubled altitude visits a vertex only if it is the
retraced altitude.

We use the closed polygonal model of the four-face census. A finite
list records boundary contacts in cyclic order, without repeating the
initial mark. Consecutive contacts are distinct. The last flight returns
to the first mark. A generalized billiard preserves tangential velocity
at each turn, including this seam. For the cap we also allow redundant
marks on straight flights, including gliding legs.

The trace includes the interior of every flight. A hybrid must have
a positive-length part of each trace. Arbitrary turns in the
interior of the solid are excluded by the boundary-contact model.
-/

noncomputable section

namespace HearingTetrahedra.FourFacePaths

open TetraGram
open scoped RealInnerProductSpace

variable {v : Face → Point} {p q r : List Point} {x y a b : Point}

/-! ## Barycentric and Euclidean descriptions of the same tetrahedron -/

/-- The geometric simplex with the prescribed ordered vertices. -/
def tetrahedron (hv : AffineIndependent ℝ v) : Affine.Simplex ℝ Point 3 := ⟨v, hv⟩

/-- The affine barycentric functions recover all weights of a combination
whose weights sum to one, without any positivity restriction. -/
private theorem bary_combination (hv : AffineIndependent ℝ v) (i : Face)
    {w : Face → ℝ} (hw : ∑ j, w j = 1) :
    bary v i (Finset.univ.affineCombination ℝ v w) = w i := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
  have eval (j : Face) :
      ⟪grad v i, v j⟫ = (if i = j then 1 else 0) - bary v i 0 := by
    rw [← bary_vertex v hv, bary_sub, sub_zero]
  have h := bary_sub v i (∑ j, w j • v j) 0
  rw [sub_zero, inner_sum] at h
  have delta : (∑ j, w j * (if i = j then 1 else 0)) = w i := by
    simp [mul_ite]
  simp only [real_inner_smul_right, eval, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hw, one_mul, delta] at h
  linarith only [h]

/-- Four affinely independent points in three-space span every position.
The census coordinates give the affine expansion of that position. -/
theorem bary_reconstruct (hv : AffineIndependent ℝ v) (x : Point) :
    Finset.univ.affineCombination ℝ v (fun i => bary v i x) = x := by
  have hx : x ∈ affineSpan ℝ (Set.range v) := by
    rw [hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]
    exact AffineSubspace.mem_top ℝ Point x
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
  exact congrArg (fun u => Finset.univ.affineCombination ℝ v u)
    (funext fun i => bary_combination hv i hw)

/-- The zero set of the opposite coordinate is exactly the affine plane
of the other three vertices. -/
theorem facePlane_eq_span (hv : AffineIndependent ℝ v) (i : Face) :
    facePlane v i =
      (affineSpan ℝ (Set.range ((tetrahedron hv).faceOpposite i).points) : Set Point) := by
  ext x
  have he := Affine.Simplex.affineCombination_mem_affineSpan_faceOpposite_iff
    (s := tetrahedron hv) (w := fun j => bary v j x) (i := i) (bary_sum v x)
  change Finset.univ.affineCombination ℝ v (fun j => bary v j x) ∈
    affineSpan ℝ (Set.range ((tetrahedron hv).faceOpposite i).points) ↔ bary v i x = 0 at he
  rw [bary_reconstruct hv] at he
  exact he.symm

/-- Nonnegative coordinates characterize the entire closed solid. -/
theorem inside_iff_mem_simplex (hv : AffineIndependent ℝ v) :
    Inside v x ↔ x ∈ (tetrahedron hv).closedInterior := by
  have he := Affine.Simplex.affineCombination_mem_closedInterior_iff
    (s := tetrahedron hv) (w := fun j => bary v j x) (bary_sum v x)
  change Finset.univ.affineCombination ℝ v (fun j => bary v j x) ∈
    (tetrahedron hv).closedInterior ↔ ∀ i, bary v i x ∈ Set.Icc 0 1 at he
  rw [bary_reconstruct hv] at he
  rw [he]
  refine ⟨fun h i => ⟨h i, ?_⟩, fun h i => (h i).1⟩
  exact (Finset.single_le_sum (f := fun j => bary v j x)
    (fun j _ => h j) (Finset.mem_univ i)).trans_eq (bary_sum v x)

/-- In the solid, a marked face is the closed triangular face,
including its three edges and vertices. -/
theorem mem_closed_face_iff (hv : AffineIndependent ℝ v) (i : Face) :
    x ∈ ((tetrahedron hv).faceOpposite i).closedInterior ↔ Inside v x ∧ i ∈ faces v x := by
  let T := tetrahedron hv
  constructor
  · intro hx
    refine ⟨(inside_iff_mem_simplex hv).mpr (T.closedInterior_faceOpposite_subset_closedInterior i hx),
      mem_faces.mpr ?_⟩
    change x ∈ facePlane v i
    rw [facePlane_eq_span hv]
    exact Affine.Simplex.closedInterior_subset_affineSpan hx
  · rintro ⟨hin, hi⟩
    have hcomb : Finset.univ.affineCombination ℝ T.points (fun j => bary v j x) = x :=
      bary_reconstruct hv x
    have hsolid : Finset.univ.affineCombination ℝ T.points (fun j => bary v j x) ∈
        T.closedInterior := by
      rw [hcomb]
      exact (inside_iff_mem_simplex hv).mp hin
    have hweights := (Affine.Simplex.affineCombination_mem_closedInterior_iff
      (s := T) (w := fun j => bary v j x) (bary_sum v x)).mp hsolid
    rw [← hcomb]
    unfold Affine.Simplex.faceOpposite
    rw [Affine.Simplex.affineCombination_mem_closedInterior_face_iff_mem_Icc _ _ (bary_sum v x)]
    refine ⟨fun j _ => hweights j, ?_⟩
    intro j hj
    have hji : j = i := by simpa using hj
    subst j
    exact mem_faces.mp hi

/-- The reciprocal gradient norm is the distance from the vertex
to its opposite face plane. -/
theorem altitude_eq_infDist (hv : AffineIndependent ℝ v) (i : Face) :
    altitude v i = Metric.infDist (v i) (facePlane v i) := by
  have h := altitude_isLeast v hv i
  obtain ⟨z, hz, he⟩ := h.1
  refine le_antisymm ((Metric.le_infDist ⟨z, hz⟩).mpr ?_) ?_
  · intro y hy
    exact h.2 ⟨y, hy, rfl⟩
  · exact (Metric.infDist_le_dist_of_mem hz).trans_eq he

/-! ## Farthest contacts and the vertex cap -/

/-- The truncated body at scale `d` consists of points in the solid
whose distance to every face plane is at most `d`. -/
def truncatedBody (v : Face → Point) (d : ℝ) : Set Point :=
  {x | Inside v x ∧ ∀ i, Metric.infDist x (facePlane v i) ≤ d}

/-- The least of the four vertex altitudes. -/
def minAltitude (v : Face → Point) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (altitude v)

end HearingTetrahedra.FourFacePaths
