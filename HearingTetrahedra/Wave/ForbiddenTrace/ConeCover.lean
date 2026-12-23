import HearingTetrahedra.FourFacePaths.VertexExclusion
import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import HearingTetrahedra.Wave.ForbiddenArc.HalfspaceBuffer

/-! # A uniform finite cover of a tetrahedron by tangent cones

Around every point of the closed tetrahedron the faces through that point
cut out a cone, and the solid coincides with this cone on a ball. Finitely
many such balls, with one common depth, cover the solid. This is geometry
only: no wave, word or spectral object occurs.
-/

noncomputable section

open Set TopologicalSpace
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.ForbiddenTrace

open FourFacePaths TetraGram Dirichlet
open ForbiddenArc

variable {v : Face → Point}

/-- The open tetrahedron consists of the points with positive barycentric coordinates. -/
theorem mem_tetrahedronInterior_iff_bary (hv : AffineIndependent ℝ v) (x : Point) :
    x ∈ tetrahedronInterior v ↔ ∀ i, 0 < bary v i x := by
  let b : AffineBasis Face ℝ Point := ⟨v, hv,
    hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])⟩
  have hb (i : Face) : b.coord i x = bary v i x := by
    have H := b.coord_apply_combination_of_mem (Finset.mem_univ i) (bary_sum v x)
    have e : Finset.univ.affineCombination ℝ b (fun j => bary v j x) = x := bary_reconstruct hv x
    rwa [e] at H
  have h : x ∈ interior (convexHull ℝ (range b)) ↔ ∀ i, 0 < b.coord i x := by
    rw [b.interior_convexHull]
    rfl
  simp only [hb] at h
  exact h

/-- A ball around a point of the solid which avoids all faces not through that point. -/
structure TetraCone (v : Face → Point) where
  origin : Point
  inside : Inside v origin
  radius : ℝ
  radius_pos : 0 < radius
  inactive : ∀ y ∈ Metric.closedBall origin radius, ∀ i ∉ faces v origin, 0 < bary v i y

namespace TetraCone

variable (c : TetraCone v)

/-- The open cone cut out by the faces through the origin. -/
def opens : Opens Point :=
  ⟨openFaceModel v (faces v c.origin), by
    have heq : openFaceModel v (faces v c.origin)
        = ⋂ i ∈ faces v c.origin, {x | 0 < bary v i x} := by
      ext x
      simp [openFaceModel]
    rw [heq]
    exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (by unfold bary; fun_prop)⟩

/-- Membership in the cone of a chart. -/
theorem mem_opens (y : Point) : y ∈ c.opens ↔ ∀ i ∈ faces v c.origin, 0 < bary v i y := Iff.rfl

/-- On the ball of the chart the closed tetrahedron is the closed cone. -/
theorem inside_iff {y : Point} (hy : y ∈ Metric.closedBall c.origin c.radius) :
    Inside v y ↔ y ∈ closedFaceModel v (faces v c.origin) := by
  refine ⟨fun h i _ => h i, fun h i => ?_⟩
  by_cases hi : i ∈ faces v c.origin
  · exact h i hi
  · exact (c.inactive y hy i hi).le

end TetraCone

/-- A point of the solid has a chart centred at that point. -/
theorem exists_tetraCone_at {p : Point} (hp : Inside v p) :
    ∃ c : TetraCone v, c.origin = p := by
  obtain ⟨r, hr, H⟩ := tetrahedron_incident_buffer v hp
  exact ⟨⟨p, hp, r, hr, fun y hy i hi => (H y hy).1 i hi⟩, rfl⟩

/-- The closed tetrahedron is compact. -/
theorem isCompact_inside (hv : AffineIndependent ℝ v) : IsCompact {x | Inside v x} := by
  have h : {x | Inside v x} = convexHull ℝ (range v) := by
    ext x
    refine (inside_iff_mem_simplex (v := v) (x := x) hv).trans ?_
    rw [← (tetrahedron hv).convexHull_eq_closedInterior]
    rfl
  rw [h]
  exact (finite_range v).isCompact_convexHull ℝ

end HearingTetrahedra.Wave.ForbiddenTrace
