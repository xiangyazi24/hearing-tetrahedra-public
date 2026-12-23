import HearingTetrahedra.WedgeBounds.Obtuse
import HearingTetrahedra.WedgeBounds.Sector
import Mathlib.Analysis.Convex.Hull
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Projection of edge and face contacts

A point on the open opposite edge projects strictly between the two rays. One other contact is
on a ray away from the apex, which rules out equality.
-/

noncomputable section

namespace HearingTetrahedra.WedgeBounds

open InnerProductGeometry Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Position of a point in the normal section at the edge `ik`, based at `i`. -/
def sectionPoint (i k x : E) : E := transverse (k - i) (x - i)

/-- The two projected directions span a nondegenerate wedge. -/
def RegularSection (i k h j : E) : Prop :=
  sectionPoint i k h ≠ 0 ∧ ∀ c : ℝ, sectionPoint i k j ≠ c • sectionPoint i k h

/-- A vector off a line cannot be zero. -/
theorem ne_zero_of_off_line {x y : E} (h : ∀ c : ℝ, y ≠ c • x) : y ≠ 0 := by
  simpa only [zero_smul] using h 0

/-- Noncollinearity is symmetric for a pair of nonzero vectors. -/
theorem reverse_off_line {x y : E} (hx : x ≠ 0) (h : ∀ c : ℝ, y ≠ c • x) :
    ∀ c : ℝ, x ≠ c • y := by
  intro c he
  by_cases hc : c = 0
  · exact hx (by rw [he, hc, zero_smul])
  apply h c⁻¹
  rw [he, inv_smul_smul₀ hc]

/-- The two boundary rays may be exchanged. -/
theorem RegularSection.symm {i k h j : E} (hreg : RegularSection i k h j) :
    RegularSection i k j h :=
  ⟨ne_zero_of_off_line hreg.2, reverse_off_line hreg.1 hreg.2⟩

/-- A vector off the other vector's line forms a nonzero, nonstraight angle. -/
theorem angle_mem_of_off_line {x y : E} (h : ∀ c : ℝ, y ≠ c • x) :
    angle x y ∈ Set.Ioo 0 π := by
  refine ⟨(angle_nonneg x y).lt_of_ne ?_, (angle_le_pi x y).lt_of_ne ?_⟩
  · intro ha
    obtain ⟨_, c, _, he⟩ := angle_eq_zero_iff.mp ha.symm
    exact h c he
  · intro ha
    obtain ⟨_, c, _, he⟩ := angle_eq_pi_iff.mp ha
    exact h c he

/-- The origin belongs to the axis. -/
@[simp] theorem sectionPoint_left (i k : E) : sectionPoint i k i = 0 := by
  rw [sectionPoint, sub_self, map_zero]

/-- The other endpoint of the axis also projects to zero. -/
@[simp] theorem sectionPoint_right (i k : E) : sectionPoint i k k = 0 :=
  transverse_self _

/-- Affine combinations of points project to the same combinations in the section. -/
theorem sectionPoint_affine (i k x y : E) {a b : ℝ} (hab : a + b = 1) :
    sectionPoint i k (a • x + b • y) = a • sectionPoint i k x + b • sectionPoint i k y := by
  have he : a • x + b • y - i = a • (x - i) + b • (y - i) := by
    have hi : a • i + b • i = i := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, smul_sub]
    calc
      _ = a • x + b • y - (a • i + b • i) := by rw [hi]
      _ = _ := by abel
  rw [sectionPoint, he, map_add, map_smul, map_smul]
  rfl

/-- The projection of a point on the opposite open edge lies off the line
containing the first ray. -/
theorem RegularSection.off_ray {i k h j y : E} (hreg : RegularSection i k h j)
    (hy : y ∈ openSegment ℝ h j) :
    ∀ c : ℝ, sectionPoint i k y ≠ c • sectionPoint i k h := by
  obtain ⟨s, t, _, ht, hst, rfl⟩ := hy
  intro c he
  rw [sectionPoint_affine i k h j hst] at he
  apply off_line_smul ht hreg.2 (c - s)
  rw [sub_smul, ← he, add_sub_cancel_left]

/-- The radial angles to the two boundary rays are both positive and sum to
the dihedral when the marked point lies on the opposite open edge. -/
theorem RegularSection.split_angle {i k h j y : E} (hreg : RegularSection i k h j)
    (hy : y ∈ openSegment ℝ h j) :
    let z := sectionPoint i k y
    let x := sectionPoint i k h
    let w := sectionPoint i k j
    0 < angle x z ∧ 0 < angle z w ∧ angle x z + angle z w = edgeOpening i k h j := by
  have hz := ne_zero_of_off_line (hreg.off_ray hy)
  have hw := hreg.symm.off_ray (show y ∈ openSegment ℝ j h by rw [openSegment_symm]; exact hy)
  refine ⟨(angle_mem_of_off_line (hreg.off_ray hy)).1, ?_, ?_⟩
  · rw [angle_comm]
    exact (angle_mem_of_off_line hw).1
  · symm
    apply angle_eq_angle_add_add_angle_add_of_mem_span hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
    rw [Submodule.mem_span_pair]
    exact ⟨⟨a, ha.le⟩, ⟨b, hb.le⟩, (sectionPoint_affine i k h j hab).symm⟩

end HearingTetrahedra.WedgeBounds
