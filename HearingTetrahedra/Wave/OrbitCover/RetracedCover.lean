import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedRetraced
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedReverse
import HearingTetrahedra.Wave.OrbitCover.Component
import HearingTetrahedra.Wave.OrbitCover.RetracedNeighbour
import HearingTetrahedra.Wave.OrbitCover.RowPerpendicular
import HearingTetrahedra.Wave.RowEvaluation.OrbitCoverStatements

/-!
# The carrier of a retraced row is one orbit

The periodic rays that pass through both feet of a retraced perpendicular are the time shifts of
one ray. They form a compact set, and nearby periodic rays belong to it. So this set is a
connected component of the space of periodic rays, and it is also closed under reversal.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point} {i j k l : Face} {A B : Point} {L : ℝ}

/-- A set with segment hull contains the first end of the segment. -/
theorem left_mem_of_hull {S : Set Point} (h : convexHull ℝ S = segment ℝ A B) (hne : A ≠ B) :
    A ∈ S := by
  by_contra hA
  have hconv : Convex ℝ {x : Point | ⟪B - A, A⟫ < innerSL ℝ (B - A) x} :=
    convex_halfSpace_gt (innerSL ℝ (B - A)).toLinearMap.isLinear _
  have hsub : S ⊆ {x : Point | ⟪B - A, A⟫ < innerSL ℝ (B - A) x} := by
    intro x hx
    have h1 : x ∈ segment ℝ A B := h ▸ subset_convexHull ℝ S hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := h1
    have hb0 : 0 < b := by
      refine lt_of_le_of_ne hb fun h0 => hA ?_
      rw [← h0, add_zero] at hab
      rwa [← h0, hab, zero_smul, one_smul, add_zero] at hx
    have h2 : a • A + b • B = A + b • (B - A) := by
      rw [eq_sub_of_add_eq hab]
      module
    change ⟪B - A, A⟫ < ⟪B - A, a • A + b • B⟫
    rw [h2, inner_add_right, real_inner_smul_right]
    have h3 : 0 < ⟪B - A, B - A⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hne.symm)
    linarith [mul_pos hb0 h3]
  have h4 : A ∈ convexHull ℝ S := h ▸ left_mem_segment ℝ A B
  have h5 : ⟪B - A, A⟫ < ⟪B - A, A⟫ := convexHull_min hsub hconv h4
  exact lt_irrefl _ h5

/-- The hull of a set between two of its points is their segment. -/
theorem hull_eq_segment {S : Set Point} (hA : A ∈ S) (hB : B ∈ S) (hS : S ⊆ segment ℝ A B) :
    convexHull ℝ S = segment ℝ A B :=
  (convexHull_min hS (convex_segment A B)).antisymm (segment_subset_convexHull hA hB)

/-- A point on a shortest way between two points lies on their segment. -/
theorem mem_segment_of_dist {x : Point} (h : dist A x + dist x B = dist A B) :
    x ∈ segment ℝ A B :=
  mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp h)

namespace Perpendicular

variable (P : Perpendicular v i j k l A B L)

include P

/-- The two feet are different. -/
theorem feet_ne : A ≠ B := by
  rw [← dist_pos, P.length]
  exact half_pos P.pos

/-- A feasible contact triangle at the first foot whose perimeter is twice the perpendicular
has the perpendicular as its hull. -/
theorem contactSet_eq {q : Triple} (h1 : q.1 = A) (hf : FeasibleTriangle v q)
    (hp : trianglePerimeter q = L) : contactSet q = segment ℝ A B := by
  obtain ⟨a, p, r⟩ := q
  change a = A at h1
  subst h1
  obtain ⟨-, -, -, -, hall⟩ := hf
  change dist a p + dist p r + dist r a = L at hp
  have hk := (hall k).resolve_left fun h => P.A_k.ne' (mem_faces.mp h)
  have hl := (hall l).resolve_left fun h => P.A_l.ne' (mem_faces.mp h)
  simp only [mem_faces] at hk hl
  have hlen := P.length
  have key : p = B ∨ r = B := by
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · refine Or.inl (P.triangle P.A_i P.A_j hk hl ?_).2.1
      rw [dist_self, dist_comm p a]
      linarith [dist_triangle a r p, dist_comm r a, dist_comm p r]
    · exact Or.inl (P.triangle P.A_i P.A_j hk hl hp.le).2.1
    · refine Or.inl (P.triangle P.A_i P.A_j hk hl ?_).2.2
      linarith [dist_comm a p, dist_comm p r, dist_comm r a]
    · refine Or.inr (P.triangle P.A_i P.A_j hk hl ?_).2.1
      rw [dist_self]
      linarith [dist_triangle a p r, dist_comm r a]
  change convexHull ℝ ({a, p, r} : Set Point) = segment ℝ a B
  refine hull_eq_segment (by simp) ?_ ?_
  · rcases key with h | h <;> simp [h]
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact left_mem_segment ℝ _ _
    · rcases key with h | h
      · rw [h]
        exact right_mem_segment ℝ _ _
      · rw [h] at hp
        apply mem_segment_of_dist
        linarith [dist_comm B a]
    · rcases key with h | h
      · rw [h] at hp
        apply mem_segment_of_dist
        linarith [dist_comm x a, dist_comm x B]
      · rw [h]
        exact right_mem_segment ℝ _ _

/-- A periodic ray through both feet runs along the perpendicular. -/
theorem traversal {y : Path} (hy : y ∈ rays v L) (hA : ∃ t, y t = A) (hB : ∃ t, y t = B) :
    MetricTrianglePath y L (A, B, A) := by
  obtain ⟨a, ha⟩ := hA
  exact metricTrianglePath_of_endpoint (PeriodicRay.periodic hy) P.pos
    (by rw [P.length]; ring) (lipschitz_of_periodicRay hy) ha hB

/-- The periodic rays through both feet are the time shifts of any one of them. -/
theorem through_eq_range {y : Path} (hy : y ∈ rays v L) (hA : ∃ t, y t = A)
    (hB : ∃ t, y t = B) :
    {z | z ∈ rays v L ∧ (∃ t, z t = A) ∧ ∃ t, z t = B} = range (shiftPath y) := by
  apply Subset.antisymm
  · rintro z ⟨hz, h1, h2⟩
    obtain ⟨c, hc⟩ := metricTrianglePath_eq_shift (P.traversal hy hA hB)
      (P.traversal hz h1 h2) (PeriodicRay.periodic hy) (PeriodicRay.periodic hz) P.pos
    exact ⟨c, hc.symm⟩
  · rintro _ ⟨c, rfl⟩
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨periodicRay_shiftPath hy c, ⟨a - c, ?_⟩, ⟨b - c, ?_⟩⟩
    · change y (a - c + c) = A
      rw [sub_add_cancel, ha]
    · change y (b - c + c) = B
      rw [sub_add_cancel, hb]

/-- Periodic rays close to a ray through both feet pass through both feet. -/
theorem eventually_through_feet {y : Path} (hy : y ∈ rays v L) (hA : ∃ t, y t = A)
    (hB : ∃ t, y t = B) :
    ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → (∃ t, z t = A) ∧ ∃ t, z t = B := by
  obtain ⟨a, b, -, hab, -, -, ha, hb, -, arc, -⟩ := P.traversal hy hA hB
  change y a = A at ha
  change y b = B at hb
  have h1 : b - a = L / 2 := by
    have h2 := (arc b (right_mem_Icc.mpr hab)).2.1
    rw [hb] at h2
    exact h2.symm.trans P.length
  have h2 := P.eventually_through (periodicRay_shiftPath hy a)
    (by change y (0 + a) = A; rw [zero_add, ha])
    (by change y (L / 2 + a) = B; rw [← h1, sub_add_cancel, hb])
  filter_upwards [((continuous_shiftPath_apply a).tendsto y).eventually h2] with z hz hzr
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hz (periodicRay_shiftPath hzr a)
  exact ⟨⟨s + a, hs⟩, ⟨t + a, ht⟩⟩

/-- The component of a ray through both feet consists of rays through both feet. -/
theorem component_subset {y : Path} (hy : y ∈ rays v L) (hA : ∃ t, y t = A)
    (hB : ∃ t, y t = B) :
    connectedComponentIn (rays v L) y ⊆
      {z | z ∈ rays v L ∧ (∃ t, z t = A) ∧ ∃ t, z t = B} := by
  refine component_subset_of_isolated
    (V := {z | z ∈ rays v L ∧ (∃ t, z t = A) ∧ ∃ t, z t = B}) hy ⟨hy, hA, hB⟩ ?_ ?_
  · rw [P.through_eq_range hy hA hB]
    exact isClosed_range_shift hy P.pos
  · intro z hz
    filter_upwards [P.eventually_through_feet hz.1 hz.2.1 hz.2.2] with w hw hwr
    exact ⟨hwr, hw hwr⟩

end Perpendicular

/-- The carrier of a retraced perpendicular with a nonoptical frozen angle consists of the time
shifts of any of its rays. -/
theorem retracedOrbitCover : RowEvaluation.RetracedOrbitCover := by
  intro v hv _ L hL _ n rows _ i hret K hK hcar y hy
  have P := perpendicular_of_row (rows i) hret
  have hseg := P.contactSet_eq (rows i).cycle_contact (rows i).cycle_feasible (rows i).cycle_clock
  obtain ⟨q, hq, -, -, x, hx, t₀, t₁, t₂, -, -, -, e₀, e₁, e₂⟩ := hcar
  have hq' : convexHull ℝ {q.1, q.2.1, q.2.2} = _ := hq.trans hseg
  have visit (p : Point) (hp : p ∈ ({q.1, q.2.1, q.2.2} : Set Point)) : ∃ t, x t = p := by
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨t₀, e₀⟩
    · exact ⟨t₁, e₁⟩
    · exact ⟨t₂, e₂⟩
  have xA := visit _ (left_mem_of_hull hq' P.feet_ne)
  rw [segment_symm] at hq'
  have xB := visit _ (left_mem_of_hull hq' P.feet_ne.symm)
  have hrev : ∀ w ∈ rays v L, reversePath w ∈ rays v L := fun w hw => periodicRay_reversePath hw
  have hray := carrier_subset hK
  obtain ⟨z, hz, rfl⟩ := hK
  have cover : carrierOf v L z ⊆
      {w | w ∈ rays v L ∧ (∃ t, w t = mirrorFoot v (rows i).ρ (rows i).s) ∧
        ∃ t, w t = activeFoot v (rows i).ρ (rows i).t} := by
    rw [← carrierOf_eq_of_mem hz hrev hx]
    apply union_subset (P.component_subset (hray hx) xA xB)
    apply P.component_subset (hrev _ (hray hx))
    · obtain ⟨t, ht⟩ := xA
      exact ⟨-t, by change x (- -t) = _; rw [neg_neg, ht]⟩
    · obtain ⟨t, ht⟩ := xB
      exact ⟨-t, by change x (- -t) = _; rw [neg_neg, ht]⟩
  obtain ⟨yr, yA, yB⟩ := cover hy
  have orbit := P.through_eq_range yr yA yB
  apply Subset.antisymm
  · intro w hw
    have h1 := cover hw
    rw [orbit] at h1
    exact h1
  · rintro _ ⟨c, rfl⟩
    rw [← carrierOf_eq_of_mem hz hrev hy]
    exact Or.inl (mem_connectedComponentIn_shift (fun d => periodicRay_shiftPath yr d) c)

end HearingTetrahedra.Wave.OrbitCover
