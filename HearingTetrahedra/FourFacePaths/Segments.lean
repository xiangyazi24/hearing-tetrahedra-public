import HearingTetrahedra.FourFacePaths.Path
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Trace of a polygonal path through four faces

The length bound counts face contacts along the entire path. For a polygonal path in the
tetrahedron, affinity and nonnegativity of the barycentric coordinates reduce these contacts to
the marked points. At equality the trace is the single segment between the opposite edges, with
positive barycentric coordinates on its open segment.
-/

noncomputable section

namespace HearingTetrahedra.FourFacePaths

open TetraGram
open scoped RealInnerProductSpace

/-- The trace is the union of all the closed legs of a polygonal path. -/
def trace (x : Point) : List Point → Point → Set Point
  | [], y => segment ℝ x y
  | z :: l, y => segment ℝ x z ∪ trace z l y

/-- Barycentric coordinates preserve affine combinations of two points. -/
private theorem bary_combo (v : Face → Point) (i : Face) (x y : Point) (a b : ℝ)
    (hab : a + b = 1) : bary v i (a • x + b • y) = a * bary v i x + b * bary v i y := by
  have hvec : a • x + b • y - v 0 = a • (x - v 0) + b • (y - v 0) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  calc
    _ = (a + b) * (if i = 0 then (1 : ℝ) else 0) +
        (a * ⟪grad v i, x - v 0⟫ + b * ⟪grad v i, y - v 0⟫) := by
      simp only [bary, hvec, inner_add_right, real_inner_smul_right, hab, one_mul]
    _ = _ := by
      simp only [bary]
      ring

/-- If both endpoints have positive coordinate for a face, there is no contact with that face
along their closed segment. -/
private theorem face_on_segment {v : Face → Point} {i : Face} {x y p : Point}
    (hx : Inside v x) (hy : Inside v y) (hp : p ∈ segment ℝ x y) (hi : i ∈ faces v p) :
    i ∈ faces v x ∨ i ∈ faces v y := by
  by_cases hix : i ∈ faces v x
  · exact Or.inl hix
  by_cases hiy : i ∈ faces v y
  · exact Or.inr hiy
  have hpx : 0 < bary v i x := lt_of_le_of_ne (hx i) (fun h => hix (mem_faces.mpr h.symm))
  have hpy : 0 < bary v i y := lt_of_le_of_ne (hy i) (fun h => hiy (mem_faces.mpr h.symm))
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hp
  rw [mem_faces, ← hcomb, bary_combo v i x y a b hab] at hi
  have hpos : 0 < a * bary v i x + b * bary v i y := by
    by_cases ha' : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hpx) (mul_nonneg hb (hy i))
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hx i)) (mul_pos hb' hpy)
  exact (hpos.ne' hi).elim

/-- The endpoints and the intermediate marked points all lie on the trace. -/
theorem marked_mem_trace {x y p : Point} {l : List Point}
    (hp : p = x ∨ p ∈ l ∨ p = y) : p ∈ trace x l y := by
  induction l generalizing x with
  | nil =>
      rcases hp with rfl | hnil | rfl
      · exact left_mem_segment ℝ _ _
      · nomatch hnil
      · exact right_mem_segment ℝ _ _
  | cons z l ih =>
      rcases hp with hpx | hpl | hpy
      · exact Or.inl (hpx.symm ▸ left_mem_segment ℝ x z)
      · rcases List.mem_cons.mp hpl with hpz | hp'
        · exact Or.inr (ih (x := z) (Or.inl hpz))
        · exact Or.inr (ih (x := z) (Or.inr (Or.inl hp')))
      · exact Or.inr (ih (x := z) (Or.inr (Or.inr hpy)))

/-- A face met by any leg of a path inside the tetrahedron contains a marked point. -/
private theorem face_trace_marked {v : Face → Point} {x y p : Point} {l : List Point}
    (hx : Inside v x) (hl : ∀ z ∈ l, Inside v z) (hy : Inside v y)
    (hp : p ∈ trace x l y) {i : Face} (hi : i ∈ faces v p) :
    i ∈ faces v x ∨ (∃ z ∈ l, i ∈ faces v z) ∨ i ∈ faces v y := by
  induction l generalizing x with
  | nil => exact (face_on_segment hx hy hp hi).imp id Or.inr
  | cons z l ih =>
      have hz := hl z List.mem_cons_self
      change p ∈ segment ℝ x z ∨ p ∈ trace z l y at hp
      rcases hp with hp | hp
      · rcases face_on_segment hx hz hp hi with hix | hiz
        · exact Or.inl hix
        · exact Or.inr (Or.inl ⟨z, List.mem_cons_self, hiz⟩)
      · have htail := ih (x := z) hz (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hp
        rcases htail with hiz | ⟨q, hq, hiq⟩ | hiy
        · exact Or.inr (Or.inl ⟨z, List.mem_cons_self, hiz⟩)
        · exact Or.inr (Or.inl ⟨q, List.mem_cons_of_mem _ hq, hiq⟩)
        · exact Or.inr (Or.inr hiy)

/-- For a path inside the tetrahedron, meeting all faces along the trace is equivalent
to meeting all faces among the marked points. -/
theorem visits_iff_trace {v : Face → Point} {x y : Point} {l : List Point}
    (hx : Inside v x) (hl : ∀ p ∈ l, Inside v p) (hy : Inside v y) :
    Visits v x l y ↔ ∀ i : Face, ∃ p ∈ trace x l y, i ∈ faces v p := by
  constructor
  · intro h i
    rcases h i with hix | ⟨p, hp, hip⟩ | hiy
    · exact ⟨x, marked_mem_trace (Or.inl rfl), hix⟩
    · exact ⟨p, marked_mem_trace (Or.inr (Or.inl hp)), hip⟩
    · exact ⟨y, marked_mem_trace (Or.inr (Or.inr rfl)), hiy⟩
  · intro h i
    obtain ⟨p, hp, hip⟩ := h i
    exact face_trace_marked hx hl hy hp hip

/-- Splitting a segment at one of its points gives two segments whose union is the original. -/
private theorem segment_split {x y z : Point} (hz : z ∈ segment ℝ x y) :
    segment ℝ x z ∪ segment ℝ z y = segment ℝ x y := by
  have hx := left_mem_segment ℝ x y
  have hy := right_mem_segment ℝ x y
  refine Set.Subset.antisymm (Set.union_subset ((convex_segment x y).segment_subset hx hz)
    ((convex_segment x y).segment_subset hz hy)) ?_
  have hline : z ∈ Set.range (AffineMap.lineMap x y : ℝ → Point) := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, _, rfl⟩ := hz
    exact ⟨t, rfl⟩
  have hx' : x ∈ segment ℝ x z ∪ segment ℝ z y := Or.inl (left_mem_segment ℝ x z)
  have hy' : y ∈ segment ℝ x z ∪ segment ℝ z y := Or.inr (right_mem_segment ℝ z y)
  apply (openSegment_subset_iff_segment_subset hx' hy').mp
  refine (openSegment_subset_union x y hline).trans (Set.insert_subset_iff.mpr ⟨?_, ?_⟩)
  · exact Or.inl (right_mem_segment ℝ x z)
  · exact Set.union_subset (fun _ hp => Or.inl (openSegment_subset_segment ℝ x z hp))
      (fun _ hp => Or.inr (openSegment_subset_segment ℝ z y hp))

/-- When the chain length equals the endpoint distance, its trace is the endpoint segment. -/
theorem trace_eq_segment_of_length_eq {x y : Point} {l : List Point}
    (hlen : chainLen x l y = dist x y) : trace x l y = segment ℝ x y := by
  induction l generalizing x with
  | nil => rfl
  | cons z l ih =>
      change dist x z + chainLen z l y = dist x y at hlen
      have htail : chainLen z l y = dist z y := by
        exact le_antisymm ((add_le_add_iff_left (dist x z)).mp (hlen.le.trans (dist_triangle x z y)))
          (dist_le_chainLen z l y)
      have hdist : dist x z + dist z y = dist x y := htail ▸ hlen
      have hz : z ∈ segment ℝ x y := (dist_add_dist_eq_iff.mp hdist).mem_segment
      change segment ℝ x z ∪ trace z l y = segment ℝ x y
      rw [ih (x := z) htail, segment_split hz]

/-- At equality in the four-face bound, the trace is a single segment and every point on its
open segment has all four barycentric coordinates positive. -/
theorem fourFacePath_straight {v : Face → Point} (hv : AffineIndependent ℝ v) (hs : Sector v)
    {x y : Point} {l : List Point} (hx : Inside v x) (hy : Inside v y)
    (hall : Visits v x l y) (heq : chainLen x l y = width v) :
    trace x l y = segment ℝ x y ∧ ∀ p ∈ openSegment ℝ x y, ∀ i : Face, 0 < bary v i p := by
  obtain ⟨_, hcomp, hd, _⟩ := fourFacePath_eq hv hs hall heq
  refine ⟨trace_eq_segment_of_length_eq (heq.trans hd.symm), ?_⟩
  intro p hp i
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hp
  rw [← hcomb, bary_combo v i x y a b hab]
  by_cases hix : i ∈ faces v x
  · have hiy : i ∉ faces v y := by
      rw [hcomp]
      exact fun hi => (Finset.mem_compl.mp hi) hix
    have hpy : 0 < bary v i y := lt_of_le_of_ne (hy i) (fun h => hiy (mem_faces.mpr h.symm))
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hx i)) (mul_pos hb hpy)
  · have hpx : 0 < bary v i x := lt_of_le_of_ne (hx i) (fun h => hix (mem_faces.mpr h.symm))
    exact add_pos_of_pos_of_nonneg (mul_pos ha hpx) (mul_nonneg hb.le (hy i))

end HearingTetrahedra.FourFacePaths
