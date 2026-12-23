import HearingTetrahedra.FourFacePaths.VertexExclusion

/-!
# The length of a path that meets four faces

A polygonal path inside the tetrahedron whose trace meets all four faces has length at least the
smaller of the width and the least altitude.
-/

namespace HearingTetrahedra.FourFacePaths

open FourFacePaths TetraGram
open scoped RealInnerProductSpace

variable {v : Face → Point}

/-- Every barycentric gradient of a nondegenerate tetrahedron is nonzero. -/
private theorem bary_gradient_ne_zero (hv : AffineIndependent ℝ v) (i : Face) : grad v i ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  have h := bary_sub v i (v i) (v j)
  rw [bary_vertex v hv, bary_vertex v hv, if_pos rfl, if_neg hj.symm, sub_zero] at h
  intro hz
  rw [hz, inner_zero_left] at h
  exact one_ne_zero h

/-- Summing gradients over complementary face sets gives vectors of equal norm. -/
private theorem norm_bary_gradient_sum_compl (v : Face → Point) (s : Finset Face) :
    ‖∑ i ∈ s, grad v i‖ = ‖∑ i ∈ sᶜ, grad v i‖ := by
  have h := (Finset.sum_add_sum_compl s (grad v)).trans (grad_sum v)
  rw [eq_neg_of_add_eq_zero_left h, norm_neg]

/-- The least altitude bounds displacement in a single barycentric gradient direction. -/
private theorem min_mul_bary_gradient_le (hv : AffineIndependent ℝ v) (i : Face) :
    min (width v) (minAltitude v) * ‖grad v i‖ ≤ 1 := by
  have hn : 0 < ‖grad v i‖ := norm_pos_iff.mpr (bary_gradient_ne_zero hv i)
  apply (le_div_iff₀ hn).mp
  rw [one_div]
  have hi := (min_le_right (width v) (minAltitude v)).trans
    (Finset.inf'_le (altitude v) (Finset.mem_univ i))
  simpa only [altitude] using hi

/-- The smaller of the width and least altitude is positive. -/
private theorem min_bound_pos (hv : AffineIndependent ℝ v) :
    0 < min (width v) (minAltitude v) := by
  refine lt_min_iff.mpr ⟨width_pos v hv, ?_⟩
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    (fun i _ => inv_pos.mpr (norm_pos_iff.mpr (bary_gradient_ne_zero hv i)))

/-- The width bounds two-gradient sums and the least altitude bounds all other face sums. -/
private theorem min_mul_bary_gradient_sum_le (hv : AffineIndependent ℝ v) (s : Finset Face) :
    min (width v) (minAltitude v) * ‖∑ i ∈ s, grad v i‖ ≤ 1 := by
  have hcard : s.card ≤ 4 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ s
  by_cases htwo : s.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp htwo
    rw [Finset.sum_pair hij]
    have hp := pairWidth_pos v hv i j hij
    rw [pairWidth, inv_pos] at hp
    apply (le_div_iff₀ hp).mp
    rw [one_div]
    exact (min_le_left _ _).trans (width_le_pair v i j hij)
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases hcases with h | h | h | h
  · rw [Finset.card_eq_zero.mp h, Finset.sum_empty, norm_zero, mul_zero]
    exact zero_le_one
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.sum_singleton]
    exact min_mul_bary_gradient_le hv i
  · have hc : (sᶜ).card = 1 := by rw [Finset.card_compl, Fintype.card_fin, h]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    rw [norm_bary_gradient_sum_compl v s, hi, Finset.sum_singleton]
    exact min_mul_bary_gradient_le hv i
  · have hc : (sᶜ).card = 0 := by rw [Finset.card_compl, Fintype.card_fin, h]
    rw [norm_bary_gradient_sum_compl v s, Finset.card_eq_zero.mp hc, Finset.sum_empty,
      norm_zero, mul_zero]
    exact zero_le_one

/-- On one leg, the smaller geometric bound controls the change of any selected barycentric sum. -/
private theorem min_bary_leg_bound (hv : AffineIndependent ℝ v) (s : Finset Face) (x y : Point) :
    min (width v) (minAltitude v) * ((∑ i ∈ s, bary v i x) - ∑ i ∈ s, bary v i y) ≤
      dist x y := by
  have hsum : (∑ i ∈ s, bary v i x) - (∑ i ∈ s, bary v i y) =
      ⟪∑ i ∈ s, grad v i, x - y⟫ := by
    rw [← Finset.sum_sub_distrib, sum_inner]
    exact Finset.sum_congr rfl fun i _ => bary_sub v i x y
  have hstep : min (width v) (minAltitude v) *
      ((∑ i ∈ s, bary v i x) - ∑ i ∈ s, bary v i y) ≤
      (min (width v) (minAltitude v) * ‖∑ i ∈ s, grad v i‖) * dist x y := by
    rw [hsum, dist_eq_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (min_bound_pos hv).le
  have hle : (min (width v) (minAltitude v) * ‖∑ i ∈ s, grad v i‖) * dist x y ≤
      dist x y := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_mul_bary_gradient_sum_le hv s) dist_nonneg
  exact hstep.trans hle

/-- Faces already visited at a point do not change its selected barycentric sum. -/
private theorem min_sum_bary_sdiff (v : Face → Point) (s : Finset Face) (x : Point) :
    (∑ i ∈ s \ faces v x, bary v i x) = ∑ i ∈ s, bary v i x := by
  refine Finset.sum_subset Finset.sdiff_subset ?_
  intro i hi hnot
  apply mem_faces.mp
  by_cases hz : i ∈ faces v x
  · exact hz
  · exact (hnot (Finset.mem_sdiff.mpr ⟨hi, hz⟩)).elim

/-- A path visiting a selected set of faces pays the smaller geometric bound times
its initial sum of their barycentric coordinates. -/
private theorem min_remaining_faces_bound (hv : AffineIndependent ℝ v)
    (l : List Point) (x y : Point) (s : Finset Face)
    (hvisit : ∀ i ∈ s, i ∈ faces v x ∨ (∃ z ∈ l, i ∈ faces v z) ∨ i ∈ faces v y) :
    min (width v) (minAltitude v) * (∑ i ∈ s, bary v i x) ≤ chainLen x l y := by
  induction l generalizing x s with
  | nil =>
      let t := s \ faces v x
      have hty : t ⊆ faces v y := by
        intro i hi
        obtain ⟨his, hix⟩ := Finset.mem_sdiff.mp hi
        rcases hvisit i his with hix' | ⟨p, hp, _⟩ | hiy
        · exact (hix hix').elim
        · nomatch hp
        · exact hiy
      have hzero : (∑ i ∈ t, bary v i y) = 0 :=
        Finset.sum_eq_zero fun _ hi => mem_faces.mp (hty hi)
      have hsum : (∑ i ∈ t, bary v i x) = ∑ i ∈ s, bary v i x := min_sum_bary_sdiff v s x
      have hstep := min_bary_leg_bound hv t x y
      rw [hzero, sub_zero, hsum] at hstep
      exact hstep
  | cons z l ih =>
      let t := s \ faces v x
      have htvisit : ∀ i ∈ t, i ∈ faces v z ∨ (∃ p ∈ l, i ∈ faces v p) ∨ i ∈ faces v y := by
        intro i hi
        obtain ⟨his, hix⟩ := Finset.mem_sdiff.mp hi
        rcases hvisit i his with hix' | ⟨p, hp, hip⟩ | hiy
        · exact (hix hix').elim
        · rcases List.mem_cons.mp hp with hpz | hp
          · subst p
            exact Or.inl hip
          · exact Or.inr (Or.inl ⟨p, hp, hip⟩)
        · exact Or.inr (Or.inr hiy)
      have hrest := ih z t htvisit
      have hstep := min_bary_leg_bound hv t x z
      have hsum : (∑ i ∈ t, bary v i x) = ∑ i ∈ s, bary v i x := min_sum_bary_sdiff v s x
      have hsplit : min (width v) (minAltitude v) * (∑ i ∈ s, bary v i x) =
          min (width v) (minAltitude v) * ((∑ i ∈ t, bary v i x) - ∑ i ∈ t, bary v i z) +
            min (width v) (minAltitude v) * (∑ i ∈ t, bary v i z) := by
        rw [← mul_add, sub_add_cancel, hsum]
      rw [hsplit]
      exact add_le_add hstep hrest

/-- A polygonal path inside the tetrahedron meeting all four faces has length at least
`min (width v) (minAltitude v)`, with no sector hypothesis. -/
theorem fourFacePath_min {v : Face → Point} (hv : AffineIndependent ℝ v)
    {x y : Point} {l : List Point} (hx : Inside v x) (hl : ∀ p ∈ l, Inside v p)
    (hy : Inside v y) (hall : ∀ i : Face, ∃ p ∈ FourFacePaths.trace x l y, i ∈ faces v p) :
    min (width v) (minAltitude v) ≤ chainLen x l y := by
  have hvisit : Visits v x l y := (visits_iff_trace hx hl hy).mpr hall
  have hbound := min_remaining_faces_bound hv l x y Finset.univ (fun i _ => hvisit i)
  simpa only [bary_sum, mul_one] using hbound

end HearingTetrahedra.FourFacePaths
