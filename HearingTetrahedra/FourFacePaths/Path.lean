import HearingTetrahedra.FourFacePaths.Polygon

/-!
# Polygonal paths through all four faces

For the length bound, sum the barycentric changes over the face labels still to be visited on
each leg. The strict gradient bound forces the same two labels to remain on every leg of
positive length when the path attains the width.
-/

namespace HearingTetrahedra.FourFacePaths

open TetraGram
open scoped RealInnerProductSpace

/-- The decrease of a sum of selected coordinates times the width is bounded by the leg length.
On a positive length leg, equality forces the sum to have two labels. -/
private theorem bary_leg_bound {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hs : Sector v) (s : Finset Face) (x y : Point) :
    width v * ((∑ i ∈ s, bary v i x) - ∑ i ∈ s, bary v i y) ≤ dist x y ∧
      (width v * ((∑ i ∈ s, bary v i x) - ∑ i ∈ s, bary v i y) = dist x y →
        0 < dist x y → s.card = 2) := by
  have hsum : (∑ i ∈ s, bary v i x) - (∑ i ∈ s, bary v i y) =
      ⟪∑ i ∈ s, grad v i, x - y⟫ := by
    rw [← Finset.sum_sub_distrib, sum_inner]
    exact Finset.sum_congr rfl fun i _ => bary_sub v i x y
  have hstep : width v * ((∑ i ∈ s, bary v i x) - ∑ i ∈ s, bary v i y) ≤
      (width v * ‖∑ i ∈ s, grad v i‖) * dist x y := by
    rw [hsum, dist_eq_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (width_pos v hv).le
  have hle : (width v * ‖∑ i ∈ s, grad v i‖) * dist x y ≤ dist x y := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (grad_bound v hv hs s) (dist_nonneg : 0 ≤ dist x y)
  refine ⟨hstep.trans hle, ?_⟩
  intro heq hpos
  by_cases hcard : s.card = 2
  · exact hcard
  · have hlt : (width v * ‖∑ i ∈ s, grad v i‖) * dist x y < dist x y := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (grad_strict v hv hs s hcard) hpos
    exact ((lt_of_le_of_lt hstep hlt).ne heq).elim

/-- Face labels visited at the current point contribute zero to its coordinate sum. -/
private theorem sum_bary_sdiff (v : Face → Point) (s : Finset Face) (x : Point) :
    (∑ i ∈ s \ faces v x, bary v i x) = ∑ i ∈ s, bary v i x := by
  refine Finset.sum_subset Finset.sdiff_subset ?_
  intro i hi hnot
  apply mem_faces.mp
  by_cases hz : i ∈ faces v x
  · exact hz
  · exact (hnot (Finset.mem_sdiff.mpr ⟨hi, hz⟩)).elim

/-- A polygonal path of length zero has all its points equal to its initial point. -/
private theorem chainLen_zero_points {x y : Point} {l : List Point}
    (h : chainLen x l y = 0) : y = x ∧ ∀ z ∈ l, z = x := by
  induction l generalizing x with
  | nil => exact ⟨(dist_eq_zero.mp h).symm, fun _ hz => nomatch hz⟩
  | cons z l ih =>
      change dist x z + chainLen z l y = 0 at h
      have htail : 0 ≤ chainLen z l y := dist_nonneg.trans (dist_le_chainLen z l y)
      obtain ⟨hxz, hz⟩ := (add_eq_zero_iff_of_nonneg dist_nonneg htail).mp h
      have heq := dist_eq_zero.mp hxz
      subst x
      obtain ⟨hy, hpts⟩ := ih (x := z) hz
      exact ⟨hy, fun p hp => (List.mem_cons.mp hp).elim id (hpts p)⟩

/-- A path visiting a set of faces pays at least the width times their initial barycentric
sum. At equality with positive length, exactly two labels are still unvisited at the start.
Both are visited at the endpoint and neither is visited at a different intermediate point. -/
private theorem remaining_faces_bound {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hs : Sector v) (l : List Point) (x y : Point) (s : Finset Face)
    (hvisit : ∀ i ∈ s, i ∈ faces v x ∨ (∃ z ∈ l, i ∈ faces v z) ∨ i ∈ faces v y) :
    width v * (∑ i ∈ s, bary v i x) ≤ chainLen x l y ∧
      (width v * (∑ i ∈ s, bary v i x) = chainLen x l y → 0 < chainLen x l y →
        (s \ faces v x).card = 2 ∧ s \ faces v x ⊆ faces v y ∧
          ∀ p ∈ l, p ≠ y → ∀ i ∈ s \ faces v x, i ∉ faces v p) := by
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
      have hsum : (∑ i ∈ t, bary v i x) = ∑ i ∈ s, bary v i x := sum_bary_sdiff v s x
      have hstep := bary_leg_bound hv hs t x y
      rw [hzero, sub_zero, hsum] at hstep
      exact ⟨hstep.1, fun heq hp => ⟨hstep.2 heq hp, hty, fun _ h => nomatch h⟩⟩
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
      obtain ⟨hrest, hrest_eq⟩ := ih z t htvisit
      obtain ⟨hstep, hstep_eq⟩ := bary_leg_bound hv hs t x z
      have hsum : (∑ i ∈ t, bary v i x) = ∑ i ∈ s, bary v i x := sum_bary_sdiff v s x
      have hsplit : width v * (∑ i ∈ s, bary v i x) =
          width v * ((∑ i ∈ t, bary v i x) - ∑ i ∈ t, bary v i z) +
            width v * (∑ i ∈ t, bary v i z) := by
        rw [← mul_add, sub_add_cancel, hsum]
      refine ⟨by rw [hsplit]; exact add_le_add hstep hrest, ?_⟩
      intro heq hpos
      rw [hsplit] at heq
      have hstep' := le_antisymm hstep
        (le_of_not_gt fun h => (add_lt_add_of_lt_of_le h hrest).ne heq)
      have hrest' := le_antisymm hrest
        (le_of_not_gt fun h => (add_lt_add_of_le_of_lt hstep h).ne heq)
      by_cases htail : 0 < chainLen z l y
      · obtain ⟨hcard, hsub, hinterior⟩ := hrest_eq hrest' htail
        have hsame : t \ faces v z = t := by
          by_cases hxz : x = z
          · subst z
            exact Finset.Subset.antisymm Finset.sdiff_subset
              (fun _ hi => Finset.mem_sdiff.mpr ⟨hi, (Finset.mem_sdiff.mp hi).2⟩)
          · have hcardt := hstep_eq hstep' (dist_pos.mpr hxz)
            exact Finset.eq_of_subset_of_card_le Finset.sdiff_subset (hcardt.trans hcard.symm).le
        rw [hsame] at hcard hsub hinterior
        refine ⟨hcard, hsub, ?_⟩
        intro p hp hpy i hi
        rcases List.mem_cons.mp hp with hpz | hp
        · subst p
          have hi' : i ∈ t \ faces v z := by rwa [hsame]
          exact (Finset.mem_sdiff.mp hi').2
        · exact hinterior p hp hpy i hi
      · have hzlen : chainLen z l y = 0 := le_antisymm (le_of_not_gt htail)
          (dist_nonneg.trans (dist_le_chainLen z l y))
        obtain ⟨hyz, hzpts⟩ := chainLen_zero_points hzlen
        have hdist : 0 < dist x z := by
          change 0 < dist x z + chainLen z l y at hpos
          simpa only [hzlen, add_zero] using hpos
        refine ⟨hstep_eq hstep' hdist, ?_, ?_⟩
        · intro i hi
          rcases htvisit i hi with hiz | ⟨p, hp, hip⟩ | hiy
          · simpa only [hyz] using hiz
          · simpa only [hyz, hzpts p hp] using hip
          · exact hiy
        · intro p hp hpy
          have hpz : p = z := (List.mem_cons.mp hp).elim id (hzpts p)
          exact (hpy (hpz.trans hyz.symm)).elim

/-- For a visit to all four faces, the initial sum is one and the remaining labels are
the complement of the initial face labels. -/
private theorem all_faces_bound {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hs : Sector v) {x y : Point} {l : List Point} (hall : Visits v x l y) :
    width v ≤ chainLen x l y ∧
      (width v = chainLen x l y → 0 < chainLen x l y →
        (faces v x)ᶜ.card = 2 ∧ (faces v x)ᶜ ⊆ faces v y ∧
          ∀ p ∈ l, p ≠ y → ∀ i ∈ (faces v x)ᶜ, i ∉ faces v p) := by
  simpa only [bary_sum, mul_one, ← Finset.compl_eq_univ_sdiff] using
    remaining_faces_bound hv hs l x y Finset.univ (fun i _ => hall i)

/-- A polygonal path visiting all four face planes has length at least the width. -/
theorem fourFacePath {v : Face → Point} (hv : AffineIndependent ℝ v) (hs : Sector v)
    {x y : Point} {l : List Point} (hall : Visits v x l y) : width v ≤ chainLen x l y :=
  (all_faces_bound hv hs hall).1

/-- A path attaining the width connects points with complementary pairs of face labels,
its endpoints are at distance equal to the width, and its intermediate contacts can only
occur at those endpoints. -/
theorem fourFacePath_eq {v : Face → Point} (hv : AffineIndependent ℝ v) (hs : Sector v)
    {x y : Point} {l : List Point} (hall : Visits v x l y) (heq : chainLen x l y = width v) :
    (faces v x).card = 2 ∧ faces v y = (faces v x)ᶜ ∧ dist x y = width v ∧
      ∀ z ∈ l, (faces v z).Nonempty → z = x ∨ z = y := by
  have hrev : Visits v y l.reverse x := by
    intro i
    rcases hall i with hix | ⟨p, hp, hip⟩ | hiy
    · exact Or.inr (Or.inr hix)
    · exact Or.inr (Or.inl ⟨p, List.mem_reverse.mpr hp, hip⟩)
    · exact Or.inl hiy
  have hrev_eq := (chainLen_reverse x l y).trans heq
  have hpos := width_pos v hv
  have hpos_forward : 0 < chainLen x l y := heq.symm ▸ hpos
  have hpos_backward : 0 < chainLen y l.reverse x := hrev_eq.symm ▸ hpos
  obtain ⟨hcardx, hsub, hxno⟩ := (all_faces_bound hv hs hall).2 heq.symm hpos_forward
  obtain ⟨hcardy, _, hyno⟩ := (all_faces_bound hv hs hrev).2 hrev_eq.symm hpos_backward
  have hcard (s : Finset Face) (hc : (sᶜ).card = 2) : s.card = 2 := by
    have hsum := Finset.card_add_card_compl s
    rw [hc, Fintype.card_fin] at hsum
    omega
  have hcomp : faces v y = (faces v x)ᶜ :=
    (Finset.eq_of_subset_of_card_le hsub ((hcard _ hcardy).trans hcardx.symm).le).symm
  have hend : Visits v x [] y := by
    intro i
    by_cases hi : i ∈ faces v x
    · exact Or.inl hi
    · exact Or.inr (Or.inr (hsub (Finset.mem_compl.mpr hi)))
  have hdist : dist x y = width v := le_antisymm ((dist_le_chainLen x l y).trans_eq heq)
    (fourFacePath hv hs hend)
  refine ⟨hcard _ hcardx, hcomp, hdist, ?_⟩
  intro z hz hzface
  by_cases hzx : z = x
  · exact Or.inl hzx
  · by_cases hzy : z = y
    · exact Or.inr hzy
    · exfalso
      obtain ⟨i, hi⟩ := hzface
      by_cases hix : i ∈ faces v x
      · have hiy : i ∈ (faces v y)ᶜ := by simpa only [hcomp, compl_compl] using hix
        exact hyno z (List.mem_reverse.mpr hz) hzx i hiy hi
      · exact hxno z hz hzy i (Finset.mem_compl.mpr hix) hi

end HearingTetrahedra.FourFacePaths
