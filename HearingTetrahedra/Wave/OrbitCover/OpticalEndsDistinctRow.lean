import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctLaw
import HearingTetrahedra.Wave.OrbitCover.TwoMirrorCover

/-!
# The rays of a least triangle with two mirror faces

A periodic ray through the corners of the least contact triangle meets two faces at once only at
the active corner, so a nearby ray that meets no active edge follows the image law. The ray is not
a time shift of its reverse, since it passes the other two corners in one order.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {i j k l : Face} {A B P Q : Point} {κ L : ℝ} {y : Path}

private theorem bary_pos_of_mem_segment {m : Face} {X Y x : Point} (hX : 0 < bary v m X)
    (hY : 0 < bary v m Y) (hx : x ∈ segment ℝ X Y) : 0 < bary v m x := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  rw [bary_combination m X Y hab]
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_add] at hab
    rw [← h, hab, zero_mul, zero_add, one_mul]
    exact hY
  · have := mul_pos h hX
    have := mul_nonneg hb hY.le
    linarith

/-- A point of a side that starts on two faces and ends off a face is the start or off the
face. -/
private theorem eq_or_bary_pos {m : Face} {X Y x : Point} (hX : 0 ≤ bary v m X)
    (hY : 0 < bary v m Y) (hx : x ∈ segment ℝ X Y) : x = X ∨ 0 < bary v m x := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  rcases hb.eq_or_lt with h | h
  · left
    rw [← h, add_zero] at hab
    rw [← h, hab, one_smul, zero_smul, add_zero]
  · right
    rw [bary_combination m X Y hab]
    have := mul_pos h hY
    have := mul_nonneg ha hX
    linarith

namespace MirrorTriangle

variable (T : MirrorTriangle v i j k l A B P Q κ L)

include T

/-- The positions of a ray through the corners lie on the sides of the triangle. -/
theorem mem_side (hy : y ∈ visitors v L A P Q) (t : ℝ) :
    y t ∈ segment ℝ A P ∨ y t ∈ segment ℝ P Q ∨ y t ∈ segment ℝ A Q := by
  have hper := PeriodicRay.periodic hy.1
  have key {X Y : Point} (hvis : OrderedVisits y L (A, X, Y))
      (hp : trianglePerimeter (A, X, Y) = L) :
      y t ∈ segment ℝ A X ∨ y t ∈ segment ℝ X Y ∨ y t ∈ segment ℝ Y A := by
    obtain ⟨t₀, t₁, t₂, h01, h12, h20, -, -, -, a1, a2, a3⟩ :=
      metricTrianglePath_of_lipschitz hper (lipschitz_of_periodicRay hy.1) hvis hp
    obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico T.pos t t₀
    rw [he]
    rcases le_total s t₁ with h | h
    · exact Or.inl (a1 s ⟨hs.1, h⟩).1
    rcases le_total s t₂ with h' | h'
    · exact Or.inr (Or.inl (a2 s ⟨h, h'⟩).1)
    · exact Or.inr (Or.inr (a3 s ⟨h', hs.2.le⟩).1)
  rcases ordered_or_flipped hper T.pos hy.2.1 hy.2.2.1 hy.2.2.2 with h | h
  · rcases key h T.perimeter with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (by rwa [segment_symm] at h1))
  · rcases key h T.swapMirror.perimeter with h1 | h1 | h1
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl (by rwa [segment_symm] at h1))
    · exact Or.inl (by rwa [segment_symm] at h1)

/-- The first corner is off the second mirror face, and so on: the coordinates at the corners. -/
theorem side_coordinates {x : Point}
    (hx : x ∈ segment ℝ A P ∨ x ∈ segment ℝ P Q ∨ x ∈ segment ℝ A Q) :
    x = A ∨ 0 < bary v i x ∧ 0 < bary v j x ∧ (0 < bary v k x ∨ 0 < bary v l x) := by
  have Pj : 0 < bary v j P := T.swapActive.P_off_i
  have Qi : 0 < bary v i Q := T.swapMirror.P_off_i
  have Qj : 0 < bary v j Q := T.swapMirror.swapActive.P_off_i
  have Qk : 0 < bary v k Q := T.swapMirror.P_off_l
  rcases hx with hx | hx | hx
  · rcases eq_or_bary_pos T.A_i.ge T.P_off_i hx with h | h
    · exact Or.inl h
    rcases eq_or_bary_pos T.A_j.ge Pj hx with h' | h'
    · exact Or.inl h'
    exact Or.inr ⟨h, h', Or.inr (bary_pos_of_mem_segment T.A_l T.P_off_l hx)⟩
  · refine Or.inr ⟨bary_pos_of_mem_segment T.P_off_i Qi hx, bary_pos_of_mem_segment Pj Qj hx, ?_⟩
    rcases eq_or_bary_pos T.P_k.ge Qk hx with h | h
    · exact Or.inr (h ▸ T.P_off_l)
    · exact Or.inl h
  · rcases eq_or_bary_pos T.A_i.ge Qi hx with h | h
    · exact Or.inl h
    rcases eq_or_bary_pos T.A_j.ge Qj hx with h' | h'
    · exact Or.inl h'
    exact Or.inr ⟨h, h', Or.inl (bary_pos_of_mem_segment T.A_k Qk hx)⟩

/-- The edge of the active faces is active. -/
theorem activeEdge : ActiveEdge v i j := by
  refine ⟨T.ne_ij, ?_⟩
  rintro ⟨n, -, he⟩
  refine T.active n ?_
  rw [he, div_div_cancel₀ Real.pi_ne_zero, Int.cast_natCast]

/-- **Nearby rays.** A periodic ray near a ray through the corners that meets no active edge
follows the image law. -/
theorem eventually_followsImageLaw (hy : y ∈ visitors v L A P Q) :
    ∀ᶠ z in 𝓝 y, z ∈ rays v L → (∀ t, ¬ ActiveContact v (z t)) → FollowsImageLaw v z := by
  filter_upwards [eventually_contactFaces_subset (v := v) T.pos y] with z hz hzr hact
  refine followsImageLaw_of_card_le_one T.independent hzr fun t => ?_
  obtain ⟨s, hs⟩ := hz (PeriodicRay.periodic hzr) t
  have hzero {m : Face} (hm : m ∈ contactFaces v (z t)) : bary v m (y s) = 0 := by
    simpa [contactFaces] using hs hm
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hab
  have two : bary v a (z t) = 0 ∧ bary v b (z t) = 0 := by
    constructor
    · simpa [contactFaces] using ha
    · simpa [contactFaces] using hb
  rcases T.side_coordinates (T.mem_side hy s) with h | ⟨h1, h2, h3⟩
  · have hij {m : Face} (hm : bary v m (y s) = 0) : m = i ∨ m = j := by
      rw [h] at hm
      rcases T.cover m with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hm T.A_k.ne'
      · exact absurd hm T.A_l.ne'
    refine hact t ?_
    rcases hij (hzero ha) with e | e <;> rcases hij (hzero hb) with e' | e'
    · exact absurd (e.trans e'.symm) hab
    · exact ⟨i, j, T.activeEdge, mem_faces.mpr (e ▸ two.1), mem_faces.mpr (e' ▸ two.2)⟩
    · exact ⟨i, j, T.activeEdge, mem_faces.mpr (e' ▸ two.2), mem_faces.mpr (e ▸ two.1)⟩
    · exact absurd (e.trans e'.symm) hab
  · have hkl {m : Face} (hm : bary v m (y s) = 0) : m = k ∨ m = l := by
      rcases T.cover m with rfl | rfl | rfl | rfl
      · exact absurd hm h1.ne'
      · exact absurd hm h2.ne'
      · exact Or.inl rfl
      · exact Or.inr rfl
    have both : bary v k (y s) = 0 ∧ bary v l (y s) = 0 := by
      have ea := hzero ha
      have eb := hzero hb
      rcases hkl ea with e | e <;> rcases hkl eb with e' | e'
      · exact absurd (e.trans e'.symm) hab
      · exact ⟨e ▸ ea, e' ▸ eb⟩
      · exact ⟨e' ▸ eb, e ▸ ea⟩
      · exact absurd (e.trans e'.symm) hab
    rcases h3 with h3 | h3
    · exact h3.ne' both.1
    · exact h3.ne' both.2

private theorem not_ordered (hy : y ∈ rays v L) (hvis : OrderedVisits y L (A, P, Q)) :
    reversePath y ∉ range (timeShift y) := by
  rintro ⟨c, hc⟩
  have hper := PeriodicRay.periodic hy
  have hc' (u : ℝ) : y (u + c) = y (-u) := congrArg (fun f : Path => f u) hc
  obtain ⟨t₀, t₁, t₂, h01, h12, h20, e0, e1, e2, a1, a2, a3⟩ :=
    metricTrianglePath_of_lipschitz hper (lipschitz_of_periodicRay hy) hvis T.perimeter
  change y t₀ = A at e0
  change y t₁ = P at e1
  change MetricArc y A P t₀ t₁ at a1
  change MetricArc y P Q t₁ t₂ at a2
  change MetricArc y Q A t₂ (t₀ + L) at a3
  have Qi : 0 < bary v i Q := T.swapMirror.P_off_i
  have Qk : 0 < bary v k Q := T.swapMirror.P_off_l
  -- the first corner is visited once in a period
  have once {u : ℝ} (hu : y u = A) : ∃ n : ℤ, u = t₀ + n * L := by
    have h1 := toIcoMod_mem_Ico T.pos t₀ u
    have h2 : toIcoMod T.pos t₀ u = u - toIcoDiv T.pos t₀ u * L := by
      rw [toIcoMod, zsmul_eq_mul]
    set s := toIcoMod T.pos t₀ u with hs
    have h3 : y s = A := by
      rw [h2, hper.sub_int_mul_eq, hu]
    have h4 : s = t₀ := by
      rcases le_total s t₁ with h | h
      · have h5 := (a1 s ⟨h1.1, h⟩).2.1
        rw [h3, dist_self] at h5
        linarith
      rcases le_total s t₂ with h' | h'
      · have h5 := bary_pos_of_mem_segment T.P_off_i Qi (a2 s ⟨h, h'⟩).1
        rw [h3, T.A_i] at h5
        exact absurd h5 (lt_irrefl 0)
      · have h5 := (a3 s ⟨h', h1.2.le⟩).2.2
        rw [h3, dist_self] at h5
        linarith [h1.2]
    exact ⟨toIcoDiv T.pos t₀ u, by linarith⟩
  obtain ⟨n, hn⟩ := once (u := -t₀ + c) (by rw [hc', neg_neg, e0])
  -- the ray is symmetric about the first corner, so it visits the second corner on the last side
  have h1 : y (t₀ + L - (t₁ - t₀)) = P := by
    have h2 := hc' (-t₁)
    rw [neg_neg, e1] at h2
    rw [← h2, ← hper.sub_int_mul_eq (x := -t₁ + c) (n - 1)]
    congr 1
    push_cast
    linarith
  have hlast : t₂ ≤ t₀ + L - (t₁ - t₀) ∨ t₀ + L - (t₁ - t₀) < t₂ := le_or_gt _ _
  have d1 : dist A P = t₁ - t₀ := by
    have h2 := (a1 t₁ ⟨h01, le_rfl⟩).2.1
    rwa [e1] at h2
  have d3 : dist Q A = t₀ + L - t₂ := by
    have h2 := (a3 t₂ ⟨le_rfl, h20⟩).2.2
    change y t₂ = Q at e2
    rwa [e2] at h2
  rcases hlast with h | h
  · have h2 := bary_pos_of_mem_segment Qk T.A_k (a3 _ ⟨h, by linarith⟩).1
    rw [h1, T.P_k] at h2
    exact absurd h2 (lt_irrefl 0)
  · have h3 : t₁ ≤ t₀ + L - (t₁ - t₀) := by
      have h4 := dist_triangle P Q A
      have h5 := T.perimeter
      rw [dist_comm P A] at h4
      linarith
    have h4 := (a2 _ ⟨h3, h.le⟩).2.1
    rw [h1, dist_self] at h4
    -- the path would run back along the first side, so the third corner lies on this side
    have h5 : dist P Q + dist Q A = dist P A := by
      have h6 := T.perimeter
      rw [dist_comm P A]
      linarith
    have h6 : Q ∈ segment ℝ P A := mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp h5)
    have h7 := bary_pos_of_mem_segment T.P_off_l T.A_l h6
    rw [T.Q_l] at h7
    exact lt_irrefl 0 h7

/-- **The ray of a least triangle does not run back on itself.** The reverse of a periodic ray
through the corners is not a time shift of the ray. -/
theorem reverse_notMem_orbit (hy : y ∈ visitors v L A P Q) :
    reversePath y ∉ range (timeShift y) := by
  rcases ordered_or_flipped (PeriodicRay.periodic hy.1) T.pos hy.2.1 hy.2.2.1 hy.2.2.2 with h | h
  · exact T.not_ordered hy.1 h
  · exact T.swapMirror.not_ordered hy.1 h

end MirrorTriangle

/-- A periodic ray that traces a two-mirror row visits the corners of the least triangle. -/
theorem mem_visitors_of_carries {hv : AffineIndependent ℝ v} {hL : 0 < L}
    (R : PhysicalRow v hv L hL) (T : MirrorTriangle v i j k l (mirrorFoot v R.ρ R.s) B P Q κ L)
    (hy : y ∈ rays v L) (hcar : Carries v L (range (timeShift y)) R.contact) :
    y ∈ visitors v L (mirrorFoot v R.ρ R.s) P Q := by
  have hcontact : R.contact = contactSet (mirrorFoot v R.ρ R.s, P, Q) := by
    rcases T.corners_of_feasible R.cycle_contact R.cycle_feasible R.cycle_clock with h | h
    · rw [PhysicalRow.contact, h]
    · rw [PhysicalRow.contact, h, contactSet, contactSet]
      change convexHull ℝ {mirrorFoot v R.ρ R.s, Q, P} = convexHull ℝ {mirrorFoot v R.ρ R.s, P, Q}
      rw [pair_comm]
  obtain ⟨q, hq, hqf, hqp, x, ⟨c, rfl⟩, t₀, t₁, t₂, -, -, -, e₀, e₁, e₂⟩ := hcar
  refine ⟨hy, T.corners_mem hqf hqp (hq.trans hcontact) (C := {u | ∃ t, y t = u}) ?_⟩
  intro u hu
  simp only [mem_insert_iff, mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨t₀ + c, e₀⟩
  · exact ⟨t₁ + c, e₁⟩
  · exact ⟨t₂ + c, e₂⟩

/-- **One row on an orbit.** Two rows traced by the time shifts of one ray have the same contact
set, if one of them is a two-mirror row. -/
theorem contact_eq_of_carries {hv : AffineIndependent ℝ v} {hL : 0 < L}
    (R : PhysicalRow v hv L hL) (hR : R.row.owner = .c3) (hy : y ∈ rays v L)
    (hcar : Carries v L (range (timeShift y)) R.contact) {S : Set Point}
    (hS : Carries v L (range (timeShift y)) S) : S = R.contact := by
  obtain ⟨P, Q, κ, T⟩ := leastTriangle_of_row R hR
  have hV := mem_visitors_of_carries R T hy hcar
  have hcontact : R.contact = contactSet (mirrorFoot v R.ρ R.s, P, Q) := by
    rcases T.corners_of_feasible R.cycle_contact R.cycle_feasible R.cycle_clock with h | h
    · rw [PhysicalRow.contact, h]
    · rw [PhysicalRow.contact, h, contactSet, contactSet]
      change convexHull ℝ {mirrorFoot v R.ρ R.s, Q, P} = convexHull ℝ {mirrorFoot v R.ρ R.s, P, Q}
      rw [pair_comm]
  obtain ⟨q, hq, hqf, hqp, x, ⟨c, rfl⟩, t₀, t₁, t₂, -, -, -, e₀, -, -⟩ := hS
  have e₀' : y (t₀ + c) = q.1 := e₀
  have h0 : q.1 = mirrorFoot v R.ρ R.s := by
    obtain ⟨a, b, hab, ha, hb⟩ := hqf.2.2.2.1
    rw [← e₀'] at ha hb ⊢
    have ea := mem_faces.mp ha
    have eb := mem_faces.mp hb
    rcases T.side_coordinates (T.mem_side hV (t₀ + c)) with h | ⟨h1, h2, h3⟩
    · exact h
    exfalso
    have hkl {m : Face} (hm : bary v m (y (t₀ + c)) = 0) : m = R.ρ 2 ∨ m = R.ρ 3 := by
      rcases T.cover m with rfl | rfl | h | h
      · exact absurd hm h1.ne'
      · exact absurd hm h2.ne'
      · exact Or.inl h
      · exact Or.inr h
    have both : bary v (R.ρ 2) (y (t₀ + c)) = 0 ∧ bary v (R.ρ 3) (y (t₀ + c)) = 0 := by
      rcases hkl ea with e | e <;> rcases hkl eb with e' | e'
      · exact absurd (e.trans e'.symm) hab.1
      · exact ⟨e ▸ ea, e' ▸ eb⟩
      · exact ⟨e' ▸ eb, e ▸ ea⟩
      · exact absurd (e.trans e'.symm) hab.1
    rcases h3 with h3 | h3
    · exact h3.ne' both.1
    · exact h3.ne' both.2
  rw [← hq, hcontact]
  rcases T.corners_of_feasible h0 hqf hqp with h | h
  · rw [h]
  · rw [h, contactSet, contactSet]
    change convexHull ℝ {mirrorFoot v R.ρ R.s, Q, P} = convexHull ℝ {mirrorFoot v R.ρ R.s, P, Q}
    rw [pair_comm]

end HearingTetrahedra.Wave.OrbitCover
