import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedMetric
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedReverse
import HearingTetrahedra.Wave.OrbitCover.Component
import HearingTetrahedra.Wave.OrbitCover.RowMirrorTriangle
import HearingTetrahedra.Wave.OrbitCover.TwoMirrorNeighbour
import HearingTetrahedra.Wave.RowEvaluation.OrbitCoverStatements

/-!
# The carrier of a two-mirror row is one orbit and its reverse

The periodic rays that visit the three corners of the least triangle are the time shifts of one
ray and of its reverse. They form a compact set, and nearby periodic rays belong to it.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point} {i j k l : Face} {A B P Q : Point} {κ L : ℝ}

/-- A periodic path that visits three points visits them in one of the two cyclic orders. -/
theorem ordered_or_flipped {y : Path} (hy : Function.Periodic y L) (hL : 0 < L)
    (hA : ∃ t, y t = A) (hP : ∃ t, y t = P) (hQ : ∃ t, y t = Q) :
    OrderedVisits y L (A, P, Q) ∨ OrderedVisits y L (A, Q, P) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨p, hp, ep⟩ : ∃ t ∈ Ico a (a + L), y t = P := by
    obtain ⟨t, rfl⟩ := hP
    obtain ⟨s, hs, h1⟩ := hy.exists_mem_Ico hL t a
    exact ⟨s, hs, h1.symm⟩
  obtain ⟨q, hq, eq⟩ : ∃ t ∈ Ico a (a + L), y t = Q := by
    obtain ⟨t, rfl⟩ := hQ
    obtain ⟨s, hs, h1⟩ := hy.exists_mem_Ico hL t a
    exact ⟨s, hs, h1.symm⟩
  rcases le_total p q with h | h
  · exact Or.inl ⟨a, p, q, hp.1, h, hq.2.le, ha, ep, eq⟩
  · exact Or.inr ⟨a, q, p, hq.1, h, hp.2.le, ha, eq, ep⟩

/-- The periodic rays that visit three points. -/
def visitors (v : Face → Point) (L : ℝ) (A P Q : Point) : Set Path :=
  {z | z ∈ rays v L ∧ (∃ t, z t = A) ∧ (∃ t, z t = P) ∧ ∃ t, z t = Q}

/-- Time shifts keep the visited points. -/
theorem shift_mem_visitors {y : Path} (hy : y ∈ visitors v L A P Q) (c : ℝ) :
    shiftPath y c ∈ visitors v L A P Q := by
  have h1 (x : Point) (h : ∃ t, y t = x) : ∃ t, shiftPath y c t = x := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t - c, by change y (t - c + c) = x; rw [sub_add_cancel, ht]⟩
  exact ⟨periodicRay_shiftPath hy.1 c, h1 _ hy.2.1, h1 _ hy.2.2.1, h1 _ hy.2.2.2⟩

/-- Reversal keeps the visited points. -/
theorem reverse_mem_visitors {y : Path} (hy : y ∈ visitors v L A P Q) :
    reversePath y ∈ visitors v L A P Q := by
  have h1 (x : Point) (h : ∃ t, y t = x) : ∃ t, reversePath y t = x := by
    obtain ⟨t, ht⟩ := h
    exact ⟨-t, by change y (- -t) = x; rw [neg_neg, ht]⟩
  exact ⟨periodicRay_reversePath hy.1, h1 _ hy.2.1, h1 _ hy.2.2.1, h1 _ hy.2.2.2⟩

namespace MirrorTriangle

variable (T : MirrorTriangle v i j k l A B P Q κ L)

include T

/-- Two rays that visit the corners in the same order differ by a time shift. -/
theorem eq_shift {y z : Path} (hy : y ∈ rays v L) (hz : z ∈ rays v L)
    (h1 : OrderedVisits y L (A, P, Q)) (h2 : OrderedVisits z L (A, P, Q)) :
    z ∈ range (shiftPath y) := by
  obtain ⟨c, hc⟩ := metricTrianglePath_eq_shift
    (metricTrianglePath_of_lipschitz (PeriodicRay.periodic hy) (lipschitz_of_periodicRay hy) h1
      T.perimeter)
    (metricTrianglePath_of_lipschitz (PeriodicRay.periodic hz) (lipschitz_of_periodicRay hz) h2
      T.perimeter) (PeriodicRay.periodic hy) (PeriodicRay.periodic hz) T.pos
  exact ⟨c, hc.symm⟩

/-- The rays that visit the three corners are the time shifts of any one of them and of its
reverse. -/
theorem visitors_eq {y : Path} (hy : y ∈ visitors v L A P Q) :
    visitors v L A P Q = range (shiftPath y) ∪ range (shiftPath (reversePath y)) := by
  apply Subset.antisymm
  · intro z hz
    have yper := PeriodicRay.periodic hy.1
    have hrev := reverse_mem_visitors hy
    rcases ordered_or_flipped yper T.pos hy.2.1 hy.2.2.1 hy.2.2.2 with h1 | h1 <;>
      rcases ordered_or_flipped (PeriodicRay.periodic hz.1) T.pos hz.2.1 hz.2.2.1 hz.2.2.2
        with h2 | h2
    · exact Or.inl (T.eq_shift hy.1 hz.1 h1 h2)
    · exact Or.inr (T.swapMirror.eq_shift hrev.1 hz.1 (orderedVisits_flip yper h1) h2)
    · exact Or.inr (T.eq_shift hrev.1 hz.1 (orderedVisits_flip yper h1) h2)
    · exact Or.inl (T.swapMirror.eq_shift hy.1 hz.1 h1 h2)
  · rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact shift_mem_visitors hy c
    · exact shift_mem_visitors (reverse_mem_visitors hy) c

/-- Rays close to a ray that visits the corners in order visit the corners. -/
theorem near_ordered (hreg : RegularAngle v i j A B) {y : Path} (hy : y ∈ rays v L)
    (h : OrderedVisits y L (A, P, Q)) :
    ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → z ∈ visitors v L A P Q := by
  have hm := metricTrianglePath_of_lipschitz (PeriodicRay.periodic hy)
    (lipschitz_of_periodicRay hy) h T.perimeter
  obtain ⟨a, p, q, h01, h12, -, ha, hp, hq, arc₁, arc₂, -⟩ := hm
  change y a = A at ha
  change y p = P at hp
  change y q = Q at hq
  have e₁ : dist A P = p - a := by
    have h1 := (arc₁ p ⟨h01, le_rfl⟩).2.1
    rw [hp] at h1
    exact h1
  have e₂ : dist P Q = q - p := by
    have h1 := (arc₂ q ⟨h12, le_rfl⟩).2.1
    rw [hq] at h1
    exact h1
  have h1 := T.eventually_visits hreg (periodicRay_shiftPath hy a)
    (by change y (0 + a) = A; rw [zero_add, ha])
    (by change y (dist A P + a) = P; rw [e₁, sub_add_cancel, hp])
    (by
      change y (dist A P + dist P Q + a) = Q
      rw [e₁, e₂, ← hq]
      congr 1
      ring)
  filter_upwards [((continuous_shiftPath_apply a).tendsto y).eventually h1] with z hz hzr
  obtain ⟨t₀, t₁, t₂, -, -, -, z₀, z₁, z₂⟩ := hz (periodicRay_shiftPath hzr a)
  exact ⟨hzr, ⟨t₀ + a, z₀⟩, ⟨t₁ + a, z₁⟩, ⟨t₂ + a, z₂⟩⟩

/-- Rays close to a ray that visits the corners visit the corners. -/
theorem near_visitors (hreg : RegularAngle v i j A B) {y : Path}
    (hy : y ∈ visitors v L A P Q) :
    ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → z ∈ visitors v L A P Q := by
  rcases ordered_or_flipped (PeriodicRay.periodic hy.1) T.pos hy.2.1 hy.2.2.1 hy.2.2.2
    with h | h
  · exact T.near_ordered hreg hy.1 h
  · filter_upwards [T.swapMirror.near_ordered hreg hy.1 h] with z hz hzr
    obtain ⟨h1, h2, h3, h4⟩ := hz hzr
    exact ⟨h1, h2, h4, h3⟩

/-- The component of a ray that visits the corners consists of such rays. -/
theorem component_subset (hreg : RegularAngle v i j A B) {y : Path}
    (hy : y ∈ visitors v L A P Q) :
    connectedComponentIn (rays v L) y ⊆ visitors v L A P Q := by
  apply component_subset_of_isolated hy.1 hy
  · rw [T.visitors_eq hy]
    exact (isClosed_range_shift hy.1 T.pos).union
      (isClosed_range_shift (reverse_mem_visitors hy).1 T.pos)
  · exact fun z hz => T.near_visitors hreg hz

/-- A least contact triangle with the first foot as its first corner has the corners of the
least triangle. -/
theorem corners_of_feasible {q : Triple} (h0 : q.1 = A) (hf : FeasibleTriangle v q)
    (hp : trianglePerimeter q = L) : q = (A, P, Q) ∨ q = (A, Q, P) := by
  obtain ⟨a, x, y⟩ := q
  change a = A at h0
  subst h0
  obtain ⟨-, -, -, -, hall⟩ := hf
  change dist a x + dist x y + dist y a = L at hp
  have hk := (hall k).resolve_left fun h => T.A_k.ne' (mem_faces.mp h)
  have hl := (hall l).resolve_left fun h => T.A_l.ne' (mem_faces.mp h)
  simp only [mem_faces] at hk hl
  have never {p : Point} (h1 : bary v k p = 0) (h2 : bary v l p = 0)
      (h3 : dist a p + dist p a ≤ L) : False := by
    obtain ⟨-, h4, h5⟩ := T.triangle T.A_i T.A_j h1 h2 (by rw [dist_self]; linarith)
    exact T.corners_ne (h4.symm.trans h5)
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · exact (never hk hl (by linarith [dist_triangle x y a])).elim
  · obtain ⟨-, h1, h2⟩ := T.triangle T.A_i T.A_j hk hl hp.le
    exact Or.inl (by rw [h1, h2])
  · obtain ⟨-, h1, h2⟩ := T.triangle T.A_i T.A_j hk hl
      (by linarith [dist_comm a x, dist_comm x y, dist_comm y a])
    exact Or.inr (by rw [h1, h2])
  · exact (never hk hl (by linarith [dist_triangle a x y])).elim

/-- A triangle in the solid with the hull of the least triangle and the same perimeter has the
same corners. -/
theorem corners_mem {q : Triple} (hf : FeasibleTriangle v q) (hp : trianglePerimeter q = L)
    (hh : contactSet q = contactSet (A, P, Q)) {C : Set Point} (hC : ({q.1, q.2.1, q.2.2} :
      Set Point) ⊆ C) : A ∈ C ∧ P ∈ C ∧ Q ∈ C := by
  obtain ⟨a, x, y⟩ := q
  obtain ⟨i₁, i₂, i₃, -, -⟩ := hf
  change Inside v a at i₁
  change Inside v x at i₂
  change Inside v y at i₃
  change dist a x + dist x y + dist y a = L at hp
  change ({a, x, y} : Set Point) ⊆ C at hC
  have hin (u : Point) (hu : u ∈ ({a, x, y} : Set Point)) : Inside v u := by
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact i₁
    · exact i₂
    · exact i₃
  have corner (p : Point) (hp' : p ∈ ({A, P, Q} : Set Point)) (f : Point →ₗ[ℝ] ℝ) (c : ℝ)
      (h0 : f p + c = 0) (hf0 : ∀ u ∈ ({a, x, y} : Set Point), 0 ≤ f u + c) :
      ∃ u ∈ ({a, x, y} : Set Point), f u + c = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : p ∈ convexHull ℝ ({a, x, y} : Set Point) := by
      have h2 : p ∈ contactSet (A, P, Q) := subset_convexHull ℝ _ hp'
      rw [← hh] at h2
      exact h2
    have h2 : convexHull ℝ ({a, x, y} : Set Point) ⊆ {u | -c < f u} :=
      convexHull_min (fun u hu => by
        have h3 := lt_of_le_of_ne (hf0 u hu) (hcon u hu).symm
        change -c < f u
        linarith) (convex_halfSpace_gt f.isLinear _)
    have h3 : -c < f p := h2 h1
    linarith
  have hbary (m : Face) (p : Point) : bary v m p =
      (innerSL ℝ (grad v m)).toLinearMap p + bary v m 0 := by
    have h1 := bary_sub v m p 0
    rw [sub_zero] at h1
    change _ = ⟪grad v m, p⟫ + _
    linarith
  have visit (m : Face) (p : Point) (hp' : p ∈ ({A, P, Q} : Set Point)) (h0 : bary v m p = 0) :
      ∃ u ∈ ({a, x, y} : Set Point), bary v m u = 0 := by
    obtain ⟨u, hu, h1⟩ := corner p hp' (innerSL ℝ (grad v m)).toLinearMap (bary v m 0)
      (by rw [← hbary, h0]) (fun u hu => by rw [← hbary]; exact hin u hu m)
    exact ⟨u, hu, by rw [hbary, h1]⟩
  obtain ⟨u₀, m₀, e₀⟩ := corner A (by simp)
    ((innerSL ℝ (grad v i)).toLinearMap + (innerSL ℝ (grad v j)).toLinearMap)
    (bary v i 0 + bary v j 0) (by
      have h1 := hbary i A
      have h2 := hbary j A
      rw [T.A_i] at h1
      rw [T.A_j] at h2
      rw [LinearMap.add_apply]
      linarith) (fun u hu => by
      rw [LinearMap.add_apply]
      linarith [hbary i u, hbary j u, hin u hu i, hin u hu j])
  rw [LinearMap.add_apply] at e₀
  have e₁ : bary v i u₀ = 0 := by
    linarith [hbary i u₀, hbary j u₀, hin u₀ m₀ i, hin u₀ m₀ j]
  have e₂ : bary v j u₀ = 0 := by
    linarith [hbary i u₀, hbary j u₀, hin u₀ m₀ i, hin u₀ m₀ j]
  obtain ⟨u₁, m₁, e₃⟩ := visit k P (by simp) T.P_k
  obtain ⟨u₂, m₂, e₄⟩ := visit l Q (by simp) T.Q_l
  have hle : dist u₀ u₁ + dist u₁ u₂ + dist u₂ u₀ ≤ L := by
    have t₁ := dist_triangle a x y
    have t₂ := dist_triangle x y a
    have t₃ := dist_triangle y a x
    have c₁ := dist_comm a x
    have c₂ := dist_comm x y
    have c₃ := dist_comm y a
    have n₁ : 0 ≤ dist a x := dist_nonneg
    have n₂ : 0 ≤ dist x y := dist_nonneg
    have n₃ : 0 ≤ dist y a := dist_nonneg
    simp only [mem_insert_iff, mem_singleton_iff] at m₀ m₁ m₂
    rcases m₀ with rfl | rfl | rfl <;> rcases m₁ with rfl | rfl | rfl <;>
      rcases m₂ with rfl | rfl | rfl <;> (try rw [dist_self]) <;> linarith
  obtain ⟨h1, h2, h3⟩ := T.triangle e₁ e₂ e₃ e₄ hle
  exact ⟨h1 ▸ hC m₀, h2 ▸ hC m₁, h3 ▸ hC m₂⟩

end MirrorTriangle

/-- The carrier of a two-mirror row whose frozen angle is not optical consists of the time shifts
of any of its rays and of the reversed ray. -/
theorem twoMirrorOrbitCover : RowEvaluation.TwoMirrorOrbitCover := by
  intro v hv _ L hL _ n rows _ i hrow K hK hcar y hy
  obtain ⟨p, r, κ, T, hreg⟩ := mirrorTriangle_of_row (rows i) hrow
  set A := mirrorFoot v (rows i).ρ (rows i).s
  have hcontact : (rows i).contact = contactSet (A, p, r) := by
    rcases T.corners_of_feasible (rows i).cycle_contact (rows i).cycle_feasible
      (rows i).cycle_clock with h | h
    · rw [PhysicalRow.contact, h]
    · rw [PhysicalRow.contact, h, contactSet, contactSet]
      change convexHull ℝ {A, r, p} = convexHull ℝ {A, p, r}
      rw [pair_comm]
  obtain ⟨q, hq, hqf, hqp, x, hx, t₀, t₁, t₂, -, -, -, e₀, e₁, e₂⟩ := hcar
  have hray := carrier_subset hK
  have hxV : x ∈ visitors v L A p r := by
    refine ⟨hray hx, T.corners_mem hqf hqp (hq.trans hcontact) (C := {u | ∃ t, x t = u}) ?_⟩
    intro u hu
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨t₀, e₀⟩
    · exact ⟨t₁, e₁⟩
    · exact ⟨t₂, e₂⟩
  have hrev : ∀ w ∈ rays v L, reversePath w ∈ rays v L := fun w hw => periodicRay_reversePath hw
  obtain ⟨z, hz, rfl⟩ := hK
  have cover : carrierOf v L z ⊆ visitors v L A p r := by
    rw [← carrierOf_eq_of_mem hz hrev hx]
    exact union_subset (T.component_subset hreg hxV)
      (T.component_subset hreg (reverse_mem_visitors hxV))
  have hyV := cover hy
  have orbit := T.visitors_eq hyV
  apply Subset.antisymm
  · intro w hw
    have h1 := cover hw
    rw [orbit] at h1
    exact h1
  · rw [← carrierOf_eq_of_mem hz hrev hy]
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact Or.inl (mem_connectedComponentIn_shift
        (fun d => periodicRay_shiftPath hyV.1 d) c)
    · exact Or.inr (mem_connectedComponentIn_shift
        (fun d => periodicRay_shiftPath (reverse_mem_visitors hyV).1 d) c)

end HearingTetrahedra.Wave.OrbitCover
