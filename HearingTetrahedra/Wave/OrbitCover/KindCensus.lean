import HearingTetrahedra.Wave.OrbitCover.TwoMirrorCover
import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverOrbit

/-!
# The census of rows on a regular two-mirror carrier and on a planar carrier

The carrier of such a row is one orbit and its reverse. The three corners of the least triangle
are turns of the ray, so every least contact set which the carrier traces is the one of the row.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point} {L : ℝ} {A P Q W : Point}

/-- Each of three points lies on a face which misses the two others. -/
structure FaceCorners (v : Face → Point) (A P Q : Point) : Prop where
  /-- A face through the first point only. -/
  first : ∃ m : Face, bary v m A = 0 ∧ 0 < bary v m P ∧ 0 < bary v m Q
  /-- A face through the second point only. -/
  second : ∃ m : Face, bary v m P = 0 ∧ 0 < bary v m A ∧ 0 < bary v m Q
  /-- A face through the third point only. -/
  third : ∃ m : Face, bary v m Q = 0 ∧ 0 < bary v m A ∧ 0 < bary v m P

namespace FaceCorners

/-- The three points are distinct. -/
theorem distinct (H : FaceCorners v A P Q) : A ≠ P ∧ A ≠ Q ∧ P ≠ Q := by
  obtain ⟨m, m0, mP, mQ⟩ := H.first
  obtain ⟨n, n0, -, nQ⟩ := H.second
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← h, m0] at mP
    exact lt_irrefl _ mP
  · rw [← h, m0] at mQ
    exact lt_irrefl _ mQ
  · rw [← h, n0] at nQ
    exact lt_irrefl _ nQ

/-- A face which separates one of the points from the two others. -/
theorem face (H : FaceCorners v A P Q) (hW : W ∈ ({A, P, Q} : Set Point)) :
    ∃ m : Face, bary v m W = 0 ∧ ∀ U ∈ ({A, P, Q} : Set Point), U ≠ W → 0 < bary v m U := by
  rcases hW with rfl | rfl | hW
  · obtain ⟨m, m0, mP, mQ⟩ := H.first
    refine ⟨m, m0, fun U hU ne => ?_⟩
    rcases hU with rfl | rfl | hU
    · exact absurd rfl ne
    · exact mP
    · rwa [mem_singleton_iff.mp hU]
  · obtain ⟨m, m0, mA, mQ⟩ := H.second
    refine ⟨m, m0, fun U hU ne => ?_⟩
    rcases hU with rfl | rfl | hU
    · exact mA
    · exact absurd rfl ne
    · rwa [mem_singleton_iff.mp hU]
  · rw [mem_singleton_iff] at hW
    subst hW
    obtain ⟨m, m0, mA, mP⟩ := H.third
    refine ⟨m, m0, fun U hU ne => ?_⟩
    rcases hU with rfl | rfl | hU
    · exact mA
    · exact mP
    · exact absurd (mem_singleton_iff.mp hU) ne

/-- A triple with the hull of the three points has each of them as a corner. -/
theorem mem_corners (H : FaceCorners v A P Q) {q : Triple}
    (hq : contactSet q = contactSet (A, P, Q)) (hW : W ∈ ({A, P, Q} : Set Point)) :
    W ∈ ({q.1, q.2.1, q.2.2} : Set Point) := by
  obtain ⟨m, m0, pos⟩ := H.face hW
  have nonneg : ∀ U ∈ ({A, P, Q} : Set Point), 0 ≤ bary v m U := fun U hU => by
    by_cases h : U = W
    · rw [h, m0]
    · exact (pos U hU h).le
  set T : Set Point := {z | 0 < bary v m z} ∪ {W} with hT
  have value : ∀ z ∈ T, 0 ≤ bary v m z ∧ (bary v m z = 0 → z = W) := by
    rintro z (h | h)
    · exact ⟨le_of_lt h, fun e => absurd e (ne_of_gt h)⟩
    · rw [mem_singleton_iff] at h
      exact ⟨by rw [h, m0], fun _ => h⟩
  have convex : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    have e : bary v m (a • x + b • y) = a * bary v m x + b * bary v m y :=
      bary_combination _ _ _ hab
    have h1 := mul_nonneg ha (value x hx).1
    have h2 := mul_nonneg hb (value y hy).1
    rcases (e ▸ add_nonneg h1 h2 : 0 ≤ bary v m (a • x + b • y)).lt_or_eq with h | h
    · exact Or.inl h
    refine Or.inr (mem_singleton_iff.mpr ?_)
    have z1 : a * bary v m x = 0 := by linarith
    have z2 : b * bary v m y = 0 := by linarith
    rcases mul_eq_zero.mp z1 with a0 | x0
    · have b1 : b = 1 := by linarith
      rw [a0, b1, zero_smul, one_smul, zero_add]
      exact (value y hy).2 (by simpa [b1] using z2)
    rcases mul_eq_zero.mp z2 with b0 | y0
    · have a1 : a = 1 := by linarith
      rw [b0, a1, zero_smul, one_smul, add_zero]
      exact (value x hx).2 x0
    rw [(value x hx).2 x0, (value y hy).2 y0, ← add_smul, hab, one_smul]
  have base : contactSet (A, P, Q) ⊆ T := by
    refine convexHull_min (fun U hU => ?_) convex
    by_cases h : U = W
    · exact Or.inr h
    · exact Or.inl (pos U hU h)
  by_contra miss
  have corners : ({q.1, q.2.1, q.2.2} : Set Point) ⊆ {z | 0 < bary v m z} := by
    intro z hz
    have inT : z ∈ T := base (hq ▸ subset_convexHull ℝ _ hz)
    rcases inT with h | h
    · exact h
    · exact absurd (mem_singleton_iff.mp h ▸ hz) miss
  have half : Convex ℝ {z : Point | 0 < bary v m z} := by
    intro x hx y hy a b ha hb hab
    change 0 < bary v m (a • x + b • y)
    rw [bary_combination _ _ _ hab]
    rcases ha.lt_or_eq with ha | ha
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb (le_of_lt hy))
    · rw [← ha, zero_mul, zero_add, show b = 1 by linarith, one_mul]
      exact hy
  have inW : W ∈ contactSet q := by
    rw [hq]
    exact subset_convexHull ℝ _ hW
  have h : 0 < bary v m W := convexHull_min corners half inW
  rw [m0] at h
  exact lt_irrefl _ h

/-- Three points which are among three corners are the three corners. -/
theorem corners_eq (H : FaceCorners v A P Q) {q : Triple}
    (h : ∀ W ∈ ({A, P, Q} : Set Point), W ∈ ({q.1, q.2.1, q.2.2} : Set Point)) :
    ({q.1, q.2.1, q.2.2} : Set Point) = {A, P, Q} := by
  obtain ⟨ap, aq, pq⟩ := H.distinct
  have three : ({A, P, Q} : Set Point).ncard = 3 := ncard_eq_three.mpr ⟨_, _, _, ap, aq, pq, rfl⟩
  have le : ({q.1, q.2.1, q.2.2} : Set Point).ncard ≤ 3 := by
    have h1 := ncard_insert_le q.1 {q.2.1, q.2.2}
    have h2 := ncard_insert_le q.2.1 {q.2.2}
    rw [ncard_singleton] at h2
    omega
  exact (eq_of_subset_of_ncard_le h (by omega)
    (((finite_singleton _).insert _).insert _)).symm

end FaceCorners

/-- Two short chords out of a point which have the sum of their lengths as the
distance of their ends go in opposite directions. -/
theorem mem_segment_of_opposite {U V U' V' : Point} {δ : ℝ} (hδ : 0 < δ)
    (hU : U' ∈ segment ℝ W U) (hV : V' ∈ segment ℝ W V) (dU : dist W U' = δ)
    (dV : dist V' W = δ) (sum : δ + δ ≤ dist V' U') : W ∈ segment ℝ U V := by
  have between : W ∈ segment ℝ V' U' := by
    refine mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp (le_antisymm ?_ (dist_triangle _ _ _)))
    rw [dV, dU]
    exact sum
  rw [segment_eq_image'] at hU hV between
  obtain ⟨α, hα, eU⟩ := hU
  obtain ⟨β, hβ, eV⟩ := hV
  obtain ⟨θ, hθ, eW⟩ := between
  dsimp only at eU eV eW
  have α0 : 0 < α := lt_of_le_of_ne hα.1 fun h => by
    rw [← eU, ← h, zero_smul, add_zero, dist_self] at dU
    exact hδ.ne dU
  have β0 : 0 < β := lt_of_le_of_ne hβ.1 fun h => by
    rw [← eV, ← h, zero_smul, add_zero, dist_self] at dV
    exact hδ.ne dV
  set c := (1 - θ) * β with hc
  set d := θ * α with hd
  have c0 : 0 ≤ c := mul_nonneg (by linarith [hθ.2]) β0.le
  have d0 : 0 ≤ d := mul_nonneg hθ.1 α0.le
  have pos : 0 < c + d := by
    rcases hθ.1.eq_or_lt with h | h
    · rw [hc, hd, ← h]
      linarith
    · have := mul_pos h α0
      linarith
  have zero : d • (U - W) + c • (V - W) = 0 := by
    have e : V' + θ • (U' - V') - W = d • (U - W) + c • (V - W) := by
      rw [← eU, ← eV, hc, hd]
      module
    rw [← e, eW, sub_self]
  refine ⟨d / (c + d), c / (c + d), div_nonneg d0 pos.le, div_nonneg c0 pos.le, ?_, ?_⟩
  · rw [← add_div, add_comm, div_self pos.ne']
  · have e : d • U + c • V = (c + d) • W := by
      rw [← sub_eq_zero, ← zero]
      module
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul (c + d)⁻¹, mul_smul (c + d)⁻¹, ← smul_add, e,
      inv_smul_smul₀ pos.ne']

/-- A turn of a least traversal is a corner of every other ordered least triple. -/
theorem turn_mem_corners {y : Path} (hy : Function.Periodic y L) (lip : LipschitzWith 1 y)
    (hL : 0 < L) {a x : Triple} (ha : OrderedVisits y L a) (hap : trianglePerimeter a = L)
    (hx : OrderedVisits y L x) (hxp : trianglePerimeter x = L)
    (turn : a.1 ∉ segment ℝ a.2.1 a.2.2) (n1 : a.1 ≠ a.2.1) (n2 : a.2.2 ≠ a.1) :
    a.1 ∈ ({x.1, x.2.1, x.2.2} : Set Point) := by
  obtain ⟨s₀, s₁, s₂, s01, s12, s20, y0, y1, y2, arc1, -, arc3⟩ :=
    metricTrianglePath_of_lipschitz hy lip ha hap
  obtain ⟨t₀, t₁, t₂, t01, t12, t20, e0, e1, e2, side1, side2, side3⟩ :=
    metricTrianglePath_of_lipschitz hy lip hx hxp
  have len1 : dist a.1 a.2.1 = s₁ - s₀ := by
    have h := (arc1 s₁ ⟨s01, le_rfl⟩).2.1
    rwa [y1] at h
  have len3 : dist a.2.2 a.1 = s₀ + L - s₂ := by
    have h := (arc3 (s₀ + L) ⟨s20, le_rfl⟩).2.1
    rwa [(hy s₀).trans y0] at h
  by_contra miss
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at miss
  obtain ⟨m0, m1, m2⟩ := miss
  set s := toIcoMod hL t₀ s₀ with hsdef
  have hs : s ∈ Ico t₀ (t₀ + L) := toIcoMod_mem_Ico hL t₀ s₀
  have rep : s = s₀ - toIcoDiv hL t₀ s₀ • L := (self_sub_toIcoDiv_zsmul hL t₀ s₀).symm
  have move (d : ℝ) : y (s + d) = y (s₀ + d) := by
    rw [rep, sub_add_eq_add_sub]
    exact hy.sub_zsmul_eq _
  have ys : y s = a.1 := by
    have h := move 0
    rw [add_zero, add_zero] at h
    exact h.trans y0
  -- the time of the turn is inside one side of the other triple
  have inside : ∃ u w : ℝ, u < s ∧ s < w ∧ w - u ≤ dist (y u) (y w) := by
    have c0 : s ≠ t₀ := fun h => m0 (ys.symm.trans (h ▸ e0))
    have c1 : s ≠ t₁ := fun h => m1 (ys.symm.trans (h ▸ e1))
    have c2 : s ≠ t₂ := fun h => m2 (ys.symm.trans (h ▸ e2))
    have l0 : t₀ < s := lt_of_le_of_ne hs.1 c0.symm
    rcases lt_or_gt_of_ne c1 with h1 | h1
    · refine ⟨t₀, t₁, l0, h1, ?_⟩
      have h := (side1 t₁ ⟨t01, le_rfl⟩).2.1
      rw [e1] at h
      rw [e0, e1, h]
    rcases lt_or_gt_of_ne c2 with h2 | h2
    · refine ⟨t₁, t₂, h1, h2, ?_⟩
      have h := (side2 t₂ ⟨t12, le_rfl⟩).2.1
      rw [e2] at h
      rw [e1, e2, h]
    refine ⟨t₂, t₀ + L, h2, hs.2, ?_⟩
    have h := (side3 (t₀ + L) ⟨t20, le_rfl⟩).2.1
    rw [(hy t₀).trans e0] at h
    rw [e2, (hy t₀).trans e0, h]
  obtain ⟨u, w, us, sw, long⟩ := inside
  have p1 : 0 < dist a.1 a.2.1 := dist_pos.mpr n1
  have p3 : 0 < dist a.2.2 a.1 := dist_pos.mpr n2
  set δ := min (min (s - u) (w - s)) (min (dist a.1 a.2.1) (dist a.2.2 a.1)) with hδdef
  have δ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min p1 p3)
  have du : δ ≤ s - u := (min_le_left _ _).trans (min_le_left _ _)
  have dw : δ ≤ w - s := (min_le_left _ _).trans (min_le_right _ _)
  have d1 : δ ≤ s₁ - s₀ := len1 ▸ (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ s₀ + L - s₂ := len3 ▸ (min_le_right _ _).trans (min_le_right _ _)
  have straight : δ + δ ≤ dist (y (s - δ)) (y (s + δ)) := by
    have h1 := dist_le_of_lipschitz lip u (s - δ)
    have h2 := dist_le_of_lipschitz lip (s + δ) w
    rw [abs_of_nonpos (by linarith)] at h1 h2
    have h3 := dist_triangle4 (y u) (y (s - δ)) (y (s + δ)) (y w)
    linarith
  have after := arc1 (s₀ + δ) ⟨by linarith, by linarith⟩
  have before := arc3 (s₀ + L - δ) ⟨by linarith, by linarith⟩
  have eb : y (s - δ) = y (s₀ + L - δ) := by
    rw [sub_eq_add_neg, move, ← sub_eq_add_neg, ← hy (s₀ - δ)]
    congr 1
    ring
  refine turn (mem_segment_of_opposite δ0 after.1 (segment_symm ℝ a.2.2 a.1 ▸ before.1) ?_ ?_ ?_)
  · rw [after.2.1]
    ring
  · rw [before.2.2]
    ring
  · rw [← eb, ← move δ]
    exact straight

/-- Rotation of the three times of an ordered visit. -/
theorem orderedVisits_rotate {y : Path} (hy : Function.Periodic y L) {q : Triple}
    (h : OrderedVisits y L q) : OrderedVisits y L (q.2.1, q.2.2, q.1) := by
  obtain ⟨t₀, t₁, t₂, t01, t12, t20, e0, e1, e2⟩ := h
  exact ⟨t₁, t₂, t₀ + L, t12, t20, by linarith, e1, e2, (hy t₀).trans e0⟩

/-- **A closed triangle with three turns determines the contact sets of its
ordered least triples.** -/
theorem contactSet_eq_of_turns (H : FaceCorners v A P Q) {y : Path}
    (hy : Function.Periodic y L) (lip : LipschitzWith 1 y) (hL : 0 < L) {a x : Triple}
    (ha : OrderedVisits y L a) (hap : trianglePerimeter a = L)
    (haS : contactSet a = contactSet (A, P, Q)) (hx : OrderedVisits y L x)
    (hxp : trianglePerimeter x = L) : contactSet x = contactSet a := by
  have corners : ({a.1, a.2.1, a.2.2} : Set Point) = {A, P, Q} :=
    H.corners_eq fun W hW => H.mem_corners haS hW
  have mem : ∀ W ∈ ({A, P, Q} : Set Point), W ∈ ({x.1, x.2.1, x.2.2} : Set Point) := by
    intro W hW
    -- rotate the traversal so that it starts at the point
    have start : ∃ b : Triple, OrderedVisits y L b ∧ trianglePerimeter b = L ∧ b.1 = W ∧
        ({b.1, b.2.1, b.2.2} : Set Point) = {A, P, Q} := by
      have rot (b : Triple) : trianglePerimeter (b.2.1, b.2.2, b.1) = trianglePerimeter b ∧
          ({b.2.1, b.2.2, b.1} : Set Point) = {b.1, b.2.1, b.2.2} := by
        constructor
        · simp only [trianglePerimeter]
          ring
        · ext z
          simp only [mem_insert_iff, mem_singleton_iff]
          tauto
      have hW' : W ∈ ({a.1, a.2.1, a.2.2} : Set Point) := corners ▸ hW
      rcases hW' with h | h | h
      · exact ⟨a, ha, hap, h.symm, corners⟩
      · exact ⟨_, orderedVisits_rotate hy ha, (rot a).1.trans hap, h.symm, (rot a).2.trans corners⟩
      · rw [mem_singleton_iff] at h
        exact ⟨_, orderedVisits_rotate hy (orderedVisits_rotate hy ha),
          ((rot (a.2.1, a.2.2, a.1)).1.trans (rot a).1).trans hap, h.symm,
          ((rot (a.2.1, a.2.2, a.1)).2.trans (rot a).2).trans corners⟩
    obtain ⟨b, hb, hbp, rfl, bset⟩ := start
    obtain ⟨m, m0, pos⟩ := H.face hW
    -- the two other corners are off the face of the first one
    have other (U : Point) (hU : U ∈ ({A, P, Q} : Set Point)) (ne : U ≠ b.1) :
        0 < bary v m U := pos U hU ne
    obtain ⟨ap, aq, pq⟩ := H.distinct
    have three : b.1 ≠ b.2.1 ∧ b.2.2 ≠ b.1 := by
      have two (z w : Point) (sub : ({A, P, Q} : Set Point) ⊆ {z, w}) : False := by
        have h1 := sub (mem_insert A _)
        have h2 := sub (mem_insert_of_mem A (mem_insert P _))
        have h3 := sub (mem_insert_of_mem A (mem_insert_of_mem P (mem_singleton Q)))
        simp only [mem_insert_iff, mem_singleton_iff] at h1 h2 h3
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
        all_goals first
          | exact ap (h1.trans h2.symm)
          | exact aq (h1.trans h3.symm)
          | exact pq (h2.trans h3.symm)
      constructor
      · intro e
        refine two b.1 b.2.2 (bset ▸ ?_)
        rintro z (h | h | h)
        · exact Or.inl h
        · exact Or.inl (h.trans e.symm)
        · exact Or.inr h
      · intro e
        refine two b.1 b.2.1 (bset ▸ ?_)
        rintro z (h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inl ((mem_singleton_iff.mp h).trans e)
    have turn : b.1 ∉ segment ℝ b.2.1 b.2.2 := by
      rintro ⟨s, t, hs, ht, hst, e⟩
      have h1 : 0 < bary v m b.2.1 :=
        other _ (bset ▸ mem_insert_of_mem _ (mem_insert _ _)) three.1.symm
      have h2 : 0 < bary v m b.2.2 :=
        other _ (bset ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))) three.2
      have h := bary_combination (v := v) m b.2.1 b.2.2 hst
      rw [e, m0] at h
      rcases hs.lt_or_eq with s0 | s0
      · have := mul_pos s0 h1
        have := mul_nonneg ht h2.le
        linarith
      · rw [← s0, zero_add] at hst
        rw [← s0, zero_mul, zero_add, hst, one_mul] at h
        exact h2.ne h
    exact turn_mem_corners hy lip hL hb hbp hx hxp turn three.1 three.2
  unfold contactSet
  rw [H.corners_eq mem, corners]

/-- A triple visited by a time shift of a ray or of its reverse is visited by the
ray, possibly in the reverse order. -/
theorem ordered_of_orbit {y z : Path} (hz : z ∈ range (timeShift y) ∪
    range (timeShift (reversePath y))) {q : Triple} (h : OrderedVisits z L q) :
    ∃ x : Triple, OrderedVisits y L x ∧ trianglePerimeter x = trianglePerimeter q ∧
      contactSet x = contactSet q := by
  obtain ⟨t₀, t₁, t₂, t01, t12, t20, e0, e1, e2⟩ := h
  rcases hz with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · refine ⟨q, ⟨t₀ + c, t₁ + c, t₂ + c, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩,
      rfl, rfl⟩
    exacts [e0, e1, e2]
  · refine ⟨(q.2.2, q.2.1, q.1), ⟨-(t₂ + c), -(t₁ + c), -(t₀ + c), by linarith, by linarith,
      by linarith, e2, e1, e0⟩, ?_, ?_⟩
    · simp only [trianglePerimeter]
      rw [dist_comm q.2.2, dist_comm q.2.1 q.1, dist_comm q.1 q.2.2]
      ring
    · unfold contactSet
      congr 1
      ext w
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto

variable {hv : AffineIndependent ℝ v} {hL : 0 < L} {n : ℕ} {rows : Fin n → PhysicalRow v hv L hL}

/-- A carrier which is one orbit and its reverse carries one row, if the
contact set of that row is a triangle with three turns. -/
theorem carried_eq_singleton (census : CompleteFirstActiveCensus v hv L hL rows)
    {K : Set Path} (hK : K ∈ carriers v L) {carried : Finset (Fin n)}
    (hcarried : ∀ i, i ∈ carried ↔ Carries v L K (rows i).contact) {i : Fin n}
    (hi : i ∈ carried) (H : FaceCorners v A P Q)
    (hrow : (rows i).contact = contactSet (A, P, Q))
    (cover : ∀ y ∈ K, K = range (timeShift y) ∪ range (timeShift (reversePath y))) :
    carried = {i} := by
  obtain ⟨a, ha, -, hap, y, hy, t₀, t₁, t₂, t01, t12, t20, e0, e1, e2⟩ := (hcarried i).mp hi
  have hray := carrier_subset hK hy
  ext j
  rw [Finset.mem_singleton]
  refine ⟨fun hj => ?_, fun h => h ▸ hi⟩
  obtain ⟨q, hq, -, hqp, z, hz, u₀, u₁, u₂, u01, u12, u20, f0, f1, f2⟩ := (hcarried j).mp hj
  rw [cover y hy] at hz
  obtain ⟨x, hx, hxp, hxS⟩ := ordered_of_orbit hz
    (q := q) ⟨u₀, u₁, u₂, u01, u12, u20, f0, f1, f2⟩
  have h := contactSet_eq_of_turns H (PeriodicRay.periodic hray) (lipschitz_of_periodicRay hray)
    hL ⟨t₀, t₁, t₂, t01, t12, t20, e0, e1, e2⟩ hap (ha.trans hrow) hx (hxp.trans hqp)
  refine census.injOn (mem_univ j) (mem_univ i) ?_
  exact hq.symm.trans (hxS.symm.trans (h.trans ha))

/-- **The census of rows on a regular two-mirror carrier.** The carrier is one
orbit and its reverse, and carries its two-mirror row only. -/
theorem regularCensus (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (clock : firstActive v = (L : WithTop ℝ)) (rows : Fin n → PhysicalRow v hv L hL)
    (census : CompleteFirstActiveCensus v hv L hL rows) {K : Set Path} (hK : K ∈ carriers v L)
    (carried : Finset (Fin n))
    (hcarried : ∀ i, i ∈ carried ↔ Carries v L K (rows i).contact)
    (hex : ∃ i ∈ carried, RegularTwoMirror (rows i).row) :
    ∃ i, carried = {i} ∧ RegularTwoMirror (rows i).row ∧
      ∀ y ∈ K, K = range (timeShift y) ∪ range (timeShift (reversePath y)) := by
  obtain ⟨i, hi, hrow⟩ := hex
  have cover := twoMirrorOrbitCover v hv hs L hL clock n rows census i hrow K hK
    ((hcarried i).mp hi)
  obtain ⟨p, r, κ, T, -⟩ := mirrorTriangle_of_row (rows i) hrow
  have corners : FaceCorners v (mirrorFoot v (rows i).ρ (rows i).s) p r :=
    { first := ⟨_, T.A_i, T.P_off_i, T.swapMirror.P_off_i⟩
      second := ⟨_, T.P_k, T.A_k, T.swapMirror.P_off_l⟩
      third := ⟨_, T.Q_l, T.A_l, T.P_off_l⟩ }
  have contact : (rows i).contact = contactSet (mirrorFoot v (rows i).ρ (rows i).s, p, r) := by
    rcases T.corners_of_feasible (rows i).cycle_contact (rows i).cycle_feasible
      (rows i).cycle_clock with h | h
    · rw [PhysicalRow.contact, h]
    · rw [PhysicalRow.contact, h, contactSet, contactSet]
      change convexHull ℝ {_, r, p} = convexHull ℝ {_, p, r}
      rw [pair_comm]
  exact ⟨i, carried_eq_singleton census hK hcarried hi corners contact cover, hrow, cover⟩

/-- **The census of rows on a planar carrier.** The carrier is one orbit and its
reverse, and carries its planar row only. -/
theorem planarCensus (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (clock : firstActive v = (L : WithTop ℝ)) (rows : Fin n → PhysicalRow v hv L hL)
    (census : CompleteFirstActiveCensus v hv L hL rows) {K : Set Path} (hK : K ∈ carriers v L)
    (carried : Finset (Fin n))
    (hcarried : ∀ i, i ∈ carried ↔ Carries v L K (rows i).contact)
    (hex : ∃ i ∈ carried, PlanarRow (rows i).row) :
    ∃ i, carried = {i} ∧ PlanarRow (rows i).row ∧
      ∀ y ∈ K, K = range (timeShift y) ∪ range (timeShift (reversePath y)) := by
  obtain ⟨i, hi, hrow⟩ := hex
  have cover := planarOrbitCover v hv hs L hL clock n rows census i hrow K hK
    ((hcarried i).mp hi)
  obtain ⟨a, b, c, d, X, Y, Z, C, contact⟩ := planarCensusHull v hv hs L hL clock n rows census
    i hrow
  have zero : ∀ (W : Point) (m n : Face), faces v W = {m, n} →
      bary v m W = 0 ∧ bary v n W = 0 := fun W m n h =>
    ⟨mem_faces.mp (by rw [h]; simp), mem_faces.mp (by rw [h]; simp)⟩
  have off : ∀ (W : Point) (m n r : Face), faces v W = {m, n} → Inside v W → r ≠ m → r ≠ n →
      0 < bary v r W := by
    intro W m n r h hin hm hn
    refine lt_of_le_of_ne (hin r) fun e => ?_
    have : r ∈ faces v W := mem_faces.mpr e.symm
    rw [h, Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim hm hn
  have inX : Inside v X := C.billiard.inside X (by simp)
  have inY : Inside v Y := C.billiard.inside Y (by simp)
  have inZ : Inside v Z := C.billiard.inside Z (by simp)
  have f := C.four
  have corners : FaceCorners v X Y Z :=
    { first := ⟨b, (zero X a b C.faces_X).2, off Y a c b C.faces_Y inY f.ab.symm f.bc,
        off Z a d b C.faces_Z inZ f.ab.symm f.bd⟩
      second := ⟨c, (zero Y a c C.faces_Y).2, off X a b c C.faces_X inX f.ac.symm f.bc.symm,
        off Z a d c C.faces_Z inZ f.ac.symm f.cd⟩
      third := ⟨d, (zero Z a d C.faces_Z).2, off X a b d C.faces_X inX f.ad.symm f.bd.symm,
        off Y a c d C.faces_Y inY f.ad.symm f.cd.symm⟩ }
  exact ⟨i, carried_eq_singleton census hK hcarried hi corners contact cover, hrow, cover⟩

end HearingTetrahedra.Wave.OrbitCover
