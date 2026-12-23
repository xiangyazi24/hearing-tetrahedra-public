import HearingTetrahedra.Wave.PeriodicTrace.AffineWords
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedPolygon

/-!
# Closed polygons with fixed leg directions

Fix a contact word and one unit direction for every leg.  The corner tuples of total length `L`
whose legs are nonnegative multiples of these directions form a compact convex set.  When the
directions obey the reflection law of the word, every such polygon, run at unit speed from any
time origin, is a periodic ray.  Legs of length zero are allowed.
-/

noncomputable section

namespace HearingTetrahedra.Wave.PeriodicTrace

open Set
open TetraGram hiding volume
open FourFacePaths CompressedRays
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The length of a leg read along its prescribed direction. -/
def legLength (u z : Fin (n + 1) → Point) (i : Fin (n + 1)) : ℝ := ⟪u i, z (i + 1) - z i⟫

/-- Corner tuples of a contact word whose legs point in the prescribed
directions and have total length `L`. -/
def directedCorners (v : Fin 4 → Point) (J : Fin (n + 1) → Finset Face)
    (u : Fin (n + 1) → Point) (L : ℝ) : Set (Fin (n + 1) → Point) :=
  closedWordPositions v J ∩
    {z | (∀ i, 0 ≤ legLength u z i ∧ z (i + 1) - z i = legLength u z i • u i) ∧
      ∑ i, legLength u z i = L}

/-- The directed corner tuples of a nondegenerate tetrahedron are compact. -/
theorem isCompact_directedCorners {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (J : Fin (n + 1) → Finset Face) (u : Fin (n + 1) → Point) (L : ℝ) :
    IsCompact (directedCorners v J u L) := by
  refine (isCompact_closedWordPositions hv J).inter_right ?_
  have hc : ∀ i, Continuous fun z : Fin (n + 1) → Point => legLength u z i := by
    intro i
    unfold legLength
    fun_prop
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => (isClosed_le continuous_const (hc i)).inter
    (isClosed_eq (by fun_prop) ((hc i).smul continuous_const))) (isClosed_eq ?_ continuous_const)
  exact continuous_finsetSum _ fun i _ => hc i

/-- The directed corner tuples form a convex set. -/
theorem convex_directedCorners (v : Fin 4 → Point) (J : Fin (n + 1) → Finset Face)
    (u : Fin (n + 1) → Point) (L : ℝ) : Convex ℝ (directedCorners v J u L) := by
  intro z hz w hw a b ha hb hab
  have hl : ∀ i, legLength u (a • z + b • w) i = a * legLength u z i + b * legLength u w i := by
    intro i
    simp only [legLength, Pi.add_apply, Pi.smul_apply, inner_sub_right, inner_add_right,
      real_inner_smul_right]
    ring
  refine ⟨convex_closedWordPositions v J hz.1 hw.1 ha hb hab, fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [hl]
    exact add_nonneg (mul_nonneg ha (hz.2.1 i).1) (mul_nonneg hb (hw.2.1 i).1)
  · have e : (a • z + b • w) (i + 1) - (a • z + b • w) i =
        a • (z (i + 1) - z i) + b • (w (i + 1) - w i) := by
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    rw [e, hl, (hz.2.1 i).2, (hw.2.1 i).2]
    module
  · simp only [hl, Finset.sum_add_distrib, ← Finset.mul_sum, hz.2.2, hw.2.2]
    rw [← add_mul, hab, one_mul]

/-- The corner index reached after `k` legs of the cyclic polygon. -/
def cornerIndex (n k : ℕ) : Fin (n + 1) := Fin.ofNat (n + 1) k

/-- One more leg advances the corner index by one. -/
theorem cornerIndex_succ (k : ℕ) : cornerIndex n (k + 1) = cornerIndex n k + 1 := by
  apply Fin.ext
  simp [cornerIndex, Fin.val_add, Nat.add_mod]

/-- The corner index of an index is itself. -/
theorem cornerIndex_val (i : Fin (n + 1)) : cornerIndex n i.val = i := by
  apply Fin.ext
  simp [cornerIndex]

/-- A full turn returns to the same corner index. -/
theorem cornerIndex_period (k : ℕ) : cornerIndex n (n + 1 + k) = cornerIndex n k := by
  apply Fin.ext
  simp [cornerIndex]

/-- The time at which the `k`-th corner is reached. -/
def elapsed (u z : Fin (n + 1) → Point) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, legLength u z (cornerIndex n j)

/-- The polygon on one period, as a sum of the legs run so far. -/
def polygonPoint (u z : Fin (n + 1) → Point) (t : ℝ) : Point :=
  z 0 + ∑ i, ramp (legLength u z i) (t - elapsed u z i.val) • u i

/-- The closed polygon of period `L` at unit speed. -/
def polygonLoop (L : ℝ) (u z : Fin (n + 1) → Point) (t : ℝ) : Point :=
  polygonPoint u z (Int.fract (t / L) * L)

/-- A time between the first and last of finitely many marks lies between two
consecutive ones. -/
theorem exists_between_marks {S : ℕ → ℝ} {t : ℝ} {m : ℕ} (h0 : S 0 ≤ t) (hm : t ≤ S (m + 1)) :
    ∃ k < m + 1, S k ≤ t ∧ t ≤ S (k + 1) := by
  induction m with
  | zero => exact ⟨0, Nat.zero_lt_one, h0, hm⟩
  | succ m ih =>
    rcases le_total t (S (m + 1)) with h | h
    · obtain ⟨k, hk, hb⟩ := ih h
      exact ⟨k, hk.trans (Nat.lt_succ_self _), hb⟩
    · exact ⟨m + 1, Nat.lt_succ_self _, h, hm⟩

section Legs

variable {u z : Fin (n + 1) → Point} {L : ℝ}

/-- The corner times do not decrease. -/
theorem elapsed_mono (hz : ∀ i, 0 ≤ legLength u z i) : Monotone (elapsed u z) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => hz _

/-- The corner reached after `k` legs is the sum of these legs. -/
theorem corner_eq_sum (hz : ∀ i, z (i + 1) - z i = legLength u z i • u i) (k : ℕ) :
    z (cornerIndex n k) = z 0 + ∑ j ∈ Finset.range k,
      legLength u z (cornerIndex n j) • u (cornerIndex n j) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, add_zero]
    rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← hz, cornerIndex_succ, add_sub_cancel]

/-- Between two consecutive corner times the polygon runs along one leg. -/
theorem polygonPoint_piece (h0 : ∀ i, 0 ≤ legLength u z i)
    (hz : ∀ i, z (i + 1) - z i = legLength u z i • u i) {k : ℕ} (hk : k < n + 1) {t : ℝ}
    (h1 : elapsed u z k ≤ t) (h2 : t ≤ elapsed u z (k + 1)) :
    polygonPoint u z t = z (cornerIndex n k) + (t - elapsed u z k) • u (cornerIndex n k) := by
  set f : ℕ → Point := fun j =>
    ramp (legLength u z (cornerIndex n j)) (t - elapsed u z j) • u (cornerIndex n j) with hf
  have hs : ∑ i, ramp (legLength u z i) (t - elapsed u z i.val) • u i =
      ∑ j ∈ Finset.range (n + 1), f j := by
    rw [← Fin.sum_univ_eq_sum_range f]
    exact Finset.sum_congr rfl fun i _ => by simp only [hf, cornerIndex_val]
  have hstep : ∀ j, elapsed u z (j + 1) = elapsed u z j + legLength u z (cornerIndex n j) :=
    fun j => Finset.sum_range_succ _ _
  have before : ∑ j ∈ Finset.range k, f j = ∑ j ∈ Finset.range k,
      legLength u z (cornerIndex n j) • u (cornerIndex n j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := elapsed_mono h0 (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    rw [Nat.succ_eq_add_one, hstep] at h
    simp only [hf]
    rw [ramp_after (h0 _) (by linarith)]
  have now : f k = (t - elapsed u z k) • u (cornerIndex n k) := by
    rw [hstep] at h2
    simp only [hf]
    rw [ramp_within (by linarith) (by linarith)]
  have after : ∑ j ∈ Finset.Ico (k + 1) (n + 1), f j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have h := elapsed_mono h0 (Finset.mem_Ico.mp hj).1
    simp only [hf]
    rw [ramp_before (by linarith), zero_smul]
  rw [polygonPoint, hs, ← Finset.sum_range_add_sum_Ico f (Nat.succ_le_of_lt hk),
    Nat.succ_eq_add_one, Finset.sum_range_succ, after, add_zero, before, now, ← add_assoc,
    ← corner_eq_sum hz]

/-- After all legs the total length has elapsed. -/
theorem elapsed_total (ht : ∑ i, legLength u z i = L) : elapsed u z (n + 1) = L := by
  rw [elapsed, ← Fin.sum_univ_eq_sum_range (fun j => legLength u z (cornerIndex n j)), ← ht]
  exact Finset.sum_congr rfl fun i _ => by rw [cornerIndex_val]

/-- A full turn adds the total length to the corner times. -/
theorem elapsed_period (ht : ∑ i, legLength u z i = L) (k : ℕ) :
    elapsed u z (n + 1 + k) = elapsed u z k + L := by
  have h : elapsed u z (n + 1 + k) = elapsed u z (n + 1) + elapsed u z k := by
    simp only [elapsed, Finset.sum_range_add _ (n + 1) k, cornerIndex_period]
  rw [h, elapsed_total ht, add_comm]

/-- The polygon starts and ends at its first corner. -/
theorem polygonPoint_ends (h0 : ∀ i, 0 ≤ legLength u z i)
    (hz : ∀ i, z (i + 1) - z i = legLength u z i • u i) (ht : ∑ i, legLength u z i = L) :
    polygonPoint u z 0 = polygonPoint u z L := by
  have e0 : elapsed u z 0 = 0 := Finset.sum_range_zero _
  have first : polygonPoint u z 0 = z 0 := by
    rw [polygonPoint_piece h0 hz (Nat.succ_pos n) e0.le
      (e0.ge.trans (elapsed_mono h0 (Nat.zero_le 1))), e0, sub_self, zero_smul, add_zero]
    rfl
  have hL := elapsed_total ht
  have hn : elapsed u z (n + 1) = elapsed u z n + legLength u z (cornerIndex n n) :=
    Finset.sum_range_succ _ _
  have hc : cornerIndex n (n + 1) = 0 := by
    apply Fin.ext
    simp [cornerIndex]
  rw [first, polygonPoint_piece h0 hz (Nat.lt_succ_self n)
    ((elapsed_mono h0 (Nat.le_succ n)).trans hL.le) hL.ge,
    show L - elapsed u z n = legLength u z (cornerIndex n n) by linarith, ← hz,
    ← cornerIndex_succ, hc, add_sub_cancel]

/-- The closed polygon has period `L`. -/
theorem periodic_polygonLoop (hL : L ≠ 0) (u z : Fin (n + 1) → Point) :
    Function.Periodic (polygonLoop L u z) L := by
  intro t
  rw [polygonLoop, polygonLoop, add_div, div_self hL, Int.fract_add_one]

/-- On one closed period the loop is the polygon. -/
theorem polygonLoop_eq_point (hL : 0 < L) (h0 : ∀ i, 0 ≤ legLength u z i)
    (hz : ∀ i, z (i + 1) - z i = legLength u z i • u i) (ht : ∑ i, legLength u z i = L) {t : ℝ}
    (t0 : 0 ≤ t) (tL : t ≤ L) : polygonLoop L u z t = polygonPoint u z t := by
  rcases tL.lt_or_eq with tl | rfl
  · rw [polygonLoop, Int.fract_eq_self.mpr ⟨div_nonneg t0 hL.le, (div_lt_one hL).mpr tl⟩,
      div_mul_cancel₀ _ hL.ne']
  · rw [polygonLoop, div_self hL.ne', Int.fract_one, zero_mul, polygonPoint_ends h0 hz ht]

/-- The loop runs along the `k`-th leg between the `k`-th and next corner
times, for every number of turns. -/
theorem polygonLoop_piece (hL : 0 < L) (h0 : ∀ i, 0 ≤ legLength u z i)
    (hz : ∀ i, z (i + 1) - z i = legLength u z i • u i) (ht : ∑ i, legLength u z i = L) (k : ℕ)
    {t : ℝ} (h1 : elapsed u z k ≤ t) (h2 : t ≤ elapsed u z (k + 1)) :
    polygonLoop L u z t = z (cornerIndex n k) + (t - elapsed u z k) • u (cornerIndex n k) := by
  induction k using Nat.strong_induction_on generalizing t with
  | _ k ih =>
    by_cases hk : k < n + 1
    · have a : 0 ≤ elapsed u z k := by
        have h := elapsed_mono h0 (Nat.zero_le k)
        rwa [show elapsed u z 0 = 0 from Finset.sum_range_zero _] at h
      have b : elapsed u z (k + 1) ≤ L :=
        (elapsed_mono h0 (Nat.succ_le_of_lt hk)).trans (elapsed_total ht).le
      rw [polygonLoop_eq_point hL h0 hz ht (a.trans h1) (h2.trans b),
        polygonPoint_piece h0 hz hk h1 h2]
    · obtain ⟨m, rfl⟩ : ∃ m, k = n + 1 + m := ⟨k - (n + 1), by omega⟩
      rw [elapsed_period ht] at h1
      rw [add_assoc, elapsed_period ht] at h2
      have h := ih m (by omega) (t := t - L) (by linarith) (by linarith)
      rw [(periodic_polygonLoop hL.ne' u z).sub_eq] at h
      rw [h, cornerIndex_period, elapsed_period ht, sub_add_eq_sub_sub_swap]

/-- The loop of a polygon with corners in the tetrahedron stays in it. -/
theorem inside_polygonLoop {v : Fin 4 → Point} (hL : 0 < L) (h0 : ∀ i, 0 ≤ legLength u z i)
    (hz : ∀ i, z (i + 1) - z i = legLength u z i • u i) (ht : ∑ i, legLength u z i = L)
    (hin : ∀ i, Inside v (z i)) (t : ℝ) : Inside v (polygonLoop L u z t) := by
  have e : polygonLoop L u z t = polygonLoop L u z (Int.fract (t / L) * L) := by
    simp only [polygonLoop, mul_div_cancel_right₀ _ hL.ne', Int.fract_fract]
  have e0 : elapsed u z 0 = 0 := Finset.sum_range_zero _
  obtain ⟨k, _, h1, h2⟩ := exists_between_marks (S := elapsed u z) (m := n)
    (t := Int.fract (t / L) * L) (e0.le.trans (mul_nonneg (Int.fract_nonneg _) hL.le))
    ((mul_le_of_le_one_left hL.le (Int.fract_lt_one _).le).trans (elapsed_total ht).ge)
  rw [e, polygonLoop_piece hL h0 hz ht k h1 h2]
  have mem : ∀ i, z i ∈ closedStratum v ∅ := fun i => ⟨hin i, fun _ h => by simp at h⟩
  suffices h : z (cornerIndex n k) + (Int.fract (t / L) * L - elapsed u z k) •
      u (cornerIndex n k) ∈ closedStratum v ∅ from h.1
  have hstep : elapsed u z (k + 1) = elapsed u z k + legLength u z (cornerIndex n k) :=
    Finset.sum_range_succ _ _
  set s := Int.fract (t / L) * L - elapsed u z k with hs
  set l := legLength u z (cornerIndex n k) with hl
  have s0 : 0 ≤ s := by linarith
  have sl : s ≤ l := by linarith
  rcases (s0.trans sl).eq_or_lt with hz0 | hpos
  · rw [show s = 0 by linarith, zero_smul, add_zero]
    exact mem _
  have e1 : z (cornerIndex n k) + s • u (cornerIndex n k) =
      (1 - s / l) • z (cornerIndex n k) + (s / l) • z (cornerIndex n k + 1) := by
    have hd : z (cornerIndex n k + 1) = z (cornerIndex n k) + l • u (cornerIndex n k) := by
      rw [hl, ← hz, add_sub_cancel]
    rw [hd, smul_add, smul_smul, div_mul_cancel₀ _ hpos.ne']
    module
  rw [e1]
  exact convex_closedStratum v ∅ (mem _) (mem _) (sub_nonneg.mpr ((div_le_one hpos).mpr sl))
    (div_nonneg s0 hpos.le) (sub_add_cancel 1 _)

end Legs

/-- A periodic path has the reflection property at a time if it has it one
period later. -/
theorem reflectsAt_of_shift {v : Tet} {x : ℝ → Point} {c t : ℝ} (hc : Function.Periodic x c)
    (h : ReflectsAt v x (t + c)) : ReflectsAt v x t := by
  obtain ⟨a, b, δ, hδ, hl, hr, ha, hb, htan⟩ := h
  have move : ∀ (s : ℝ) (d : Point), x (s + c) = x (t + c) + (s + c - (t + c)) • d →
      x s = x t + (s - t) • d := by
    intro s d h
    rwa [hc, hc, add_sub_add_right_eq_sub] at h
  refine ⟨a, b, δ, hδ, fun s hs => move s a (hl _ ?_), fun s hs => move s b (hr _ ?_), ha, hb,
    fun w hw => htan w (by rwa [hc])⟩
  · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- When the unit leg directions obey the reflection law of the word, every
directed polygon is a periodic ray. -/
theorem exists_periodicRay_of_directedCorners {v : Fin 4 → Point}
    {J : Fin (n + 1) → Finset Face} {u z : Fin (n + 1) → Point} {L : ℝ} (hL : 0 < L)
    (hu : ∀ i, ‖u i‖ = 1)
    (law : ∀ i, ∀ w : Point, (∀ f ∈ J i, ⟪grad v f, w⟫ = 0) → ⟪w, u (i - 1)⟫ = ⟪w, u i⟫)
    (hz : z ∈ directedCorners v J u L) :
    ∃ y : Path, ⇑y = polygonLoop L u z ∧ PeriodicRay v L y := by
  have h0 : ∀ i, 0 ≤ legLength u z i := fun i => (hz.2.1 i).1
  have hd : ∀ i, z (i + 1) - z i = legLength u z i • u i := fun i => (hz.2.1 i).2
  have ht : ∑ i, legLength u z i = L := hz.2.2
  have hper := periodic_polygonLoop hL.ne' u z
  have hin : ∀ i, Inside v (z i) := fun i => (hz.1 i (mem_univ i)).1
  refine exists_periodicRay_of_reflectsAt (inside_polygonLoop hL h0 hd ht hin) hper fun t => ?_
  suffices main : ∀ t, 0 < t → ReflectsAt v (polygonLoop L u z) t by
    obtain ⟨m, hm⟩ := exists_nat_gt (-t / L)
    rw [div_lt_iff₀ hL] at hm
    exact reflectsAt_of_shift (hper.nat_mul m) (main _ (by linarith))
  intro t tpos
  classical
  set S := elapsed u z with hS
  have mono : Monotone S := elapsed_mono h0
  have S0 : S 0 = 0 := Finset.sum_range_zero _
  have turns : ∀ m : ℕ, S (m * (n + 1)) = m * L := by
    intro m
    induction m with
    | zero => simp [S0]
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, hS, elapsed_period ht, ← hS, ih, Nat.cast_succ]
      ring
  obtain ⟨m, hm⟩ := exists_nat_gt (t / L)
  rw [div_lt_iff₀ hL, ← turns] at hm
  have ex1 : ∃ k, t ≤ S k := ⟨_, hm.le⟩
  have ex2 : ∃ k, t < S (k + 1) := ⟨_, hm.trans_le (mono (Nat.le_succ _))⟩
  obtain ⟨p, hp1, hp2⟩ : ∃ p, S p < t ∧ t ≤ S (p + 1) := by
    have h := Nat.find_spec ex1
    have hne : Nat.find ex1 ≠ 0 := by
      intro e
      rw [e, S0] at h
      linarith
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hne
    refine ⟨p, not_le.mp (Nat.find_min ex1 (by omega)), ?_⟩
    rwa [hp] at h
  obtain ⟨q, hq1, hq2⟩ : ∃ q, S q ≤ t ∧ t < S (q + 1) := by
    refine ⟨Nat.find ex2, ?_, Nat.find_spec ex2⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex2) with e | e
    · rw [e, S0]
      exact tpos.le
    · have h := Nat.find_min ex2 (show Nat.find ex2 - 1 < Nat.find ex2 by omega)
      rwa [Nat.sub_add_cancel e, not_lt] at h
  have pq : p ≤ q := by
    by_contra h
    have := mono (show q + 1 ≤ p by omega)
    linarith
  have piece : ∀ (k : ℕ) (s : ℝ), S k ≤ s → s ≤ S (k + 1) → polygonLoop L u z s =
      z (cornerIndex n k) + (s - S k) • u (cornerIndex n k) :=
    fun k _ h1 h2 => polygonLoop_piece hL h0 hd ht k h1 h2
  have corner : ∀ k, p < k → k ≤ q → polygonLoop L u z t = z (cornerIndex n k) := by
    intro k pk kq
    have e : S k = t :=
      le_antisymm ((mono kq).trans hq1) (hp2.trans (mono (Nat.succ_le_of_lt pk)))
    have h := piece k t e.le (e.ge.trans (mono (Nat.le_succ k)))
    rwa [e, sub_self, zero_smul, add_zero] at h
  have chain : ∀ w ∈ tangent v (polygonLoop L u z t), ∀ k, p ≤ k → k ≤ q →
      ⟪w, u (cornerIndex n p)⟫ = ⟪w, u (cornerIndex n k)⟫ := by
    intro w hw k pk
    induction k, pk using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ k pk ih =>
      intro kq
      have e := corner (k + 1) (Nat.lt_succ_of_le pk) kq
      have h := law (cornerIndex n (k + 1)) w fun f hf => by
        refine hw f (mem_faces.mpr ?_)
        rw [e]
        exact (hz.1 _ (mem_univ _)).2 f hf
      rw [cornerIndex_succ, add_sub_cancel_right] at h
      rw [cornerIndex_succ, ih (by omega), h]
  set δ := min (t - S p) (S (q + 1) - t) with hδ
  have d1 : δ ≤ t - S p := min_le_left _ _
  have d2 : δ ≤ S (q + 1) - t := min_le_right _ _
  refine ⟨u (cornerIndex n p), u (cornerIndex n q), δ,
    lt_min (sub_pos.mpr hp1) (sub_pos.mpr hq2), fun s hs => ?_, fun s hs => ?_, hu _, hu _,
    fun w hw => chain w hw q pq le_rfl⟩
  · rw [piece p s (by linarith [hs.1]) (hs.2.trans hp2), piece p t hp1.le hp2]
    module
  · rw [piece q s (hq1.trans hs.1) (by linarith [hs.2]), piece q t hq1 hq2.le]
    module

/-- The polygon depends continuously on its corners and the time. -/
theorem continuous_polygonPoint (u : Fin (n + 1) → Point) :
    Continuous fun q : (Fin (n + 1) → Point) × ℝ => polygonPoint u q.1 q.2 := by
  have hz : ∀ i : Fin (n + 1), Continuous fun q : (Fin (n + 1) → Point) × ℝ => q.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  have hl : ∀ i, Continuous fun q : (Fin (n + 1) → Point) × ℝ => legLength u q.1 i :=
    fun i => continuous_const.inner ((hz _).sub (hz _))
  have he : ∀ k, Continuous fun q : (Fin (n + 1) → Point) × ℝ => elapsed u q.1 k :=
    fun k => continuous_finsetSum _ fun _ _ => hl _
  have hr : ∀ i : Fin (n + 1), Continuous fun q : (Fin (n + 1) → Point) × ℝ =>
      ramp (legLength u q.1 i) (q.2 - elapsed u q.1 i.val) :=
    fun i => continuous_const.max ((continuous_snd.sub (he _)).min (hl i))
  exact (hz 0).add (continuous_finsetSum _ fun i _ => (hr i).smul continuous_const)

/-- The loop depends continuously on its corners and the time. -/
theorem continuous_polygonLoop_directed {v : Fin 4 → Point} {J : Fin (n + 1) → Finset Face}
    {u : Fin (n + 1) → Point} {L : ℝ} :
    Continuous fun p : directedCorners v J u L × ℝ => polygonLoop L u p.1.val p.2 := by
  let f : directedCorners v J u L × ℝ → ℝ → Point := fun q r => polygonPoint u q.1.val (r * L)
  have hf : Continuous (Function.uncurry f) :=
    (continuous_polygonPoint u).comp ((continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.mul continuous_const))
  have ends : ∀ q, f q 0 = f q 1 := by
    intro q
    simp only [f, zero_mul, one_mul]
    exact polygonPoint_ends (fun i => (q.1.property.2.1 i).1) (fun i => (q.1.property.2.1 i).2)
      q.1.property.2.2
  exact ContinuousOn.comp_fract (s := fun q : directedCorners v J u L × ℝ => q.2 / L)
    hf.continuousOn (continuous_snd.div_const L) ends

end HearingTetrahedra.Wave.PeriodicTrace
