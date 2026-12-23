import HearingTetrahedra.Wave.ImageEvaluation.ContactPassage
import HearingTetrahedra.Wave.ImageEvaluation.OrbitNormalForm

/-!
# Subdivision of a closed ray at interior places

A closed ray that is off all faces at a dense set of times is divided by finitely many interior
places into pieces that contain one contact point each. The positions at these places determine the
ray among all periodic rays of the same period.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {y y' : Path}

/-- The ray passes one contact point between the times `s` and `t`. -/
def Step (v : Fin 4 → Point) (y : Path) (s t : ℝ) : Prop :=
  ∃ c ∈ Ioo s t, Passage v y (contactFaces v (y c)) s t c

private theorem contactFaces_eq_empty {x : Point} (h : ∀ k, 0 < bary v k x) :
    contactFaces v x = ∅ := Finset.filter_eq_empty_iff.mpr fun k _ => (h k).ne'

/-- The time `t` is reached from `a` by finitely many pieces that begin at interior places. -/
private def Reach (v : Fin 4 → Point) (y : Path) (a t : ℝ) : Prop :=
  ∃ (n : ℕ) (τ : ℕ → ℝ), τ 0 = a ∧ τ n = t ∧
    ∀ i < n, Step v y (τ i) (τ (i + 1)) ∧ ∀ k, 0 < bary v k (y (τ i))

private theorem Reach.next {a s t : ℝ} (h : Reach v y a s) (hs : ∀ k, 0 < bary v k (y s))
    (hst : Step v y s t) : Reach v y a t := by
  obtain ⟨n, τ, h0, h1, h2⟩ := h
  refine ⟨n + 1, fun i => if i ≤ n then τ i else t, by simp [h0], by simp, fun i hi => ?_⟩
  have hin : i ≤ n := by omega
  rcases hin.lt_or_eq with h3 | rfl
  · have h4 : i + 1 ≤ n := h3
    simp only [if_pos hin, if_pos h4]
    exact h2 i h3
  · simp only [le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false, h1]
    exact ⟨hst, hs⟩

/-- **Subdivision into passages.** -/
theorem exists_subdivision (hy : PeriodicRay v L y) (ht : Transversal v y) {a b : ℝ} (hab : a ≤ b)
    (ha : ∀ k, 0 < bary v k (y a)) (hb : ∀ k, 0 < bary v k (y b)) :
    ∃ (n : ℕ) (τ : ℕ → ℝ), τ 0 = a ∧ τ n = b ∧
      ∀ i < n, Step v y (τ i) (τ (i + 1)) ∧ ∀ k, 0 < bary v k (y (τ i)) := by
  let S : Set ℝ := {t | t ∈ Icc a b ∧ (∀ k, 0 < bary v k (y t)) ∧ Reach v y a t}
  have haS : a ∈ S := ⟨left_mem_Icc.mpr hab, ha, 0, fun _ => a, rfl, rfl, by simp⟩
  have hbdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  let s := sSup S
  have has : a ≤ s := le_csSup hbdd haS
  have hsb : s ≤ b := csSup_le ⟨a, haS⟩ fun t ht => ht.1.2
  obtain ⟨ρ, hρ, -, hpass⟩ := exists_passage hy s
  obtain ⟨t, htS, hts⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (show s - ρ < sSup S by
    change s - ρ < s
    linarith)
  have hle : t ≤ s := le_csSup hbdd htS
  by_cases hs : ∀ k, 0 < bary v k (y s)
  · -- the supremum is an interior time
    obtain ⟨σ, hσ, hin, hfree⟩ := exists_free_passage hy hs
    obtain ⟨t', htS', hts'⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (show s - σ < sSup S by
      change s - σ < s
      linarith)
    have hle' : t' ≤ s := le_csSup hbdd htS'
    have hstep (b' : ℝ) (h1 : t' < b') (h2 : b' ≤ s + σ) : Step v y t' b' := by
      refine ⟨(t' + b') / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have h3 := hin ((t' + b') / 2) ⟨by linarith, by linarith⟩
      rw [contactFaces_eq_empty h3]
      exact hfree t' b' hts'.le h2 _ ⟨by linarith, by linarith⟩
    rcases hsb.eq_or_lt with h1 | h1
    · rcases hle'.eq_or_lt with h2 | h2
      · obtain ⟨n, τ, h3⟩ := htS'.2.2
        exact ⟨n, τ, h3.1, h3.2.1.trans (h2.trans h1), h3.2.2⟩
      · exact htS'.2.2.next htS'.2.1 (hstep b (by linarith) (by linarith))
    · exfalso
      let b' := min b (s + σ)
      have h2 : s < b' := lt_min h1 (by linarith)
      have h3 : b' ≤ s + σ := min_le_right _ _
      have h4 : b' ∈ S := ⟨⟨by linarith, min_le_left _ _⟩, hin b' ⟨by linarith, h3⟩,
        htS'.2.2.next htS'.2.1 (hstep b' (by linarith) h3)⟩
      exact absurd (le_csSup hbdd h4) (not_le.mpr h2)
  · -- the supremum is a contact time
    have h1 : s < b := hsb.lt_of_ne fun h => hs (h ▸ hb)
    have h2 : t < s := hle.lt_of_ne fun h => hs (h ▸ htS.2.1)
    exfalso
    let b' := min b (s + ρ)
    have h3 : s < b' := lt_min h1 (by linarith)
    have h4 : b' ≤ s + ρ := min_le_right _ _
    have h5 := hpass t ⟨hts.le, hle⟩ b' ⟨h3.le, h4⟩
    have h6 : b' ∈ S := ⟨⟨by linarith, min_le_left _ _⟩,
      h5.interior hy ht b' (right_mem_Icc.mpr (by linarith)) h3.ne',
      htS.2.2.next htS.2.1 ⟨s, ⟨h2, h3⟩, h5⟩⟩
    exact absurd (le_csSup hbdd h6) (not_le.mpr h3)

/-- The pieces of a closed ray with interior base point. The first two places are at time zero, and
the piece `j` begins at the place `j + 1`. -/
structure PlaceData (v : Fin 4 → Point) (y : Path) (L : ℝ) {q : ℕ} (a : Fin q → ℝ)
    (τ : ℕ → ℝ) : Prop where
  /-- The pieces begin at time zero. -/
  zero : τ 0 = 0
  /-- The pieces end at the period. -/
  last : τ (q + 1) = L
  /-- Every piece passes one contact point. -/
  step : ∀ i < q + 1, Step v y (τ i) (τ (i + 1))
  /-- The places are off all faces. -/
  inside : ∀ i < q + 1, ∀ k, 0 < bary v k (y (τ i))
  /-- The durations of the later pieces. -/
  duration : ∀ l : Fin q, a l = τ (l + 2) - τ (l + 1)

/-- Every transversal closed ray with interior base point has such pieces. -/
theorem exists_placeData (hy : PeriodicRay v L y) (ht : Transversal v y) (hL : 0 < L)
    (h0 : ∀ k, 0 < bary v k (y 0)) : ∃ (q : ℕ) (a : Fin q → ℝ) (τ : ℕ → ℝ),
      PlaceData v y L a τ := by
  have h1 : y L = y 0 := by simpa using PeriodicRay.periodic hy 0
  obtain ⟨n, τ, h2, h3, h4⟩ := exists_subdivision hy ht hL.le h0 (h1 ▸ h0)
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h, h2] at h3
    exact hL.ne h3
  exact ⟨q, fun l => τ (l + 2) - τ (l + 1), τ, h2, h3, fun i hi => (h4 i hi).1,
    fun i hi => (h4 i hi).2, fun _ => rfl⟩

namespace PlaceData

variable {q : ℕ} {a : Fin q → ℝ} {τ : ℕ → ℝ}

/-- The times increase. -/
theorem lt (h : PlaceData v y L a τ) {i : ℕ} (hi : i < q + 1) : τ i < τ (i + 1) := by
  obtain ⟨c, hc, -⟩ := h.step i hi
  exact hc.1.trans hc.2

/-- The durations are positive. -/
theorem pos (h : PlaceData v y L a τ) (l : Fin q) : 0 < a l := by
  rw [h.duration]
  exact sub_pos.mpr (h.lt (i := l + 1) (by omega))

private theorem sum_Ici (h : PlaceData v y L a τ) (l : Fin q) :
    ∑ j ∈ Finset.Ici l, a j = L - τ (l + 1) := by
  have h1 : ∑ j ∈ Finset.Ici l, a j =
      ∑ i ∈ Finset.Ico (l : ℕ) q, (τ (i + 1 + 1) - τ (i + 1)) := by
    rw [← Fin.map_valEmbedding_Ici, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => h.duration j
  rw [h1, Finset.sum_Ico_sub (fun i => τ (i + 1)) l.isLt.le, h.last]

/-- The times of the later places. -/
theorem lateTime_eq (h : PlaceData v y L a τ) (l : Fin q) : lateTime L a l = τ (l + 1) := by
  rw [lateTime, h.sum_Ici]
  ring

/-- The sum of the later durations. -/
theorem sum_eq (h : PlaceData v y L a τ) : ∑ l, a l = L - τ 1 := by
  have h1 : ∑ l, a l = ∑ i ∈ Finset.range q, (τ (i + 1 + 1) - τ (i + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range fun i => τ (i + 1 + 1) - τ (i + 1)]
    exact Finset.sum_congr rfl fun j _ => h.duration j
  rw [h1, Finset.sum_range_sub fun i => τ (i + 1), h.last]

/-- The later durations do not fill the period. -/
theorem sum_lt (h : PlaceData v y L a τ) : ∑ l, a l < L := by
  have h1 := h.lt (i := 0) (by omega)
  rw [h.zero, zero_add] at h1
  rw [h.sum_eq]
  linarith

/-- The time of the place `j + 1`. -/
theorem placeTime_succ (h : PlaceData v y L a τ) (j : Fin (q + 1)) :
    placeTime L a j.succ = τ j := by
  refine Fin.cases ?_ (fun l => ?_) j
  · exact h.zero.symm
  · exact h.lateTime_eq l

/-- **The places determine the ray.** -/
theorem eq_of_places (h : PlaceData v y L a τ) (hy : PeriodicRay v L y) (hL : 0 < L)
    (hy' : PeriodicRay v L y') (h0 : y' 0 = y 0)
    (hl : ∀ l, y' (lateTime L a l) = y (lateTime L a l)) : y' = y := by
  have hper := PeriodicRay.periodic hy
  have hper' := PeriodicRay.periodic hy'
  have h1 : ∀ i ≤ q + 1, y' (τ i) = y (τ i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [h.zero, h0]
    rcases hi.lt_or_eq with h2 | rfl
    · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      have h3 := hl ⟨l, by omega⟩
      rwa [h.lateTime_eq] at h3
    · have e1 := hper 0
      have e2 := hper' 0
      rw [zero_add] at e1 e2
      rw [h.last, e1, e2, h0]
  have h2 : ∀ i ≤ q + 1, ∀ s ∈ Icc 0 (τ i), y' s = y s := by
    intro i
    induction i with
    | zero =>
      intro _ s hs
      rw [h.zero] at hs
      rw [le_antisymm hs.2 hs.1, h0]
    | succ i ih =>
      intro hi s hs
      rcases le_total s (τ i) with h3 | h3
      · exact ih (by omega) s ⟨hs.1, h3⟩
      · obtain ⟨c, -, hc⟩ := h.step i (by omega)
        exact hc.eq_of_ends (h.lt (by omega)) hy hy' (h1 i (by omega)) (h1 (i + 1) hi) s ⟨h3, hs.2⟩
  ext1 s
  let n : ℤ := ⌊s / L⌋
  have e1 : (n : ℝ) ≤ s / L := Int.floor_le _
  have e2 : s / L < n + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hL] at e1
  rw [div_lt_iff₀ hL] at e2
  rw [show s = s - n * L + n * L by ring, hper'.int_mul n, hper.int_mul n]
  refine h2 (q + 1) le_rfl _ ⟨by linarith, ?_⟩
  rw [h.last]
  linarith

end PlaceData

end HearingTetrahedra.Wave.ImageEvaluation
