import HearingTetrahedra.InsertionGerm.OrderSlices

/-!
# The order of the labels after the cut

After the cut of the circle the labels are visited in a linear order.  The sum of the labels which
are visited later is a difference of cumulative points.  In a slice, all labels are separated by a
long gap, except the two labels next to the exceptional gap.
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {n : ℕ} {σ : Equiv.Perm (Fin n)}

/-- The positions of the labels are different. -/
theorem rank_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (rank σ) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact fun _ => rfl
  · intro h
    simp [rank] at h
  · intro h
    simp [rank] at h
  · intro h
    have h1 : σ.symm i = σ.symm j := Fin.ext (by simpa [rank] using h)
    rw [σ.symm.injective h1]

/-- The number of labels visited between the cut and a position. -/
def cutRank (n k r : ℕ) : ℕ := if k < r then r - (k + 1) else r + n - k

/-- A gap between two positions separates the partial sums. -/
theorem sum_cutSet_add_le {k l : Fin (n + 1)} {r s : ℕ} (g : Fin (n + 1) → ℕ) (_hr : r ≤ n)
    (hs : s ≤ n) (h : cutRank n k r < cutRank n k s) (hl : l ∈ cutSet k s) (hl' : l ∉ cutSet k r) :
    ∑ j ∈ cutSet k r, g j + g l ≤ ∑ j ∈ cutSet k s, g j := by
  have hsub : insert l (cutSet k r) ⊆ cutSet k s := by
    refine insert_subset hl fun j hj => ?_
    have hj' := j.2
    have hk := k.2
    rw [mem_cutSet] at hj ⊢
    rw [cutRank, cutRank] at h
    split_ifs at hj h ⊢ <;> omega
  have h1 := sum_le_sum_of_subset (f := g) hsub
  rw [sum_insert hl'] at h1
  omega

/-- The gap after a position separates it from all later positions. -/
theorem gap_mem_cutSet {k l : Fin (n + 1)} {r s : ℕ} (_hr : r ≤ n) (hs : s ≤ n)
    (h : cutRank n k r < cutRank n k s) (hl : (l : ℕ) = r) : l ∈ cutSet k s ∧ l ∉ cutSet k r := by
  have hk := k.2
  rw [mem_cutSet, mem_cutSet]
  rw [cutRank, cutRank] at h
  split_ifs at h ⊢ <;> omega

/-- Different positions have different numbers of labels before them. -/
theorem cutRank_ne {k r s : ℕ} (hk : k ≤ n) (hr : r ≤ n) (hs : s ≤ n) (h : r ≠ s) :
    cutRank n k r ≠ cutRank n k s := by
  rw [cutRank, cutRank]
  split_ifs <;> omega

/-- The two labels next to a gap. -/
structure IsNeighbour (σ : Equiv.Perm (Fin n)) (l₀ : Fin (n + 1)) (p q : Fin (n + 1)) : Prop where
  /-- The gap follows the first label. -/
  before : rank σ p = l₀
  /-- The gap precedes the second label. -/
  after : rank σ q = (l₀ : ℕ) + 1

namespace IsNeighbour

variable {k l₀ p q : Fin (n + 1)} (h : IsNeighbour σ l₀ p q)
include h

/-- The two labels are different. -/
theorem ne : p ≠ q := by
  rintro rfl
  have := h.before.symm.trans h.after
  omega

/-- A label with a position different from the one before the gap is not the first label. -/
theorem rank_ne {i : Fin (n + 1)} (hi : i ≠ p) : rank σ i ≠ l₀ := fun h1 =>
  hi (rank_injective σ (h1.trans h.before.symm))

/-- A label with a position different from the one after the gap is not the second label. -/
theorem rank_ne' {i : Fin (n + 1)} (hi : i ≠ q) : rank σ i ≠ (l₀ : ℕ) + 1 := fun h1 =>
  hi (rank_injective σ (h1.trans h.after.symm))

/-- **Later labels are separated by a long gap**, except the two neighbours. -/
theorem place_add_le_of_lt (hk : k ≠ l₀) (m g : ℕ) {i j : Fin (n + 1)}
    (hij : cutRank n k (rank σ i) < cutRank n k (rank σ j)) (hpq : ¬(i = p ∧ j = q)) :
    place σ k (m ^ 2) (slice l₀ m g) i + m ^ 2 + 1 ≤ place σ k (m ^ 2) (slice l₀ m g) j := by
  have hi := rank_le σ i
  have hj := rank_le σ j
  have hkl : (k : ℕ) ≠ l₀ := fun h1 => hk (Fin.ext h1)
  have hkn := k.2
  have hq := rank_le σ q
  rw [h.after] at hq
  have key (l : Fin (n + 1)) (hl : l ≠ l₀) (h1 : l ∈ cutSet k (rank σ j))
      (h2 : l ∉ cutSet k (rank σ i)) :
      place σ k (m ^ 2) (slice l₀ m g) i + m ^ 2 + 1 ≤
        place σ k (m ^ 2) (slice l₀ m g) j := by
    have h3 := sum_cutSet_add_le (slice l₀ m g) hi hj hij h1 h2
    rw [slice_of_ne hl] at h3
    rw [place, place]
    omega
  by_cases hip : i = p
  · have hjq : j ≠ q := fun h1 => hpq ⟨hip, h1⟩
    have h1 := h.rank_ne' hjq
    have h2 := h.before
    obtain ⟨l, hl⟩ : ∃ l : Fin (n + 1), (l : ℕ) = (l₀ : ℕ) + 1 := ⟨⟨l₀ + 1, by omega⟩, rfl⟩
    have h3 : l ∈ cutSet k (rank σ j) ∧ l ∉ cutSet k (rank σ i) := by
      rw [hip, h2] at hij ⊢
      rw [mem_cutSet, mem_cutSet]
      rw [cutRank, cutRank] at hij
      split_ifs at hij ⊢ <;> omega
    exact key l (fun h4 => by rw [h4] at hl; omega) h3.1 h3.2
  · let l : Fin (n + 1) := ⟨rank σ i, by omega⟩
    obtain ⟨h1, h2⟩ := gap_mem_cutSet (l := l) hi hj hij rfl
    exact key l (fun h3 => h.rank_ne hip (congrArg Fin.val h3)) h1 h2

/-- **Separation of the labels.** -/
theorem place_separated (hk : k ≠ l₀) (m g : ℕ) {i j : Fin (n + 1)} (hij : i ≠ j)
    (h1 : ¬(i = p ∧ j = q)) (h2 : ¬(i = q ∧ j = p)) :
    place σ k (m ^ 2) (slice l₀ m g) i + m ^ 2 + 1 ≤ place σ k (m ^ 2) (slice l₀ m g) j ∨
      place σ k (m ^ 2) (slice l₀ m g) j + m ^ 2 + 1 ≤
        place σ k (m ^ 2) (slice l₀ m g) i := by
  rcases lt_or_gt_of_ne (cutRank_ne (n := n) (Nat.lt_succ_iff.mp k.2) (rank_le σ i) (rank_le σ j)
    fun h3 => hij (rank_injective σ h3)) with h3 | h3
  · exact Or.inl (h.place_add_le_of_lt hk m g h3 h1)
  · exact Or.inr (h.place_add_le_of_lt hk m g h3 fun h4 => h2 h4.symm)

/-- The order of the places is the order after the cut. -/
theorem place_lt_iff (hk : k ≠ l₀) (m g : ℕ) {i j : Fin (n + 1)}
    (h1 : ¬(i = p ∧ j = q)) (h2 : ¬(i = q ∧ j = p)) :
    place σ k (m ^ 2) (slice l₀ m g) i < place σ k (m ^ 2) (slice l₀ m g) j ↔
      cutRank n k (rank σ i) < cutRank n k (rank σ j) := by
  constructor
  · intro h3
    by_contra h4
    rcases eq_or_lt_of_le (not_lt.mp h4) with h5 | h5
    · by_cases hij : i = j
      · rw [hij] at h3
        exact lt_irrefl _ h3
      · exact cutRank_ne (n := n) (Nat.lt_succ_iff.mp k.2) (rank_le σ i) (rank_le σ j)
          (fun h6 => hij (rank_injective σ h6)) h5.symm
    · have := h.place_add_le_of_lt hk m g h5 fun h6 => h2 h6.symm
      omega
  · intro h3
    have := h.place_add_le_of_lt hk m g h3 h1
    omega

/-- The place of the second neighbour. -/
theorem place_after (hk : k ≠ l₀) (m g : ℕ) : place σ k (m ^ 2) (slice l₀ m g) q =
    place σ k (m ^ 2) (slice l₀ m g) p + g := by
  have hkl : (k : ℕ) ≠ l₀ := fun h1 => hk (Fin.ext h1)
  have h1 : cutSet k (rank σ q) = insert l₀ (cutSet k (rank σ p)) := by
    ext l
    have hl : l = l₀ ↔ (l : ℕ) = l₀ := Fin.ext_iff
    rw [mem_insert, mem_cutSet, mem_cutSet, h.before, h.after, hl]
    split_ifs <;> omega
  have h2 : l₀ ∉ cutSet k (rank σ p) := by
    rw [mem_cutSet, h.before]
    split_ifs <;> omega
  rw [place, place, h1, sum_insert h2, slice_self]
  omega

/-- The second neighbour is visited directly after the first one. -/
theorem cutRank_after (hk : k ≠ l₀) :
    cutRank n k (rank σ q) = cutRank n k (rank σ p) + 1 := by
  have hkl : (k : ℕ) ≠ l₀ := fun h1 => hk (Fin.ext h1)
  have hkn := k.2
  have hq := rank_le σ q
  rw [h.after] at hq ⊢
  rw [h.before, cutRank, cutRank]
  split_ifs <;> omega

end IsNeighbour

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a : Fin (n + 1) → V}

omit [InnerProductSpace ℝ V] in
/-- **The sum of the labels visited later.** -/
theorem sum_later (ha : ∑ i, a i = 0) (k : Fin (n + 1)) (i : Fin (n + 1)) :
    ∑ j, (if cutRank n k (rank σ i) < cutRank n k (rank σ j) then a j else 0) =
      orderPoint a σ k - orderPoint a σ (rank σ i) := by
  have hi := rank_le σ i
  have hk := k.2
  have h1 (j : Fin (n + 1)) :
      (if cutRank n k (rank σ i) < cutRank n k (rank σ j) then a j else 0) =
        (if rank σ j ≤ (k : ℕ) then a j else 0) - (if rank σ j ≤ rank σ i then a j else 0) +
          if (k : ℕ) < rank σ i then a j else 0 := by
    have hj := rank_le σ j
    simp only [cutRank]
    split_ifs <;> first | omega | simp
  rw [sum_congr rfl fun j _ => h1 j, sum_add_distrib, sum_sub_distrib, ← orderPoint_eq_sum_rank,
    ← orderPoint_eq_sum_rank]
  split_ifs
  · rw [ha, add_zero]
  · rw [sum_const_zero, add_zero]

omit [InnerProductSpace ℝ V] in
/-- **The cumulative point before a label.** -/
theorem exists_previous (ha : ∑ i, a i = 0) (hn : 0 < n) (i : Fin (n + 1)) :
    ∃ l : Fin (n + 1), orderPoint a σ l = orderPoint a σ (rank σ i) - a i ∧
      (l : ℕ) ≠ rank σ i ∧ ∀ l₀ : ℕ, l₀ < n → (l : ℕ) = l₀ → rank σ i = l₀ + 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · refine ⟨Fin.last n, ?_, ?_, fun l₀ h h1 => ?_⟩
    · have h1 : orderPoint a σ 0 = a 0 := by simp [orderPoint]
      have h2 : orderPoint a σ n = 0 := by
        rw [orderPoint_eq_sum_rank, ← ha]
        exact sum_congr rfl fun i _ => if_pos (rank_le σ i)
      rw [Fin.val_last, h2, show rank σ 0 = 0 from rfl, h1, sub_self]
    · rw [Fin.val_last, show rank σ 0 = 0 from rfl]
      omega
    · rw [Fin.val_last] at h1
      omega
  · have h1 : rank σ j.succ = (σ.symm j : ℕ) + 1 := rfl
    refine ⟨(σ.symm j).castSucc, ?_, ?_, fun l₀ _ h2 => ?_⟩
    · have h2 := orderPoint_succ a σ (σ.symm j).2
      rw [Fin.eta, Equiv.apply_symm_apply] at h2
      rw [h1, h2, Fin.val_castSucc, add_sub_cancel_right]
    · rw [h1, Fin.val_castSucc]
      omega
    · rw [Fin.val_castSucc] at h2
      rw [h1, h2]

end HearingTetrahedra.InsertionGerm
