import HearingTetrahedra.BridgeGerm.RecordIncrements

/-!
# Record increments on a circle

On a circle of `N` places the maximum of a sequence is compared with the sum of the increments over
the `K` preceding places.  Cutting the circle at a distance from a maximizer shows that the error is
bounded by minima of pairs of values at distant places.
-/

noncomputable section

open Finset
open scoped ENNReal

namespace HearingTetrahedra.BridgeGerm

/-- The amount by which the value at `j` exceeds the `K` preceding values on the circle. -/
def cyclicRecord (N K : ℕ) (x : ℕ → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  x j - (range K).sup fun k => x ((j + (N - 1 - k)) % N)

/-- Two places on the circle at distance at least `K` in both directions. -/
def CyclicFar (N K j k : ℕ) : Prop := K ≤ (j + (N - k)) % N ∧ (j + (N - k)) % N + K ≤ N

/-- The sum of the minima of the values at distant places. -/
def farMinima (N K : ℕ) (x : ℕ → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ∑ p ∈ (range N ×ˢ range N).filter fun p => CyclicFar N K p.1 p.2, min (x p.1) (x p.2)

/-- A cyclic increment is at most the value. -/
theorem cyclicRecord_le (N K : ℕ) (x : ℕ → ℝ≥0∞) (j : ℕ) : cyclicRecord N K x j ≤ x j :=
  tsub_le_self

/-- One pair of distant places is bounded by the sum over all pairs. -/
theorem min_le_farMinima {N K j k : ℕ} (x : ℕ → ℝ≥0∞) (hj : j < N) (hk : k < N)
    (h : CyclicFar N K j k) : min (x j) (x k) ≤ farMinima N K x := by
  classical
  have hmem : ((j, k) : ℕ × ℕ) ∈ (range N ×ˢ range N).filter fun p => CyclicFar N K p.1 p.2 :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hj, mem_range.mpr hk⟩, h⟩
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => min (x p.1) (x p.2)) (fun _ _ => zero_le) hmem

/-- Rotation of the places by a fixed amount permutes the circle. -/
theorem sum_rotate {N : ℕ} (hN : 0 < N) (c : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑ k ∈ range N, f ((c + k) % N) = ∑ j ∈ range N, f j := by
  refine Finset.sum_bij (fun k _ => (c + k) % N) (fun k _ => mem_range.mpr (Nat.mod_lt _ hN))
    (fun k hk l hl h => ?_) (fun j hj => ?_) fun _ _ => rfl
  · have h1 : k ≡ l [MOD N] := Nat.ModEq.add_left_cancel' c h
    exact h1.eq_of_lt_of_lt (mem_range.mp hk) (mem_range.mp hl)
  · refine ⟨(j + (N - c % N)) % N, mem_range.mpr (Nat.mod_lt _ hN), ?_⟩
    have h1 := (Nat.mod_lt c hN).le
    have h2 : c + (j + (N - c % N)) = j + N * (c / N + 1) := by
      have := Nat.div_add_mod c N
      have h3 : N * (c / N + 1) = N * (c / N) + N := by ring
      omega
    rw [Nat.add_mod_mod, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]

/-- The difference of two places is unchanged by a rotation. -/
theorem rotate_sub_mod {N : ℕ} (hN : 0 < N) (c k l : ℕ) (hl : l ≤ k) (hk : k < N) :
    ((c + k) % N + (N - (c + l) % N)) % N = k - l := by
  have h1 := Nat.div_add_mod (c + k) N
  have h2 := Nat.div_add_mod (c + l) N
  have h3 := Nat.mod_lt (c + l) hN
  have h4 := Nat.mod_lt (c + k) hN
  rcases Nat.lt_or_ge ((c + k) % N) ((c + l) % N) with h | h
  · have h5 : (c + k) / N = (c + l) / N + 1 := by
      have h6 : (c + l) / N ≤ (c + k) / N := Nat.div_le_div_right (by omega)
      have h7 : (c + k) / N ≤ (c + l) / N + 1 := by
        rw [← Nat.add_div_right _ hN]
        exact Nat.div_le_div_right (by omega)
      rcases Nat.lt_or_ge ((c + l) / N) ((c + k) / N) with h8 | h8
      · omega
      · rw [le_antisymm h8 h6] at h1
        omega
    rw [h5, mul_add, mul_one] at h1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have h5 : (c + k) / N = (c + l) / N := by
      have h6 : (c + l) / N ≤ (c + k) / N := Nat.div_le_div_right (by omega)
      by_contra h7
      have h8 : N * ((c + l) / N + 1) ≤ N * ((c + k) / N) := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add, mul_one] at h8
      omega
    rw [h5] at h1
    have h6 : (c + k) % N + (N - (c + l) % N) = (k - l) + N := by omega
    rw [h6, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Away from the cut the cyclic increment is the increment of the rotated sequence. -/
theorem cyclicRecord_rotate {N K c k : ℕ} (x : ℕ → ℝ≥0∞) (hK : K ≤ k) (hk : k < N) :
    cyclicRecord N K x ((c + k) % N) = localRecord K (fun l => x ((c + l) % N)) k := by
  have hN : 0 < N := by omega
  rw [cyclicRecord, localRecord]
  congr 1
  have h1 (i : ℕ) (hi : i < K) : ((c + k) % N + (N - 1 - i)) % N = (c + (k - 1 - i)) % N := by
    rw [Nat.mod_add_mod, show c + k + (N - 1 - i) = c + (k - 1 - i) + N by omega,
      Nat.add_mod_right]
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [h1 i hi']
    exact le_sup (f := fun l => x ((c + l) % N)) (mem_Ico.mpr ⟨by omega, by omega⟩)
  · refine Finset.sup_le fun l hl => ?_
    obtain ⟨h2, h3⟩ := mem_Ico.mp hl
    have h4 := le_sup (f := fun i => x (((c + k) % N + (N - 1 - i)) % N))
      (mem_range.mpr (by omega : k - 1 - l < K))
    beta_reduce at h4
    rw [h1 _ (by omega), show k - 1 - (k - 1 - l) = l by omega] at h4
    exact h4

/-- **Maximum on a circle.**  The maximum and the sum of the cyclic increments differ by at most a
multiple of the minima at distant places. -/
theorem sup_and_sum_cyclicRecord_le {N K : ℕ} (hK : 0 < K) (hN : 4 * K ≤ N) (x : ℕ → ℝ≥0∞) :
    (range N).sup x ≤ ∑ j ∈ range N, cyclicRecord N K x j + N ^ 2 * farMinima N K x ∧
      ∑ j ∈ range N, cyclicRecord N K x j ≤ (range N).sup x + N ^ 2 * farMinima N K x := by
  have hN0 : 0 < N := by omega
  obtain ⟨m, hm, hmax⟩ := exists_mem_eq_sup (range N) ⟨0, mem_range.mpr hN0⟩ x
  have hm' := mem_range.mp hm
  let c := m + (N - 2 * K)
  let y : ℕ → ℝ≥0∞ := fun k => x ((c + k) % N)
  have hy : y (2 * K) = x m := by
    simp only [y, c]
    rw [show m + (N - 2 * K) + 2 * K = m + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm']
  have hle (k : ℕ) : y k ≤ y (2 * K) := by
    rw [hy, ← hmax]
    exact le_sup (f := x) (mem_range.mpr (Nat.mod_lt _ hN0))
  have hsup : (range N).sup y = (range N).sup x := by
    refine le_antisymm (Finset.sup_le fun k _ => (hle k).trans (by rw [hy, hmax])) ?_
    rw [hmax, ← hy]
    exact le_sup (f := y) (mem_range.mpr (by omega))
  set E := farMinima N K x
  have hfar (k l : ℕ) (hl : l ≤ k) (hk : k < N) (h1 : K ≤ k - l) (h2 : k - l + K ≤ N) :
      min (y k) (y l) ≤ E := by
    refine min_le_farMinima x (Nat.mod_lt _ hN0) (Nat.mod_lt _ hN0) ?_
    rw [CyclicFar, rotate_sub_mod hN0 c k l hl hk]
    exact ⟨h1, h2⟩
  have hsmall (k : ℕ) (hk : k < K) : y k ≤ E := by
    have h1 := hfar (2 * K) k (by omega) (by omega) (by omega) (by omega)
    rwa [min_eq_right (hle k)] at h1
  have hsum : ∑ j ∈ range N, cyclicRecord N K x j =
      ∑ k ∈ range N, cyclicRecord N K x ((c + k) % N) := (sum_rotate hN0 c _).symm
  have hsplit (f : ℕ → ℝ≥0∞) : ∑ k ∈ range N, f k = ∑ k ∈ range K, f k + ∑ k ∈ Ico K N, f k :=
    (sum_range_add_sum_Ico f (by omega)).symm
  have hKE : (K : ℝ≥0∞) * E ≤ N ^ 2 * E := by
    gcongr
    have : K ≤ N ^ 2 := by nlinarith
    exact_mod_cast this
  have hhead (f : ℕ → ℝ≥0∞) (hf : ∀ k, f k ≤ y k) : ∑ k ∈ range K, f k ≤ K * E := by
    refine (sum_le_sum fun k hk => (hf k).trans (hsmall k (mem_range.mp hk))).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have hrot (k : ℕ) (hk : k ∈ Ico K N) :
      cyclicRecord N K x ((c + k) % N) = localRecord K y k :=
    cyclicRecord_rotate x (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
  constructor
  · rw [← hsup, ← sum_record, hsplit, hsum, hsplit fun k => cyclicRecord N K x ((c + k) % N)]
    refine (add_le_add ((hhead _ (record_le y)).trans hKE) (sum_le_sum fun k hk =>
      (record_le_localRecord K y k).trans (hrot k hk).ge)).trans ?_
    rw [add_comm]
    gcongr
    exact le_add_self
  · have htail : ∑ k ∈ Ico K N, localRecord K y k ≤
        ∑ k ∈ Ico K N, record y k + ∑ k ∈ Ico K N, ((k - K : ℕ) : ℝ≥0∞) * E := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun k hk => (localRecord_le_record_add K y k).trans ?_
      obtain ⟨h1, h2⟩ := mem_Ico.mp hk
      gcongr
      refine (sum_le_sum fun l hl => ?_).trans (by rw [sum_const, card_range, nsmul_eq_mul])
      have h3 := mem_range.mp hl
      rcases Nat.lt_or_ge l K with h4 | h4
      · exact (min_le_right _ _).trans (hsmall l h4)
      · exact hfar k l (by omega) h2 (by omega) (by omega)
    have hcount : (K : ℝ≥0∞) * E + ∑ k ∈ Ico K N, ((k - K : ℕ) : ℝ≥0∞) * E ≤ N ^ 2 * E := by
      rw [← sum_mul, ← add_mul]
      gcongr
      have h1 : ∑ k ∈ Ico K N, (k - K) ≤ (N - K) * N := by
        refine (sum_le_sum (g := fun _ => N) fun k hk => by
          have := (mem_Ico.mp hk).2
          omega).trans ?_
        rw [sum_const, Nat.card_Ico, smul_eq_mul]
      have h2 : K + ∑ k ∈ Ico K N, (k - K) ≤ N ^ 2 := by
        have h3 : (N - K) * N + K * N = N ^ 2 := by
          rw [← add_mul, Nat.sub_add_cancel (by omega), sq]
        nlinarith
      exact_mod_cast h2
    have hrec : ∑ k ∈ Ico K N, record y k ≤ (range N).sup x := by
      rw [← hsup, ← sum_record, hsplit]
      exact le_add_self
    rw [hsum, hsplit fun k => cyclicRecord N K x ((c + k) % N), sum_congr rfl hrot]
    calc _ ≤ K * E + (∑ k ∈ Ico K N, record y k + ∑ k ∈ Ico K N, ((k - K : ℕ) : ℝ≥0∞) * E) :=
          add_le_add (hhead _ fun k => cyclicRecord_le N K x _) htail
      _ = ∑ k ∈ Ico K N, record y k +
          (K * E + ∑ k ∈ Ico K N, ((k - K : ℕ) : ℝ≥0∞) * E) := by ring
      _ ≤ _ := add_le_add hrec hcount

end HearingTetrahedra.BridgeGerm
