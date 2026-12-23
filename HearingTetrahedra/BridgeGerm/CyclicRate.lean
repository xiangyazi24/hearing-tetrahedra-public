import HearingTetrahedra.BridgeGerm.WindowRecord

/-!
# Cyclic invariance of the rate

When the directions sum to zero, the rate depends only on the differences of the anchors, and only
through a function which is periodic with the length of the bridge.  Turning all anchors around the
circle therefore does not change it.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

/-- Half the variance of an increment of the bridge of length `N` in a unit direction, as a function
of the time difference. -/
def turn (N d : ℝ) : ℝ := |d| - d ^ 2 / N

/-- The function `turn` is even. -/
theorem turn_neg (N d : ℝ) : turn N (-d) = turn N d := by rw [turn, turn, abs_neg, neg_sq]

/-- Subtracting a full turn from a nonnegative difference does not change `turn`. -/
theorem turn_sub {N d : ℝ} (hN : 0 < N) (hd : 0 ≤ d) (hdN : d ≤ N) :
    turn N (d - N) = turn N d := by
  rw [turn, turn, abs_of_nonneg hd, abs_of_nonpos (by linarith)]
  field_simp
  ring

/-- Turning two points around the circle does not change `turn` of their difference. -/
theorem turn_mod {N s u v : ℕ} (hs : s < N) (hu : u < N) (hv : v < N) :
    turn N (((s + u) % N : ℕ) - ((s + v) % N : ℕ) : ℝ) = turn N ((u : ℝ) - v) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le s).trans_lt hs
  have hmod (x : ℕ) (hx : x < N) : (s + x < N ∧ (s + x) % N = s + x) ∨
      (N ≤ s + x ∧ (s + x) % N = s + x - N) := by
    rcases lt_or_ge (s + x) N with h | h
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · exact Or.inr ⟨h, by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]⟩
  have key (x y : ℕ) (hx : x < N) (hxy : y ≤ x) :
      turn N ((x : ℝ) - y - N) = turn N ((x : ℝ) - y) := by
    have h1 : (y : ℝ) ≤ x := by exact_mod_cast hxy
    have h2 : (x : ℝ) ≤ N := by exact_mod_cast hx.le
    exact turn_sub hN (by linarith) (by linarith [y.cast_nonneg (α := ℝ)])
  rcases hmod u hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hmod v hv with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h2, h4]
  · congr 1
    push_cast
    ring
  · rw [Nat.cast_sub h3, ← turn_neg, ← turn_neg N ((u : ℝ) - v), neg_sub (u : ℝ),
      ← key v u hv (by omega)]
    congr 1
    push_cast
    ring
  · rw [Nat.cast_sub h1, ← key u v hu (by omega)]
    congr 1
    push_cast
    ring
  · rw [Nat.cast_sub h1, Nat.cast_sub h3]
    congr 1
    push_cast
    ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The rate in terms of the differences of the anchors. -/
theorem rate_eq_sum_turn {N : ℕ} (hN : 0 < N) {a : I → V} (ha : ∑ i, a i = 0) {t : I → ℕ}
    (ht : ∀ i, t i ≤ N) :
    rate N a t = -(1 / 2) * ∑ i, ∑ j, turn N ((t i : ℝ) - t j) * ⟪a i, a j⟫ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm (i : I) : (t i : ℝ) ∈ Set.Icc (0 : ℝ) N := ⟨(t i).cast_nonneg, by exact_mod_cast ht i⟩
  let β : ℝ → ℝ := fun s => s - s ^ 2 / N
  have hterm (i j : I) : ⟪pathVector N (t i) (a i), pathVector N (t j) (a j)⟫ =
      -(turn N ((t i : ℝ) - t j) * ⟪a i, a j⟫) + β (t i) * ⟪a i, a j⟫ + β (t j) * ⟪a i, a j⟫ := by
    rw [inner_pathVector hN0 (hm i) (hm j), turn]
    simp only [β]
    rcases le_total (t i : ℝ) (t j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]
      field_simp
      ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]
      field_simp
      ring
  have h1 : ∑ i, ∑ j, β (t i) * ⟪a i, a j⟫ = 0 := by
    simp_rw [← Finset.mul_sum, ← inner_sum, ha, inner_zero_right, mul_zero]
    exact Finset.sum_const_zero
  have h2 : ∑ i, ∑ j, β (t j) * ⟪a i, a j⟫ = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← sum_inner, ha, inner_zero_left, mul_zero]
    exact Finset.sum_const_zero
  rw [rate, score, ← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [h1, h2]
  ring

/-- Turning all anchors around the circle does not change the rate. -/
theorem rate_mod {N s : ℕ} (hs : s < N) {a : I → V} (ha : ∑ i, a i = 0) {u : I → ℕ}
    (hu : ∀ i, u i < N) : rate N a (fun i => (s + u i) % N) = rate N a u := by
  have hN : 0 < N := (Nat.zero_le s).trans_lt hs
  rw [rate_eq_sum_turn hN ha fun i => (Nat.mod_lt _ hN).le,
    rate_eq_sum_turn hN ha fun i => (hu i).le]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [turn_mod hs (hu i) (hu j)]

end HearingTetrahedra.BridgeGerm
