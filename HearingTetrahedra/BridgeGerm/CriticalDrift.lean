import HearingTetrahedra.BridgeGerm.WindowRecord

/-!
# The drift at a nearly maximal choice of anchors

Around separated anchors the inner product of the score with a window increment is a linear
function of the offset minus the squared length of the label times the absolute offset.  If the rate
at the anchors is within a bounded amount of its maximum, comparison with the anchors moved by a
long distance shows that the slope of the linear part is small.
-/

noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The slope of the linear part of the drift at one anchor. -/
def slope (N : ℝ) (a : I → V) (t : I → ℕ) (i : I) : ℝ := by
  classical
  exact ∑ j, (if j = i then (1 - 2 * (t i / N)) * ‖a i‖ ^ 2
    else 2 * ((if t i ≤ t j then 1 else 0) - t j / N) * ⟪a j, a i⟫)

/-- Near an anchor the drift is linear apart from the absolute value of the offset. -/
theorem inner_score_increment {N : ℕ} (hN : 0 < N) (a : I → V) {t : I → ℕ} (ht : ∀ i, t i ≤ N)
    (i : I) {d u : ℝ} (hsep : ∀ j, j ≠ i → d ≤ |(t j : ℝ) - t i|) (hu : |u| ≤ d)
    (h0 : 0 ≤ (t i : ℝ) + u) (h1 : (t i : ℝ) + u ≤ N) :
    ⟪score N a t, pathVector N (t i + u) (a i) - pathVector N (t i) (a i)⟫ =
      slope N a t i * u - ‖a i‖ ^ 2 * |u| := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm (j : I) : (t j : ℝ) ∈ Set.Icc (0 : ℝ) N :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast ht j⟩
  have hterm (j : I) : ⟪pathVector N (t j) (a j),
      pathVector N (t i + u) (a i) - pathVector N (t i) (a i)⟫ =
      (if j = i then (1 - 2 * (t i / N)) * ‖a i‖ ^ 2
        else 2 * ((if t i ≤ t j then 1 else 0) - t j / N) * ⟪a j, a i⟫) * u -
        (if j = i then ‖a i‖ ^ 2 * |u| else 0) := by
    rw [inner_sub_right, inner_pathVector hN0 (hm j) ⟨h0, h1⟩, inner_pathVector hN0 (hm j) (hm i)]
    obtain ⟨hu1, hu2⟩ := abs_le.mp hu
    split_ifs with h2 h3
    · subst h2
      rw [real_inner_self_eq_norm_sq, min_self]
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h, min_eq_left (by linarith)]
        ring
      · rw [abs_of_nonpos h, min_eq_right (by linarith)]
        ring
    · have h4 : (t i : ℝ) ≤ t j := by exact_mod_cast h3
      have h5 := hsep j h2
      rw [abs_of_nonneg (by linarith)] at h5
      rw [min_eq_right h4, min_eq_right (by linarith)]
      ring
    · have h4 : (t j : ℝ) ≤ t i := by exact_mod_cast (not_le.mp h3).le
      have h5 := hsep j h2
      rw [abs_of_nonpos (by linarith)] at h5
      rw [min_eq_left h4, min_eq_left (by linarith)]
      ring
  rw [score, sum_inner, Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib,
    ← Finset.sum_mul, slope]
  simp

/-- Moving one anchor changes the score by the corresponding increment. -/
theorem score_update [DecidableEq I] (N : ℝ) (a : I → V) (t : I → ℕ) (i : I) (k : ℕ) :
    score N a (Function.update t i k) =
      score N a t + (pathVector N k (a i) - pathVector N (t i) (a i)) := by
  rw [score, score, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  rw [Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  abel

/-- The rate after moving one anchor. -/
theorem rate_update [DecidableEq I] {N : ℕ} (hN : 0 < N) (a : I → V) {t : I → ℕ}
    (ht : ∀ i, t i ≤ N) (i : I) {k : ℕ} (hk : k ≤ N) :
    rate N a (Function.update t i k) = rate N a t +
      ⟪score N a t, pathVector N k (a i) - pathVector N (t i) (a i)⟫ +
        (|(k : ℝ) - t i| - ((k : ℝ) - t i) ^ 2 / N) * ‖a i‖ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [rate, rate, score_update, @norm_add_sq_real, norm_sq_pathVector_sub hN0
    ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩ ⟨Nat.cast_nonneg _, by exact_mod_cast ht i⟩]
  ring

/-- At nearly maximal separated anchors the slope is small. -/
theorem abs_slope_le {N : ℕ} (hN : 0 < N) (a : I → V) {t : I → ℕ} (ht : ∀ i, t i ≤ N) {F D : ℝ}
    (hF : ∀ s : I → ℕ, (∀ i, s i < N) → rate N a s ≤ F) (hD : F - D ≤ rate N a t) (i : I) {d : ℕ}
    (hd : 0 < d) (hsep : ∀ j, j ≠ i → (d : ℝ) ≤ |(t j : ℝ) - t i|) (h0 : d ≤ t i)
    (h1 : t i + d < N) (ht' : ∀ i, t i < N) :
    |slope N a t i| ≤ D / d + d / N * ‖a i‖ ^ 2 := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h0' : (d : ℝ) ≤ t i := by exact_mod_cast h0
  have h1' : (t i : ℝ) + d ≤ N := by exact_mod_cast h1.le
  have hmove (k : ℕ) (hk : k < N) : rate N a (Function.update t i k) ≤ F := by
    refine hF _ fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact ht' j
  have hup := hmove (t i + d) h1
  have hdown := hmove (t i - d) (by omega)
  rw [rate_update hN a ht i h1.le] at hup
  rw [rate_update hN a ht i (by omega : t i - d ≤ N)] at hdown
  have e1 : ((t i + d : ℕ) : ℝ) = t i + d := by push_cast; ring
  have e2 : ((t i - d : ℕ) : ℝ) = t i + -d := by rw [Nat.cast_sub h0]; ring
  rw [e1, inner_score_increment hN a ht i hsep (abs_of_pos hd0).le (by linarith) h1',
    abs_of_pos hd0, add_sub_cancel_left, abs_of_pos hd0] at hup
  rw [e2, inner_score_increment hN a ht i hsep (by rw [abs_neg, abs_of_pos hd0]) (by linarith)
    (by linarith), abs_neg, abs_of_pos hd0, add_sub_cancel_left, abs_neg, abs_of_pos hd0] at hdown
  have h2 : slope N a t i * d ≤ D + d ^ 2 / N * ‖a i‖ ^ 2 := by linarith
  have h3 : -(slope N a t i * d) ≤ D + d ^ 2 / N * ‖a i‖ ^ 2 := by
    rw [neg_sq] at hdown
    linarith
  have h4 : |slope N a t i| * d ≤ D + d ^ 2 / N * ‖a i‖ ^ 2 := by
    rw [← abs_of_pos hd0, ← abs_mul, abs_of_pos hd0]
    exact abs_le'.mpr ⟨h2, h3⟩
  have h5 : D / d + d / N * ‖a i‖ ^ 2 = (D + d ^ 2 / N * ‖a i‖ ^ 2) / d := by
    field_simp
  rw [h5, le_div_iff₀ hd0]
  exact h4

end HearingTetrahedra.BridgeGerm
