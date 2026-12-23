import HearingTetrahedra.Wave.OrbitCover.BandAverageRoot

/-!
# Periodized step increments

A step along a closed spatial period supplies consecutive passage
increments. The increments sum to one and their integrals recover the
differences of the marks.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

namespace HearingTetrahedra.Wave.OrbitCover

/-- The difference of a step evaluated at two shifted positions. -/
def stepIncrement (H : StepProfile) (a b S : ℝ) : ℝ :=
  H.value (S + b) - H.value (S + a)

/-- Sum the step increment over every lift of the root. -/
def periodizedIncrement (H : StepProfile) (L a b S : ℝ) : ℝ :=
  ∑' r : ℤ, stepIncrement H a b (S + (r : ℝ) * L)

/-- Step increments are continuous. -/
theorem continuous_stepIncrement (H : StepProfile) (a b : ℝ) :
    Continuous (stepIncrement H a b) := by
  unfold stepIncrement
  exact (H.smooth.continuous.comp (by fun_prop)).sub
    (H.smooth.continuous.comp (by fun_prop))

/-- Outside the constant tails only finitely many translates contribute. -/
theorem periodizedIncrement_eq_block (H : StepProfile) {L a b S : ℝ}
    (hL : 0 < L) {N : ℕ}
    (hl : S - (N : ℝ) * L + max a b ≤ H.left)
    (hr : H.right ≤ S + (N : ℝ) * L + min a b) :
    periodizedIncrement H L a b S =
      ∑ r ∈ translateBlock N, stepIncrement H a b (S + (r : ℝ) * L) := by
  unfold periodizedIncrement
  apply tsum_eq_sum
  intro r hout
  have hn : ¬ (-(N : ℤ) ≤ r ∧ r < (N : ℤ)) := by
    simpa only [mem_translateBlock] using hout
  unfold stepIncrement
  by_cases hx : r < -(N : ℤ)
  · have hx' : (r : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hx.le
    have hm := mul_le_mul_of_nonneg_right hx' hL.le
    rw [H.zero _ (by linarith [le_max_right a b]),
      H.zero _ (by linarith [le_max_left a b]), sub_self]
  · have hx' : (N : ℤ) ≤ r := by
      by_contra! hh
      exact hn ⟨le_of_not_gt hx, hh⟩
    have hx'' : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hx'
    have hm := mul_le_mul_of_nonneg_right hx'' hL.le
    rw [H.one _ (by linarith [min_le_right a b]),
      H.one _ (by linarith [min_le_left a b]), sub_self]

/-- The periodized increment with endpoints zero and one period is the
periodized root cutoff. -/
theorem periodizedIncrement_period (H : StepProfile) {L : ℝ}
    (hL : 0 < L) (S : ℝ) : periodizedIncrement H L 0 L S = 1 := by
  simpa only [periodizedIncrement, stepIncrement, rootCut, add_zero] using
    tsum_rootCut H hL S

/-- Finitely many consecutive marks with fixed endpoints have total
periodized passage weight one. No spacing hypothesis on the marks is needed. -/
theorem sum_periodizedIncrement (H : StepProfile) {L : ℝ} (hL : 0 < L)
    (S : ℝ) (m : ℕ) (a : ℕ → ℝ) (ha₀ : a 0 = 0) (ham : a m = L) :
    (∑ j ∈ Finset.range m, periodizedIncrement H L (a j) (a (j + 1)) S) = 1 := by
  let R : ℝ := ∑ j ∈ Finset.range (m + 1), |a j|
  have hR (j : ℕ) (hj : j ≤ m) : |a j| ≤ R := by
    unfold R
    exact Finset.single_le_sum (fun i _ => abs_nonneg (a i))
      (Finset.mem_range.mpr (by omega))
  have hR0 : 0 ≤ R := by
    unfold R
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨N, hN⟩ :=
    exists_large_multiple hL (|S| + R + |H.left| + |H.right| + L + 1)
  have hblock (j : ℕ) (hj : j ∈ Finset.range m) :
      periodizedIncrement H L (a j) (a (j + 1)) S =
        ∑ r ∈ translateBlock N,
          stepIncrement H (a j) (a (j + 1)) (S + (r : ℝ) * L) := by
    have hj₀ := Finset.mem_range.mp hj
    have hj₁ := hR j (by omega)
    have hj₂ := hR (j + 1) (by omega)
    apply periodizedIncrement_eq_block H hL
    · have hm : max (a j) (a (j + 1)) ≤ R :=
        max_le (le_trans (le_abs_self _) hj₁) (le_trans (le_abs_self _) hj₂)
      linarith [le_abs_self S, neg_abs_le H.left, abs_nonneg H.right]
    · have hm : -R ≤ min (a j) (a (j + 1)) := by
        apply le_min <;> linarith [neg_abs_le (a j), neg_abs_le (a (j + 1))]
      linarith [neg_abs_le S, le_abs_self H.right, abs_nonneg H.left]
  calc
    (∑ j ∈ Finset.range m, periodizedIncrement H L (a j) (a (j + 1)) S) =
        ∑ j ∈ Finset.range m, ∑ r ∈ translateBlock N,
          stepIncrement H (a j) (a (j + 1)) (S + (r : ℝ) * L) :=
      Finset.sum_congr rfl hblock
    _ = ∑ r ∈ translateBlock N, ∑ j ∈ Finset.range m,
        stepIncrement H (a j) (a (j + 1)) (S + (r : ℝ) * L) :=
      Finset.sum_comm
    _ = ∑ r ∈ translateBlock N, stepIncrement H 0 L (S + (r : ℝ) * L) := by
      apply Finset.sum_congr rfl
      intro r _
      simpa only [stepIncrement, ha₀, ham] using
        sum_consecutive_differences (fun j => H.value (S + (r : ℝ) * L + a j)) m
    _ = periodizedIncrement H L 0 L S := by
      symm
      apply periodizedIncrement_eq_block H hL
      · rw [max_eq_right hL.le]
        linarith [le_abs_self S, neg_abs_le H.left, abs_nonneg H.right]
      · rw [min_eq_left hL.le]
        linarith [neg_abs_le S, le_abs_self H.right, abs_nonneg H.left]
    _ = 1 := periodizedIncrement_period H hL S

/-- Integrating a step difference across its two constant tails gives
the difference of its shifts. -/
theorem intervalIntegral_stepIncrement (H : StepProfile) {A B a b : ℝ}
    (hl : A + max a b ≤ H.left) (hr : H.right ≤ B + min a b) :
    (∫ x in A..B, stepIncrement H a b x) = b - a := by
  have hI (p q : ℝ) : IntervalIntegrable H.value volume p q :=
    H.smooth.continuous.intervalIntegrable _ _
  have hleft : (∫ x in A + a..A + b, H.value x) = 0 := by
    calc
      (∫ x in A + a..A + b, H.value x) =
          ∫ _x in A + a..A + b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        change min (A + a) (A + b) ≤ x ∧ x ≤ max (A + a) (A + b) at hx
        apply H.zero
        exact hx.2.trans (max_le (by linarith [le_max_left a b])
          (by linarith [le_max_right a b]))
      _ = 0 := by simp
  have hright : (∫ x in B + a..B + b, H.value x) = b - a := by
    calc
      (∫ x in B + a..B + b, H.value x) =
          ∫ _x in B + a..B + b, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        change min (B + a) (B + b) ≤ x ∧ x ≤ max (B + a) (B + b) at hx
        apply H.one
        exact (le_min (by linarith [min_le_left a b])
          (by linarith [min_le_right a b])).trans hx.1
      _ = b - a := by simp [intervalIntegral.integral_const]
  calc
    (∫ x in A..B, stepIncrement H a b x) =
        (∫ x in A..B, H.value (x + b)) - ∫ x in A..B, H.value (x + a) :=
      intervalIntegral.integral_sub
        ((H.smooth.continuous.comp (by fun_prop)).intervalIntegrable _ _)
        ((H.smooth.continuous.comp (by fun_prop)).intervalIntegrable _ _)
    _ = (∫ x in A + b..B + b, H.value x) - ∫ x in A + a..B + a, H.value x := by
      rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
    _ = (∫ x in B + a..B + b, H.value x) - ∫ x in A + a..A + b, H.value x :=
      intervalIntegral.integral_interval_sub_interval_comm'
        (hI _ _) (hI _ _) (hI _ _)
    _ = b - a := by rw [hright, hleft, sub_zero]

/-- A periodized passage increment integrates to the difference of the
two longitudinal positions. -/
theorem integral_periodizedIncrement (H : StepProfile) {L : ℝ}
    (hL : 0 < L) (a b : ℝ) :
    (∫ S in 0..L, periodizedIncrement H L a b S) = b - a := by
  obtain ⟨N, hN⟩ :=
    exists_large_multiple hL (|a| + |b| + |H.left| + |H.right| + 2 * L + 1)
  have hm : max a b ≤ |a| + |b| :=
    max_le (by linarith [le_abs_self a, abs_nonneg b])
      (by linarith [le_abs_self b, abs_nonneg a])
  have hn : -(|a| + |b|) ≤ min a b :=
    le_min (by linarith [neg_abs_le a, abs_nonneg b])
      (by linarith [neg_abs_le b, abs_nonneg a])
  have hlocal : Set.EqOn (periodizedIncrement H L a b)
      (fun S => ∑ r ∈ translateBlock N, stepIncrement H a b (S + (r : ℝ) * L))
      (uIcc 0 L) := by
    intro S hS
    rw [uIcc_of_le hL.le] at hS
    exact periodizedIncrement_eq_block H hL
      (by linarith [hS.2, neg_abs_le H.left, abs_nonneg H.right])
      (by linarith [hS.1, le_abs_self H.right, abs_nonneg H.left])
  let F := stepIncrement H a b
  have hF : Continuous F := continuous_stepIncrement H a b
  let g : ℕ → ℝ := fun k => ((k : ℝ) - (N : ℝ)) * L
  have hshift (k : ℕ) :
      (∫ S in 0..L, F (S + (((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * L)) =
        ∫ S in g k..g (k + 1), F S := by
    rw [intervalIntegral.integral_comp_add_right]
    push_cast
    have h : L + ((k : ℝ) - (N : ℝ)) * L = g (k + 1) := by
      unfold g
      push_cast
      ring
    rw [zero_add, h]
  calc
    (∫ S in 0..L, periodizedIncrement H L a b S) =
        ∫ S in 0..L, ∑ r ∈ translateBlock N, F (S + (r : ℝ) * L) :=
      intervalIntegral.integral_congr hlocal
    _ = ∑ r ∈ translateBlock N, ∫ S in 0..L, F (S + (r : ℝ) * L) :=
      intervalIntegral.integral_finsetSum (fun r _ =>
        (hF.comp (by fun_prop)).intervalIntegrable _ _)
    _ = ∑ k ∈ Finset.range (2 * N),
        ∫ S in 0..L, F (S + (((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * L) :=
      sum_translateBlock N _
    _ = ∑ k ∈ Finset.range (2 * N), ∫ S in g k..g (k + 1), F S := by
      apply Finset.sum_congr rfl
      intro k _
      exact hshift k
    _ = ∫ S in g 0..g (2 * N), F S :=
      intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ => hF.intervalIntegrable _ _)
    _ = b - a := by
      apply intervalIntegral_stepIncrement H
      · unfold g
        push_cast
        linarith [neg_abs_le H.left, abs_nonneg H.right]
      · unfold g
        push_cast
        linarith [le_abs_self H.right, abs_nonneg H.left]

end HearingTetrahedra.Wave.OrbitCover
