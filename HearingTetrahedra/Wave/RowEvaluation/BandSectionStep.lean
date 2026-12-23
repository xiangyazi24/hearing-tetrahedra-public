import HearingTetrahedra.Wave.RowEvaluation.BandStripAverage
import HearingTetrahedra.Wave.RowEvaluation.EndReadingStatements

/-!
# The step of an end section, summed over the periods

A section weighs a pair of consecutive marks with the increment of its step. Among the translates
by the period only the one near the section contributes.
-/

noncomputable section

open Filter Function Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology ContDiff

namespace HearingTetrahedra.Wave.RowEvaluation

variable {L T c A B A₀ B₀ width : ℝ} {H : StepProfile}

/-- A translate far from the step does not contribute. -/
theorem stepIncrement_eq_zero_of_far (hl : T - c ≤ H.left) (hr : H.right ≤ T + c)
    (hA : |A - A₀| ≤ c) (hB : |B - B₀| ≤ c) (h0 : 0 ≤ B₀ - A₀) (h1 : B₀ - A₀ ≤ c) {x : ℝ}
    (hx : 4 * c ≤ |A₀ + x - T|) : stepIncrement H A B x = 0 := by
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  rw [stepIncrement]
  rcases le_abs.mp hx with h | h
  · rw [H.one _ (by linarith), H.one _ (by linarith), sub_self]
  · rw [H.zero _ (by linarith), H.zero _ (by linarith), sub_self]

/-- Far from all translates of the step the sum over the periods vanishes. -/
theorem periodizedIncrement_eq_zero_of_far (hl : T - c ≤ H.left) (hr : H.right ≤ T + c)
    (hA : |A - A₀| ≤ c) (hB : |B - B₀| ≤ c) (h0 : 0 ≤ B₀ - A₀) (h1 : B₀ - A₀ ≤ c)
    (hx : ∀ r : ℤ, 4 * c ≤ |A₀ + r * L - T|) : periodizedIncrement H L A B 0 = 0 := by
  have h (r : ℤ) : stepIncrement H A B (0 + (r : ℝ) * L) = 0 := by
    rw [zero_add]
    exact stepIncrement_eq_zero_of_far hl hr hA hB h0 h1 (hx r)
  simp only [periodizedIncrement, h, tsum_zero]

/-- Near one translate of the step only this translate contributes. -/
theorem periodizedIncrement_eq_of_near (hL : 0 < L) (hl : T - c ≤ H.left) (hr : H.right ≤ T + c)
    (hA : |A - A₀| ≤ c) (hB : |B - B₀| ≤ c) (h0 : 0 ≤ B₀ - A₀) (h1 : B₀ - A₀ ≤ c) {ρ : ℝ}
    (hρ : ρ + 4 * c ≤ L) {k : ℤ} (hk : |A₀ - T - k * L| ≤ ρ) :
    periodizedIncrement H L A B 0 = H.value (B - k * L) - H.value (A - k * L) := by
  have h (r : ℤ) (hr' : r ≠ -k) : stepIncrement H A B (0 + (r : ℝ) * L) = 0 := by
    rw [zero_add]
    refine stepIncrement_eq_zero_of_far hl hr hA hB h0 h1 ?_
    have h2 : (1 : ℝ) ≤ |((r + k : ℤ) : ℝ)| := by
      have h3 : 1 ≤ |r + k| := Int.one_le_abs (by omega)
      exact_mod_cast h3
    have h3 : L ≤ |((r + k : ℤ) : ℝ) * L| := by
      rw [abs_mul, abs_of_pos hL]
      nlinarith
    have h4 : ((r + k : ℤ) : ℝ) * L = (A₀ + r * L - T) - (A₀ - T - k * L) := by
      push_cast
      ring
    rw [h4] at h3
    linarith [abs_sub (A₀ + r * L - T) (A₀ - T - k * L)]
  rw [periodizedIncrement, tsum_eq_single (-k) h, stepIncrement]
  congr 2 <;> (push_cast; ring)

/-- The increments over a whole period add up to one. -/
theorem sum_periodizedIncrement_cycle {m : ℕ} (H : StepProfile) (hL : 0 < L)
    (a : Fin (m + 1) → ℝ) :
    ∑ j : Fin (m + 1), periodizedIncrement H L (a j)
      (if j = Fin.last m then a 0 + L else a (j + 1)) 0 = 1 := by
  let b : ℕ → ℝ := fun j => if h : j < m + 1 then a ⟨j, h⟩ - a 0 else L
  have h1 := sum_periodizedIncrement H hL (a 0) (m + 1) b (by simp [b]) (by simp [b])
  rw [← h1, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← periodizedIncrement_add H L (b j) (b (j + 1)) (a 0)]
  have h2 : b j + a 0 = a j := by
    simp only [b, dif_pos j.isLt, sub_add_cancel]
  rw [h2]
  congr 1
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · rw [if_neg (Fin.castSucc_lt_last i).ne, Fin.coeSucc_eq_succ]
    have h3 : (i : ℕ) + 1 < m + 1 := by omega
    simp only [b, Fin.val_castSucc, dif_pos h3]
    rw [sub_add_cancel]
    rfl
  · rw [if_pos rfl]
    simp only [b, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
    ring

/-- The step of a section as a step at the time `T`. -/
def SectionProfile.stepAt (P : SectionProfile) (hs : ContDiff ℝ ∞ P.step) {ℓ : ℝ}
    (h0 : ∀ s ≤ -ℓ, P.step s = 0) (h1 : ∀ s, ℓ ≤ s → P.step s = 1) (T : ℝ) : StepProfile where
  value x := P.step (x - T)
  left := T - ℓ
  right := T + ℓ
  smooth := hs.comp (contDiff_id.sub contDiff_const)
  zero x hx := h0 _ (by linarith)
  one x hx := h1 _ (by linarith)

end HearingTetrahedra.Wave.RowEvaluation
