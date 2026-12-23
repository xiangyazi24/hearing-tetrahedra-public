import HearingTetrahedra.Wave.RowEvaluation.ChainPairing
import HearingTetrahedra.Wave.RowEvaluation.EndLink

/-!
# The trace of a chain from the value of its split chains

The split chains are products of the transform of the law of the total delay and a function `Φ`
of the frequency, up to rapid decay. The function `Φ` is arbitrary, with polynomial growth. Then
the trace is the value that the law reads from `Φ`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ}

private theorem shifted_bound {C C' l₀ : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') {M N : ℕ}
    {k τ e : ℝ} (hk : 1 ≤ k) (hk0 : 2 * l₀ ≤ k)
    (h1 : l₀ ≤ k + τ → e ≤ C * (1 + τ ^ 2)⁻¹ / (k + τ) ^ N)
    (h2 : e ≤ C' * ((1 + τ ^ 2) ^ (M + 1 + N))⁻¹ * (1 + (k + τ) ^ 2) ^ M) :
    e ≤ (C * 2 ^ N + C' * 9 ^ M * 2 ^ N) / k ^ N * (1 + τ ^ 2)⁻¹ := by
  have hk1 : 0 < k := one_pos.trans_le hk
  have ht : 0 < 1 + τ ^ 2 := by positivity
  have hτ1 := neg_abs_le τ
  have hτ2 := le_abs_self τ
  by_cases h : |τ| ≤ k / 2
  · have h3 : k / 2 ≤ k + τ := by linarith
    have h4 : C * (1 + τ ^ 2)⁻¹ / (k + τ) ^ N ≤ C * (1 + τ ^ 2)⁻¹ / (k / 2) ^ N := by gcongr
    refine ((h1 (by linarith)).trans h4).trans ?_
    calc _ = C * 2 ^ N / k ^ N * (1 + τ ^ 2)⁻¹ := by
          rw [div_pow]
          field_simp
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · have h3 : k < 2 * |τ| := by linarith [not_le.mp h]
    have h4 : 1 + (k + τ) ^ 2 ≤ 9 * (1 + τ ^ 2) := by
      have h5 : |k + τ| ≤ 3 * |τ| := by
        have := abs_add_le k τ
        rw [abs_of_pos hk1] at this
        linarith
      have h6 : (k + τ) ^ 2 ≤ (3 * |τ|) ^ 2 := by
        rw [← sq_abs (k + τ)]
        gcongr
      nlinarith [sq_abs τ]
    have h5 : k ^ N ≤ 2 ^ N * (1 + τ ^ 2) ^ N := by
      rw [← mul_pow]
      gcongr
      nlinarith [sq_abs τ, sq_nonneg (|τ| - 1)]
    have h6 : ((1 + τ ^ 2) ^ N)⁻¹ ≤ 2 ^ N / k ^ N := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact h5
    refine h2.trans ?_
    calc _ ≤ C' * ((1 + τ ^ 2) ^ (M + 1 + N))⁻¹ * (9 * (1 + τ ^ 2)) ^ M := by gcongr
      _ = C' * 9 ^ M * (1 + τ ^ 2)⁻¹ * ((1 + τ ^ 2) ^ N)⁻¹ := by
          rw [pow_add, pow_add, mul_pow, pow_one]
          field_simp
      _ ≤ C' * 9 ^ M * (1 + τ ^ 2)⁻¹ * (2 ^ N / k ^ N) := by gcongr
      _ = C' * 9 ^ M * 2 ^ N / k ^ N * (1 + τ ^ 2)⁻¹ := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

/-- **The trace from the value of the split chains.** -/
theorem rapidDecay_chainTrace_value {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {κ : Fin (m + 1) → ℝ → ℂ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j)) (hκc : ∀ j, HasCompactSupport (κ j))
    (p : Fin (m + 1)) {Y : (Fin (m + 1) → Point) → ℂ} (hY : Measurable Y) {R D : ℝ}
    (hD : 0 ≤ D) (hb : ∀ x, ‖Y x‖ ≤ D) (h0 : ∀ x ∉ positionBox m R, Y x = 0)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ) {Φ : ℝ → ℂ}
    (hΦ : Measurable Φ) {a : ℝ} {n : ℕ} (hΦb : ∀ l, ‖Φ l‖ ≤ a * (1 + l ^ 2) ^ n)
    (hmain : ∀ N : ℕ, ∃ C l₀ : ℝ, 0 ≤ C ∧ ∀ τ l : ℝ, l₀ ≤ l →
      ‖splitForm F g κ p Y τ l - timeTransform γ τ * Φ l‖ ≤ C * (1 + τ ^ 2)⁻¹ / l ^ N) :
    RapidDecay fun k =>
      chainTrace F (fun z => Y z.1 * (g (z.2 p, ∑ j, z.2 j) * ∏ j, κ j (z.2 j))) k -
        delayReading γ Φ k := by
  have ha : 0 ≤ a := by simpa using (norm_nonneg _).trans (hΦb 0)
  have hTc := continuous_timeTransform hγ.continuous hγc
  have hT (P : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ, ‖timeTransform γ τ‖ ≤ B * ((1 + τ ^ 2) ^ P)⁻¹ := by
    obtain ⟨B, hB, h⟩ := exists_timeTransform_decay hγ hγc (2 * P)
    refine ⟨B, hB, fun τ => (h τ).trans ?_⟩
    rw [div_eq_mul_inv, pow_mul]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hB
    gcongr
    nlinarith [sq_abs τ, abs_nonneg τ]
  have hi1 (k : ℝ) : Integrable fun τ => splitForm F g κ p Y τ (k + τ) :=
    (integrable_split_terms hF hg hc hκ hκc p hY hD hb h0 k).integral_prod_left
  have hi2 (k : ℝ) : Integrable fun τ => timeTransform γ τ * Φ (k + τ) := by
    obtain ⟨B, hB, h⟩ := hT (n + 1)
    refine (integrable_inv_one_add_sq.const_mul (B * (a * (2 * (1 + k ^ 2)) ^ n))).mono'
      (hTc.measurable.mul (hΦ.comp (measurable_const_add k))).aestronglyMeasurable
        (ae_of_all _ fun τ => ?_)
    have h1 : 1 + (k + τ) ^ 2 ≤ 2 * (1 + k ^ 2) * (1 + τ ^ 2) := by
      nlinarith [sq_nonneg (k - τ), sq_nonneg (k * τ)]
    rw [norm_mul]
    calc _ ≤ B * ((1 + τ ^ 2) ^ (n + 1))⁻¹ * (a * (2 * (1 + k ^ 2) * (1 + τ ^ 2)) ^ n) :=
          mul_le_mul (h τ) ((hΦb _).trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [mul_pow _ (1 + τ ^ 2), pow_succ]
          field_simp
  intro N
  obtain ⟨C, l₀, hC, hlarge⟩ := hmain N
  let M := 3 * (m + 1) + n
  obtain ⟨C₁, hC₁, hall⟩ := exists_splitForm_bound hF hg hc hκ hκc p hD hb h0 (M + 1 + N)
  obtain ⟨B, hB, hTb⟩ := hT (M + 1 + N)
  let C' := C₁ + B * a
  have hC' : 0 ≤ C' := by positivity
  let c := C * 2 ^ N + C' * 9 ^ M * 2 ^ N
  let π₁ : ℂ := 1 / (2 * Real.pi)
  refine ⟨‖π₁ ^ 2‖ * (c * ∫ τ : ℝ, (1 + τ ^ 2)⁻¹), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * l₀)] with k hk hk0
  have hpt (τ : ℝ) : ‖splitForm F g κ p Y τ (k + τ) - timeTransform γ τ * Φ (k + τ)‖ ≤
      c / k ^ N * (1 + τ ^ 2)⁻¹ := by
    refine shifted_bound hC hC' hk hk0 (fun h => hlarge τ (k + τ) h) ?_
    have h1 : 1 ≤ 1 + (k + τ) ^ 2 := by nlinarith [sq_nonneg (k + τ)]
    have h2 : (1 + (k + τ) ^ 2) ^ (3 * (m + 1)) ≤ (1 + (k + τ) ^ 2) ^ M :=
      pow_le_pow_right₀ h1 (Nat.le_add_right _ _)
    have h3 : (1 + (k + τ) ^ 2) ^ n ≤ (1 + (k + τ) ^ 2) ^ M :=
      pow_le_pow_right₀ h1 (Nat.le_add_left _ _)
    calc _ ≤ ‖splitForm F g κ p Y τ (k + τ)‖ + ‖timeTransform γ τ‖ * ‖Φ (k + τ)‖ := by
          rw [← norm_mul]
          exact norm_sub_le _ _
      _ ≤ C₁ * ((1 + τ ^ 2) ^ (M + 1 + N))⁻¹ * (1 + (k + τ) ^ 2) ^ M +
          B * ((1 + τ ^ 2) ^ (M + 1 + N))⁻¹ * (a * (1 + (k + τ) ^ 2) ^ M) := by
          refine add_le_add ((hall τ _).trans (by gcongr)) (mul_le_mul (hTb τ)
            ((hΦb _).trans (by gcongr)) (norm_nonneg _) (by positivity))
      _ = _ := by simp only [C']; ring
  have hsplit := chainTrace_split hF hg hc hκ hκc p hY hD hb h0 k
  have hdec : (chainTrace F (fun z => Y z.1 * (g (z.2 p, ∑ j, z.2 j) * ∏ j, κ j (z.2 j))) k -
      delayReading γ Φ k) =
        π₁ ^ 2 * (∫ τ, (splitForm F g κ p Y τ (k + τ) - timeTransform γ τ * Φ (k + τ))) := by
    rw [hsplit, integral_sub (hi1 k) (hi2 k), delayReading]
    simp only [π₁]
    ring
  rw [hdec, norm_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
    (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_const_mul]
  ring

/-- The value that a law reads from a superposition of oscillations. -/
theorem delayReading_wave {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ) (b : ℂ)
    (t k : ℝ) : delayReading γ (fun l => b * wave l t) k =
      1 / (2 * Real.pi) * (b * (γ t * wave k t)) := by
  have h1 (τ : ℝ) : timeTransform γ τ * (b * wave (k + τ) t) =
      b * wave k t * (timeTransform γ τ * wave τ t) := by
    have h3 : wave (k + τ) t = wave k t * wave τ t := by
      simp only [wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
      ring_nf
    rw [h3]
    ring
  have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [delayReading]
  simp only [h1]
  rw [integral_const_mul, integral_timeTransform hγ hγc]
  field_simp

end HearingTetrahedra.Wave.RowEvaluation
