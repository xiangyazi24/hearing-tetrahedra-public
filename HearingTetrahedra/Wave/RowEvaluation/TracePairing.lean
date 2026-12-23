import HearingTetrahedra.Wave.RowEvaluation.ChainPairing

/-!
# The trace of a chain from the asymptotics of its split chains

The split chains are known at large frequencies as products of the transform of a law of the
total delay and a superposition of oscillations. The dual frequency shifts the frequency. Since
the split chains decay rapidly in the dual frequency, large shifts do not contribute, and the
trace is the superposition weighted by the law.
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

variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
  [SecondCountableTopology U] (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
  [SFinite μ]

/-- The trace of a chain with a joint law of one delay and the total delay, from the
asymptotics of the split chains at large frequencies. -/
theorem rapidDecay_chainTrace_split {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {κ : Fin (m + 1) → ℝ → ℂ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j)) (hκc : ∀ j, HasCompactSupport (κ j))
    (p : Fin (m + 1)) {Y : (Fin (m + 1) → Point) → ℂ} (hY : Measurable Y) {R D : ℝ}
    (hD : 0 ≤ D) (hb : ∀ x, ‖Y x‖ ≤ D) (h0 : ∀ x ∉ positionBox m R, Y x = 0)
    {ℓ : U → ℝ} {A : U → ℂ} (hℓ : Continuous ℓ) (hA : Continuous A) (hAc : HasCompactSupport A)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ)
    (hmain : ∀ N : ℕ, ∃ C l₀ : ℝ, 0 ≤ C ∧ ∀ τ l : ℝ, l₀ ≤ l →
      ‖splitForm F g κ p Y τ l - timeTransform γ τ * ∫ u, wave l (ℓ u) * A u ∂μ‖ ≤
        C * (1 + τ ^ 2)⁻¹ / l ^ N) :
    RapidDecay fun k =>
      chainTrace F (fun z => Y z.1 * (g (z.2 p, ∑ j, z.2 j) * ∏ j, κ j (z.2 j))) k -
        1 / (2 * Real.pi) * ∫ u, wave k (ℓ u) * (γ (ℓ u) * A u) ∂μ := by
  have hAi : Integrable A μ := hA.integrable_of_hasCompactSupport hAc
  let G : ℝ → ℂ := fun l => ∫ u, wave l (ℓ u) * A u ∂μ
  let a := ∫ u, ‖A u‖ ∂μ
  have ha : 0 ≤ a := integral_nonneg fun u => norm_nonneg _
  have hGb (l : ℝ) : ‖G l‖ ≤ a := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, norm_wave, one_mul, a]
  have hwc : Continuous fun z : ℝ × U => wave z.1 (ℓ z.2) := by
    unfold wave
    fun_prop
  have hGc : Continuous G := by
    refine continuous_of_dominated (fun l => ?_) (fun l => ae_of_all _ fun u => ?_) hAi.norm
      (ae_of_all _ fun u => ?_)
    · exact ((hwc.comp (by fun_prop : Continuous fun u : U => (l, u))).mul hA).aestronglyMeasurable
    · rw [norm_mul, norm_wave, one_mul]
    · exact (hwc.comp (by fun_prop : Continuous fun l : ℝ => (l, u))).mul continuous_const
  have hzero : RapidDecay fun k => 1 / (2 * Real.pi) * (∫ τ, timeTransform γ τ * G (k + τ)) -
      ∫ u, wave k (ℓ u) * (γ (ℓ u) * A u) ∂μ :=
    rapidDecay_totalDelay μ hℓ hA hAc hγ hγc hGc.aestronglyMeasurable (C := a) (M := 0)
      (fun l => by simpa using hGb l) fun N => ⟨0, by simp [G]⟩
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
  have hi2 (k : ℝ) : Integrable fun τ => timeTransform γ τ * G (k + τ) := by
    obtain ⟨B, hB, h⟩ := hT 1
    refine ((integrable_inv_one_add_sq.const_mul B).mul_const a).mono'
      (hTc.mul (hGc.comp (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    rw [norm_mul]
    exact mul_le_mul (by simpa using h τ) (hGb _) (norm_nonneg _) (by positivity)
  intro N
  obtain ⟨C, l₀, hC, hlarge⟩ := hmain N
  let M := 3 * (m + 1)
  obtain ⟨C₁, hC₁, hall⟩ := exists_splitForm_bound hF hg hc hκ hκc p hD hb h0 (M + 1 + N)
  obtain ⟨B, hB, hTb⟩ := hT (M + 1 + N)
  obtain ⟨Z, hZ⟩ := hzero N
  let C' := C₁ + B * a
  have hC' : 0 ≤ C' := by positivity
  let c := C * 2 ^ N + C' * 9 ^ M * 2 ^ N
  let π₁ : ℂ := 1 / (2 * Real.pi)
  refine ⟨‖π₁ ^ 2‖ * (c * ∫ τ : ℝ, (1 + τ ^ 2)⁻¹) + ‖π₁‖ * Z, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * l₀), hZ] with k hk hk0 hZk
  have hpt (τ : ℝ) : ‖splitForm F g κ p Y τ (k + τ) - timeTransform γ τ * G (k + τ)‖ ≤
      c / k ^ N * (1 + τ ^ 2)⁻¹ := by
    refine shifted_bound hC hC' hk hk0 (fun h => hlarge τ (k + τ) h) ?_
    have h1 : 1 ≤ (1 + (k + τ) ^ 2) ^ M := one_le_pow₀ (by nlinarith [sq_nonneg (k + τ)])
    calc _ ≤ ‖splitForm F g κ p Y τ (k + τ)‖ + ‖timeTransform γ τ‖ * ‖G (k + τ)‖ := by
          rw [← norm_mul]
          exact norm_sub_le _ _
      _ ≤ C₁ * ((1 + τ ^ 2) ^ (M + 1 + N))⁻¹ * (1 + (k + τ) ^ 2) ^ M +
          B * ((1 + τ ^ 2) ^ (M + 1 + N))⁻¹ * a * (1 + (k + τ) ^ 2) ^ M := by
          refine add_le_add (hall τ _) ((mul_le_mul (hTb τ) (hGb _) (norm_nonneg _)
            (by positivity)).trans ?_)
          exact le_mul_of_one_le_right (by positivity) h1
      _ = _ := by simp only [C']; ring
  have hsplit := chainTrace_split hF hg hc hκ hκc p hY hD hb h0 k
  have hdec : (chainTrace F (fun z => Y z.1 * (g (z.2 p, ∑ j, z.2 j) * ∏ j, κ j (z.2 j))) k -
      1 / (2 * Real.pi) * ∫ u, wave k (ℓ u) * (γ (ℓ u) * A u) ∂μ) =
        π₁ ^ 2 * (∫ τ, (splitForm F g κ p Y τ (k + τ) - timeTransform γ τ * G (k + τ))) +
          π₁ * (1 / (2 * Real.pi) * (∫ τ, timeTransform γ τ * G (k + τ)) -
            ∫ u, wave k (ℓ u) * (γ (ℓ u) * A u) ∂μ) := by
    rw [hsplit, integral_sub (hi1 k) (hi2 k)]
    simp only [π₁]
    ring
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_div, mul_div_assoc, mul_div_assoc ‖π₁‖]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hZk (norm_nonneg _))
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
    (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_const_mul]
  ring

end HearingTetrahedra.Wave.RowEvaluation
