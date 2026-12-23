import HearingTetrahedra.Wave.RowEvaluation.LawFourier

/-!
# The trace of a chain with a joint law of the delays

The trace of a chain is written as an integral of chains with separate functions of the
frequencies. If those chains are, up to rapid decay in the frequency and in the dual frequency,
products of the transform of a law `γ` of the total delay and a superposition of oscillations
with lengths `ℓ`, the trace is the superposition in which every oscillation is multiplied by the
value of `γ` at its length.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ}

/-- The chain with the split law at the dual frequency `τ`, at the frequency `l`. -/
def splitForm (F : Fin (m + 1) → GapModes) (g : ℝ × ℝ → ℂ) (κ : Fin (m + 1) → ℝ → ℂ)
    (p : Fin (m + 1)) (Y : (Fin (m + 1) → Point) → ℂ) (τ l : ℝ) : ℂ :=
  chainForm F (fun j => timeTest (splitLaw g κ p τ j) l) Y

private theorem shift_le (k τ : ℝ) : 1 + (k + τ) ^ 2 ≤ 2 * (1 + k ^ 2) * (1 + τ ^ 2) := by
  nlinarith [sq_nonneg (k - τ), sq_nonneg (k * τ)]

private theorem prod_split (A c : ℝ) (p : Fin (m + 1)) :
    ∏ j, (A * if j = p then c else 1) = A ^ (m + 1) * c := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite_eq' Finset.univ p, if_pos (Finset.mem_univ p)]

/-- The split chains decay rapidly in the dual frequency, with polynomial growth. -/
theorem exists_splitForm_bound {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {κ : Fin (m + 1) → ℝ → ℂ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j)) (hκc : ∀ j, HasCompactSupport (κ j))
    (p : Fin (m + 1)) {Y : (Fin (m + 1) → Point) → ℂ} {R D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ x, ‖Y x‖ ≤ D) (h0 : ∀ x ∉ positionBox m R, Y x = 0) (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ l : ℝ, ‖splitForm F g κ p Y τ l‖ ≤
      C * ((1 + τ ^ 2) ^ P)⁻¹ * (1 + l ^ 2) ^ (3 * (m + 1)) := by
  obtain ⟨A, hA, h⟩ := exists_splitLaw_bound hg hc hκ hκc p P
  have hI := chainMass_nonneg F R
  refine ⟨A ^ (m + 1) * D * 8 ^ (m + 1) * chainMass F R, by positivity, fun τ l => ?_⟩
  have h1 := norm_chainForm_le hF (A := fun j => A * if j = p then ((1 + τ ^ 2) ^ (3 + P))⁻¹ else 1)
    (fun j => by split_ifs <;> positivity) (fun j q => h τ l q j) hD hb h0
  rw [prod_split] at h1
  refine h1.trans ?_
  have h2 : ((1 + τ ^ 2) ^ (3 + P))⁻¹ ≤ ((1 + τ ^ 2) ^ P)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by nlinarith [sq_nonneg τ]) (by omega))
  calc _ ≤ A ^ (m + 1) * ((1 + τ ^ 2) ^ P)⁻¹ * D * (8 * (1 + l ^ 2) ^ 3) ^ (m + 1) *
        chainMass F R := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

instance (F : Fin (m + 1) → GapModes) : SigmaFinite (chainMeasure F) :=
  inferInstanceAs (SigmaFinite (Measure.pi fun j => (F j).measure))

private theorem split_weight_le {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (k τ : ℝ) :
    A ^ (m + 1) * ((1 + τ ^ 2) ^ (3 + 3 * (m + 1)))⁻¹ * D *
      (8 * (1 + (k + τ) ^ 2) ^ 3) ^ (m + 1) ≤
        A ^ (m + 1) * D * 8 ^ (m + 1) * (2 * (1 + k ^ 2)) ^ (3 * (m + 1)) * (1 + τ ^ 2)⁻¹ := by
  have h2 : (8 * (1 + (k + τ) ^ 2) ^ 3) ^ (m + 1) ≤
      8 ^ (m + 1) * ((2 * (1 + k ^ 2)) ^ (3 * (m + 1)) * (1 + τ ^ 2) ^ (3 * (m + 1))) := by
    rw [mul_pow, ← pow_mul, ← mul_pow]
    gcongr
    exact shift_le k τ
  have h3 : ((1 + τ ^ 2) ^ (3 + 3 * (m + 1)))⁻¹ * (1 + τ ^ 2) ^ (3 * (m + 1)) ≤
      (1 + τ ^ 2)⁻¹ := by
    have h4 : (1 + τ ^ 2) ^ (3 * (m + 1)) ≠ 0 := by positivity
    rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ h4, mul_one]
    exact inv_anti₀ (by positivity) (le_self_pow₀ (by nlinarith [sq_nonneg τ]) (by norm_num))
  generalize 3 * (m + 1) = P at *
  calc _ ≤ A ^ (m + 1) * ((1 + τ ^ 2) ^ (3 + P))⁻¹ * D *
        (8 ^ (m + 1) * ((2 * (1 + k ^ 2)) ^ P * (1 + τ ^ 2) ^ P)) := by gcongr
    _ = A ^ (m + 1) * D * 8 ^ (m + 1) * (2 * (1 + k ^ 2)) ^ P *
        (((1 + τ ^ 2) ^ (3 + P))⁻¹ * (1 + τ ^ 2) ^ P) := by ring
    _ ≤ _ := by gcongr

private theorem measurable_split_terms (F : Fin (m + 1) → GapModes)
    {g : ℝ × ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    {κ : Fin (m + 1) → ℝ → ℂ} (hκ : ∀ j, Continuous (κ j)) (hκc : ∀ j, HasCompactSupport (κ j))
    (p : Fin (m + 1)) {Y : (Fin (m + 1) → Point) → ℂ} (hY : Measurable Y) (k : ℝ) :
    Measurable fun z : ℝ × (Fin (m + 1) → ModeIndex) =>
      (∏ j, timeTest (splitLaw g κ p z.1 j) (k + z.1) ((F j).frequency (z.2 j))) *
        chainCoef F Y z.2 := by
  have h1 (j : Fin (m + 1)) : Measurable fun z : ℝ × (Fin (m + 1) → ModeIndex) =>
      timeTest (splitLaw g κ p z.1 j) (k + z.1) ((F j).frequency (z.2 j)) := by
    have h2 : Measurable fun z : ℝ × (Fin (m + 1) → ModeIndex) =>
        (z.1, k + z.1, (F j).frequency (z.2 j)) :=
      measurable_fst.prodMk ((measurable_const.add measurable_fst).prodMk
        ((F j).measurable_frequency.comp ((measurable_pi_apply j).comp measurable_snd)))
    have h3 (T : ℝ × ℝ × ℝ → ℂ) (hT : Measurable T) :
        Measurable fun z : ℝ × (Fin (m + 1) → ModeIndex) =>
          T (z.1, k + z.1, (F j).frequency (z.2 j)) := hT.comp h2
    have h4 : Measurable fun z : ℝ × ℝ × ℝ => timeTest (splitLaw g κ p z.1 j) z.2.1 z.2.2 :=
      (continuous_splitTest hg hc hκ hκc p j).measurable
    exact h3 (fun z => timeTest (splitLaw g κ p z.1 j) z.2.1 z.2.2) h4
  exact (Finset.measurable_fun_prod _ fun j _ => h1 j).mul
    ((stronglyMeasurable_chainCoef F hY).measurable.comp measurable_snd)

/-- The terms of the split chains are jointly integrable in the dual frequency and the modes. -/
theorem integrable_split_terms {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {κ : Fin (m + 1) → ℝ → ℂ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j)) (hκc : ∀ j, HasCompactSupport (κ j))
    (p : Fin (m + 1)) {Y : (Fin (m + 1) → Point) → ℂ} (hY : Measurable Y) {R D : ℝ}
    (hD : 0 ≤ D) (hb : ∀ x, ‖Y x‖ ≤ D) (h0 : ∀ x ∉ positionBox m R, Y x = 0) (k : ℝ) :
    Integrable (fun z : ℝ × (Fin (m + 1) → ModeIndex) =>
      (∏ j, timeTest (splitLaw g κ p z.1 j) (k + z.1) ((F j).frequency (z.2 j))) *
        chainCoef F Y z.2) ((volume : Measure ℝ).prod (chainMeasure F)) := by
  obtain ⟨A, hA, h⟩ := exists_splitLaw_bound hg hc hκ hκc p (3 * (m + 1))
  have hdom := (integrable_inv_one_add_sq.const_mul (A ^ (m + 1) * D * 8 ^ (m + 1) *
    (2 * (1 + k ^ 2)) ^ (3 * (m + 1)))).mul_prod (integrable_chainMass hF R)
  refine hdom.mono' (measurable_split_terms F hg.continuous hc (fun j => (hκ j).continuous) hκc p hY
      k).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h1 := norm_term_le hF
    (A := fun j => A * if j = p then ((1 + z.1 ^ 2) ^ (3 + 3 * (m + 1)))⁻¹ else 1)
    (t := fun j => timeTest (splitLaw g κ p z.1 j) (k + z.1))
    (fun j => by split_ifs <;> positivity) (fun j q => h z.1 (k + z.1) q j) hD hb h0 z.2
  rw [prod_split] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (split_weight_le hA hD k z.1)
    (Finset.prod_nonneg fun j _ => mul_nonneg ((F j).mass_nonneg R _) (by positivity)))

/-- The trace of a chain with a joint law of the delays is an integral of split chains. -/
theorem chainTrace_split {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {κ : Fin (m + 1) → ℝ → ℂ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j)) (hκc : ∀ j, HasCompactSupport (κ j))
    (p : Fin (m + 1)) {Y : (Fin (m + 1) → Point) → ℂ} (hY : Measurable Y) {R D : ℝ}
    (hD : 0 ≤ D) (hb : ∀ x, ‖Y x‖ ≤ D) (h0 : ∀ x ∉ positionBox m R, Y x = 0) (k : ℝ) :
    chainTrace F (fun z => Y z.1 * (g (z.2 p, ∑ j, z.2 j) * ∏ j, κ j (z.2 j))) k =
      (1 / (2 * Real.pi)) ^ 2 * ∫ τ, splitForm F g κ p Y τ (k + τ) := by
  have h1 (n : Fin (m + 1) → ModeIndex) : chainMode F
      (fun z => Y z.1 * (g (z.2 p, ∑ j, z.2 j) * ∏ j, κ j (z.2 j)))
        (signedFrequency F ∅ k n) n = (1 / (2 * Real.pi)) ^ 2 *
          ∫ τ, (∏ j, timeTest (splitLaw g κ p τ j) (k + τ) ((F j).frequency (n j))) *
            chainCoef F Y n := by
    have h2 : signedFrequency F ∅ k n = fun j => k - (F j).frequency (n j) := by
      funext j
      simp [signedFrequency]
    have h3 (x : Fin (m + 1) → Point) : delayTransform
        (fun z : MarkedPoint m => Y z.1 * (g (z.2 p, ∑ j, z.2 j) * ∏ j, κ j (z.2 j)))
          (fun j => k - (F j).frequency (n j)) x = Y x * (1 / (2 * Real.pi) *
            ∫ τ, ∏ j, timeTest (splitLaw g κ p τ j) (k + τ) ((F j).frequency (n j))) := by
      rw [← integral_law_split hg hc (fun j => (hκ j).continuous) hκc p k
        (fun j => (F j).frequency (n j)), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      beta_reduce
      ring
    have h4 : ∫ x, chainKernel F n x * delayTransform
        (fun z : MarkedPoint m => Y z.1 * (g (z.2 p, ∑ j, z.2 j) * ∏ j, κ j (z.2 j)))
          (fun j => k - (F j).frequency (n j)) x = chainCoef F Y n * (1 / (2 * Real.pi) *
            ∫ τ, ∏ j, timeTest (splitLaw g κ p τ j) (k + τ) ((F j).frequency (n j))) := by
      rw [chainCoef, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      beta_reduce
      rw [h3]
      ring
    rw [chainMode, h2, h4, integral_mul_const]
    ring
  unfold chainTrace signedTrace
  simp only [h1]
  rw [integral_const_mul]
  congr 1
  exact (integral_integral_swap (f := fun (τ : ℝ) (n : Fin (m + 1) → ModeIndex) =>
    (∏ j, timeTest (splitLaw g κ p τ j) (k + τ) ((F j).frequency (n j))) * chainCoef F Y n)
      (integrable_split_terms hF hg hc hκ hκc p hY hD hb h0 k)).symm

end HearingTetrahedra.Wave.RowEvaluation
