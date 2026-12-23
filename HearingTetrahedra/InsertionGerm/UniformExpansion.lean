import HearingTetrahedra.InsertionGerm.WeightedExpansion

/-!
# Uniform expansions of the one-dimensional sums

The expansions of one summand and of a half-line of summands hold with an error which is a power of
the length of the path times the exponential of the squared total increment.
-/

noncomputable section

open Finset
open scoped Nat

namespace HearingTetrahedra.InsertionGerm

/-- Products of powers of the length. -/
theorem pow_mul_pow_le {P : ℝ} (hP : 1 ≤ P) {i k r : ℕ} (h : i + k ≤ r) :
    (1 + P) ^ i * P ^ k ≤ (1 + P) ^ r := by
  calc (1 + P) ^ i * P ^ k ≤ (1 + P) ^ i * (1 + P) ^ k := by gcongr; linarith
    _ = (1 + P) ^ (i + k) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h

/-- **Uniform expansions of one summand.** -/
theorem exists_near_uniform {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ P g s q : ℝ, 1 ≤ P → 0 ≤ g → g ≤ P → s ^ 2 ≤ P / 2 * q →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, P * t ^ 2 ≤ 1 / 2 →
        |nearGauss P (g * ℓ - s) t - ∑ n ∈ range M, heatFactor n * t ^ (2 * n + 1) *
          nearCoeff M P (g * ℓ - s) (2 * n + 1)| ≤
            K * (1 + P) ^ (3 * M + 2) * t ^ (2 * M + 1) * Real.exp (q / 6)) ∧
      (∀ k, |nearCoeff M P (g * ℓ - s) k| ≤ K * (1 + P) ^ (3 * M + 2) * Real.exp (q / 6)) ∧
      ∀ z l : ℝ, |z| = |g * ℓ - s| → 0 ≤ l → (1 + P) * l ≤ 1 →
        |l * nearExp P z l - ∑ k ∈ range (2 * M + 1), l ^ k * nearCoeff M P z k| ≤
          K * (1 + P) ^ (3 * M + 2) * l ^ (2 * M + 1) * Real.exp (q / 6) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_nearGauss_expansion M
  obtain ⟨C₂, hC₂, h2⟩ := exists_nearExp_expansion M
  let Γ : ℕ → ℝ := fun k => k ! * Real.exp ((1 + 2) * (1 + ℓ) + 3 / 2 * (1 + 2) ^ 2)
  have hΓ (k) : 0 ≤ Γ k := by positivity
  have hK := add_nonneg (mul_nonneg hC₁ (hΓ (2 * M))) (mul_nonneg hC₂ (hΓ (2 * M + 1)))
  refine ⟨C₁ * Γ (2 * M) + C₂ * Γ (2 * M + 1), hK, fun P g s q hP hg hgP hs => ?_⟩
  set y := g * ℓ - s with hy
  set E := Real.exp (q / 6)
  have hu : 0 ≤ g * ℓ := by positivity
  have huP : 1 + g * ℓ ≤ (1 + ℓ) * P := by nlinarith
  have hyu : |y| ≤ g * ℓ + |s| := by
    rw [hy]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hu])
  have hG (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxP : x * P ≤ 2) :
      (1 + |y|) ^ k * Real.exp (x * |y|) ≤ Γ k * P ^ k * E := by
    refine le_trans ?_ (growth_mul_exp_le k hP hu huP zero_le_two hxP hs)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyu hx)) (Real.exp_pos _).le (by positivity)
  have hG0 (k : ℕ) : (1 + |y|) ^ k ≤ Γ k * P ^ k * E := by
    simpa using hG k le_rfl (by norm_num)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hP1 : 0 ≤ 1 + P := by linarith
  have hg1 := hΓ (2 * M)
  have hg2 := hΓ (2 * M + 1)
  have hp1 := pow_mul_pow_le hP (i := M) (k := 2 * M) (r := 3 * M + 2) (by omega)
  have hp2 := pow_mul_pow_le hP (i := M + 1) (k := 2 * M + 1) (r := 3 * M + 2) (by omega)
  have hbig : 0 ≤ (1 + P) ^ (3 * M + 2) := by positivity
  refine ⟨fun t ht hPt => ?_, fun k => ?_, fun z l hz hl hPl => ?_⟩
  · have h3 := h1 P y t (by linarith) ht hPt
    have ht' := pow_nonneg ht.1 (2 * M + 1)
    have h4 : ∑ n ∈ range M, heatFactor n * t ^ (2 * n + 1) * nearCoeff M P y (2 * n + 1) =
        ∑ n ∈ range M, heatFactor n * nearCoeff M P y (2 * n + 1) * t ^ (2 * n + 1) :=
      sum_congr rfl fun n _ => by ring
    rw [h4]
    refine h3.trans ?_
    calc _ ≤ C₁ * ((1 + P) ^ M * (Γ (2 * M) * P ^ (2 * M) * E)) * t ^ (2 * M + 1) := by
          gcongr
          exact hG0 _
      _ = C₁ * Γ (2 * M) * ((1 + P) ^ M * P ^ (2 * M)) * t ^ (2 * M + 1) * E := by ring
      _ ≤ (C₁ * Γ (2 * M) + C₂ * Γ (2 * M + 1)) * (1 + P) ^ (3 * M + 2) * t ^ (2 * M + 1) * E := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · have h3 := (h2 P y 0 (by linarith) le_rfl (by simp)).1 k
    refine h3.trans ?_
    calc _ ≤ C₂ * ((1 + P) ^ (M + 1) * (Γ (2 * M + 1) * P ^ (2 * M + 1) * E)) := by
          gcongr
          exact hG0 _
      _ = C₂ * Γ (2 * M + 1) * ((1 + P) ^ (M + 1) * P ^ (2 * M + 1)) * E := by ring
      _ ≤ (C₁ * Γ (2 * M) + C₂ * Γ (2 * M + 1)) * (1 + P) ^ (3 * M + 2) * E := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
  · have h3 := (h2 P z l (by linarith) hl hPl).2
    rw [hz] at h3
    have hl' := pow_nonneg hl (2 * M + 1)
    have h4 : ∑ k ∈ range (2 * M + 1), l ^ k * nearCoeff M P z k =
        ∑ k ∈ range (2 * M + 1), nearCoeff M P z k * l ^ k := sum_congr rfl fun k _ => mul_comm _ _
    rw [h4]
    refine h3.trans ?_
    calc _ ≤ C₂ * ((1 + P) ^ (M + 1) * (Γ (2 * M + 1) * P ^ (2 * M + 1) * E)) *
          l ^ (2 * M + 1) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hG _ (by positivity) (by nlinarith)) (by positivity))
              hC₂) hl'
      _ = C₂ * Γ (2 * M + 1) * ((1 + P) ^ (M + 1) * P ^ (2 * M + 1)) * l ^ (2 * M + 1) * E := by
          ring
      _ ≤ (C₁ * Γ (2 * M) + C₂ * Γ (2 * M + 1)) * (1 + P) ^ (3 * M + 2) * l ^ (2 * M + 1) * E := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

/-- **Uniform expansions of a half-line.** -/
theorem exists_far_uniform {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ P A s q : ℝ, 1 ≤ P → 1 ≤ A → A ≤ P → s ^ 2 ≤ P / 2 * q →
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, P * t ≤ 1 / 2 → 2 * ℓ * t ≤ 1 →
        |farGauss ℓ P (A - s / ℓ) t - (√Real.pi / (2 * ℓ) + ∑ n ∈ range M,
          heatFactor n * t ^ (2 * n + 1) * farCoeff M ℓ P (A - s / ℓ) (2 * n + 1))| ≤
            K * (1 + P) ^ (3 * M + 2) * t ^ (2 * M + 1) * Real.exp (q / 6)) ∧
      (∀ k, |farCoeff M ℓ P (A - s / ℓ) k| ≤ K * (1 + P) ^ (3 * M + 2) * Real.exp (q / 6)) ∧
      ∀ l : ℝ, 0 < l → (1 + P) * l ≤ 1 → 2 * ℓ * l ≤ 1 →
        |l * farExp ℓ P (A - s / ℓ) l - ∑ k ∈ range (2 * M + 1), l ^ k *
          farCoeff M ℓ P (A - s / ℓ) k| ≤
            K * (1 + P) ^ (3 * M + 2) * l ^ (2 * M + 1) * Real.exp (q / 6) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_farGauss_expansion hℓ M
  obtain ⟨C₂, hC₂, h2⟩ := exists_farExp_expansion hℓ M
  let k := 2 * M + 1
  let Γ : ℝ := (1 + ℓ⁻¹) ^ k * (k ! * Real.exp ((1 + 2) * (1 + 2 * ℓ) + 3 / 2 * (1 + 2) ^ 2))
  have hΓ : 0 ≤ Γ := by positivity
  refine ⟨(C₁ + C₂) * Γ, by positivity, fun P A s q hP hA hAP hs => ?_⟩
  set y := A - s / ℓ with hy
  set E := Real.exp (q / 6)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  set u := ℓ * (1 + A) with hu
  have hu0 : 0 ≤ u := by positivity
  have huP : 1 + u ≤ (1 + 2 * ℓ) * P := by rw [hu]; nlinarith
  have hyu : ℓ * (1 + |y|) ≤ u + |s| := by
    have h3 : |y| ≤ A + |s| / ℓ := by
      rw [hy]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ A), abs_div, abs_of_pos hℓ]
    calc ℓ * (1 + |y|) ≤ ℓ * (1 + (A + |s| / ℓ)) := by gcongr
      _ = _ := by rw [hu]; field_simp; ring
  have hy1 : 1 + |y| ≤ (1 + ℓ⁻¹) * (1 + u + |s|) := by
    have h3 : 1 + |y| ≤ ℓ⁻¹ * (u + |s|) := by
      rw [inv_mul_eq_div, le_div_iff₀' hℓ]
      exact hyu
    have h4 : 0 < ℓ⁻¹ := inv_pos.mpr hℓ
    nlinarith [abs_nonneg s]
  have hG {x : ℝ} (hx : 0 ≤ x) (hxP : 2 * x * P ≤ 2) :
      (1 + |y|) ^ k * Real.exp (2 * ℓ * x * (1 + |y|)) ≤ Γ * P ^ k * E := by
    have h3 := growth_mul_exp_le k hP hu0 huP zero_le_two hxP hs
    calc _ ≤ ((1 + ℓ⁻¹) * (1 + u + |s|)) ^ k * Real.exp (2 * x * (u + |s|)) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hy1 k) (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le (by positivity)
          calc 2 * ℓ * x * (1 + |y|) = 2 * x * (ℓ * (1 + |y|)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hyu (by positivity)
      _ = (1 + ℓ⁻¹) ^ k * ((1 + u + |s|) ^ k * Real.exp (2 * x * (u + |s|))) := by
          rw [mul_pow]; ring
      _ ≤ (1 + ℓ⁻¹) ^ k * (k ! * Real.exp ((1 + 2) * (1 + 2 * ℓ) + 3 / 2 * (1 + 2) ^ 2) *
          P ^ k * E) := by gcongr
      _ = _ := by simp only [Γ]; ring
  have hP1 : 0 ≤ 1 + P := by linarith
  have hp1 := pow_mul_pow_le hP (i := M) (k := k) (r := 3 * M + 2) (by omega)
  have hp2 := pow_mul_pow_le hP (i := M + 1) (k := k) (r := 3 * M + 2) (by omega)
  refine ⟨fun t ht hPt hℓt => ?_, fun j => ?_, fun l hl hPl hℓl => ?_⟩
  · have hPt2 : P * t ^ 2 ≤ 1 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ht.2 (by have := ht.1; positivity : 0 ≤ P * t)]
    have h3 := h1 P y t (by linarith) ht hPt2 hℓt
    have ht' := pow_nonneg ht.1.le (2 * M + 1)
    have h4 : ∑ n ∈ range M, heatFactor n * t ^ (2 * n + 1) * farCoeff M ℓ P y (2 * n + 1) =
        ∑ n ∈ range M, heatFactor n * farCoeff M ℓ P y (2 * n + 1) * t ^ (2 * n + 1) :=
      sum_congr rfl fun n _ => by ring
    rw [h4]
    refine h3.trans ?_
    calc _ ≤ C₁ * ((1 + P) ^ M * (Γ * P ^ k * E)) * t ^ (2 * M + 1) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hG ht.1.le (by linarith)) (by positivity)) hC₁) ht'
      _ = C₁ * Γ * ((1 + P) ^ M * P ^ k) * t ^ (2 * M + 1) * E := by ring
      _ ≤ (C₁ + C₂) * Γ * (1 + P) ^ (3 * M + 2) * t ^ (2 * M + 1) * E := by
          gcongr
          linarith
  · obtain ⟨l, hl, hl1, hl2⟩ : ∃ l : ℝ, 0 < l ∧ (1 + P) * l ≤ 1 ∧ 2 * ℓ * l ≤ 1 := by
      refine ⟨(1 + P + 2 * ℓ)⁻¹, by positivity, ?_, ?_⟩ <;>
        rw [← div_eq_mul_inv, div_le_one (by positivity)] <;> linarith
    have h3 := (h2 P y l (by linarith) hl hl1 hl2).1 j
    refine h3.trans ?_
    have h5 : (1 + |y|) ^ k ≤ Γ * P ^ k * E := by simpa using hG le_rfl (by norm_num)
    calc _ ≤ C₂ * ((1 + P) ^ (M + 1) * (Γ * P ^ k * E)) := by gcongr
      _ = C₂ * Γ * ((1 + P) ^ (M + 1) * P ^ k) * E := by ring
      _ ≤ (C₁ + C₂) * Γ * (1 + P) ^ (3 * M + 2) * E := by
          gcongr
          linarith
  · have h3 := (h2 P y l (by linarith) hl hPl hℓl).2
    have hl' := pow_nonneg hl.le (2 * M + 1)
    have h4 : ∑ k ∈ range (2 * M + 1), l ^ k * farCoeff M ℓ P y k =
        ∑ k ∈ range (2 * M + 1), farCoeff M ℓ P y k * l ^ k :=
      sum_congr rfl fun k _ => mul_comm _ _
    rw [h4]
    refine h3.trans ?_
    calc _ ≤ C₂ * ((1 + P) ^ (M + 1) * (Γ * P ^ k * E)) * l ^ (2 * M + 1) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hG hl.le (by nlinarith)) (by positivity)) hC₂) hl'
      _ = C₂ * Γ * ((1 + P) ^ (M + 1) * P ^ k) * l ^ (2 * M + 1) * E := by ring
      _ ≤ (C₁ + C₂) * Γ * (1 + P) ^ (3 * M + 2) * l ^ (2 * M + 1) * E := by
          gcongr
          linarith

end HearingTetrahedra.InsertionGerm
