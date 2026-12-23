import HearingTetrahedra.InsertionGerm.SummandPair

/-!
# Expansions of the sums over a half-line of displacements
-/

noncomputable section

open Finset
open scoped Nat

namespace HearingTetrahedra.InsertionGerm

/-- The Gaussian sum in terms of the tower. -/
theorem farGauss_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (P s t : ℝ) :
    farGauss ℓ P s t = ℓ⁻¹ * halfSum (gaussTower 1) (ℓ * scaledMesh P t) s := by
  rw [farGauss, halfSum, ← tsum_mul_left]
  refine tsum_congr fun g => ?_
  simp only [nearGauss, gaussTower, gaussFactor, one_mul]
  rw [show scaledMesh P t * (ℓ * (g + s)) = ℓ * scaledMesh P t * (g + s) by ring]
  field_simp

/-- The exponential sum in terms of the tower. -/
theorem mul_farExp_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (P s l : ℝ) :
    l * farExp ℓ P s l = Real.exp (-(P * l ^ 2)) *
      ((2 * ℓ)⁻¹ * halfSum (expTower 1) (2 * ℓ * l) s) := by
  rw [farExp, halfSum, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun g => ?_
  simp only [nearExp, expTower]
  rw [show 2 * l * (ℓ * (g + s)) = 2 * ℓ * l * (g + s) by ring]
  field_simp
  norm_num

/-- The regularized sums of even powers grow at most like powers. -/
theorem exists_zetaMoment_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |zetaMoment n s| ≤ C * (1 + |s|) ^ (2 * n + 1) := by
  obtain ⟨C, hC, h⟩ := exists_bernoulliFun_le (2 * n + 1)
  refine ⟨C, hC, fun s => ?_⟩
  rw [zetaMoment, abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
  refine (div_le_self (abs_nonneg _) ?_).trans (h s)
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- **Expansion of the Gaussian sum.** -/
theorem exists_farGauss_expansion {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P s t : ℝ, 0 ≤ P → t ∈ Set.Ioc (0 : ℝ) 1 → P * t ^ 2 ≤ 1 / 2 → 2 * ℓ * t ≤ 1 →
      |farGauss ℓ P s t - (√Real.pi / (2 * ℓ) + ∑ n ∈ range M, heatFactor n *
        farCoeff M ℓ P s (2 * n + 1) * t ^ (2 * n + 1))| ≤
          C * ((1 + P) ^ M * ((1 + |s|) ^ (2 * M + 1) * Real.exp (2 * ℓ * t * (1 + |s|)))) *
            t ^ (2 * M + 1) := by
  obtain ⟨C, hC, h1⟩ := exists_reexpansion M
  obtain ⟨A, hA, h2⟩ := temperedTower_gauss.exists_expansion_shift (2 * M)
  choose B hB h3 using exists_zetaMoment_le
  set G := ∑ j ∈ range M, ℓ ^ (2 * j) * B j with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hB j)
  refine ⟨C * G + ℓ⁻¹ * (A * (2 * ℓ) ^ (2 * M + 1)), by positivity,
    fun P s t hP ht hPt hℓt => ?_⟩
  have h0 : 1 ≤ 1 + |s| := by linarith [abs_nonneg s]
  set Y := (1 + |s|) ^ (2 * M + 1) with hY
  set X := Real.exp (2 * ℓ * t * (1 + |s|)) with hX
  have ht0 := ht.1.le
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have h4 := h1 P t (G * Y) (fun j => ℓ ^ (2 * j) * zetaMoment j s) hP ⟨ht0, ht.2⟩ hPt
    (by positivity) fun j hj => by
      rw [abs_mul, abs_of_pos (pow_pos hℓ _)]
      have h5 : ℓ ^ (2 * j) * B j ≤ G :=
        Finset.single_le_sum (f := fun j => ℓ ^ (2 * j) * B j)
          (fun j _ => mul_nonneg (by positivity) (hB j)) hj
      have h6 : (1 + |s|) ^ (2 * j + 1) ≤ Y :=
        pow_le_pow_right₀ h0 (by have := mem_range.mp hj; omega)
      calc ℓ ^ (2 * j) * |zetaMoment j s| ≤ ℓ ^ (2 * j) * (B j * (1 + |s|) ^ (2 * j + 1)) :=
            mul_le_mul_of_nonneg_left (h3 j s) (by positivity)
        _ = ℓ ^ (2 * j) * B j * (1 + |s|) ^ (2 * j + 1) := by ring
        _ ≤ G * Y := mul_le_mul h5 h6 (by positivity) hG0
  obtain ⟨hs0, hs1⟩ := scaledMesh_le ht0 hPt
  have hspos : 0 < scaledMesh P t :=
    mul_pos ht.1 (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  set τ := scaledMesh P t
  have hℓτ : ℓ * τ ≤ 2 * ℓ * t := by nlinarith
  have h7 := h2 (ℓ * τ) ⟨mul_pos hℓ hspos, hℓτ.trans hℓt⟩ s
  rw [halfPoly_gauss] at h7
  have h8 : ℓ⁻¹ * (√Real.pi / 2 + ∑ n ∈ range M, (-1) ^ n / n ! * zetaMoment n s *
      (ℓ * τ) ^ (2 * n + 1)) = √Real.pi / (2 * ℓ) + ∑ j ∈ range M, (-1) ^ j / j ! *
        (ℓ ^ (2 * j) * zetaMoment j s) * τ ^ (2 * j + 1) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_pow, pow_succ ℓ]
      field_simp
  have h9 : |farGauss ℓ P s t - (√Real.pi / (2 * ℓ) + ∑ j ∈ range M, (-1) ^ j / j ! *
      (ℓ ^ (2 * j) * zetaMoment j s) * τ ^ (2 * j + 1))| ≤
        ℓ⁻¹ * (A * (2 * ℓ) ^ (2 * M + 1)) * (Y * X) * t ^ (2 * M + 1) := by
    rw [farGauss_eq hℓ, ← h8, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hℓ), mul_assoc ℓ⁻¹,
      mul_assoc ℓ⁻¹]
    refine mul_le_mul_of_nonneg_left (h7.trans ?_) (inv_pos.mpr hℓ).le
    calc A * (ℓ * τ) ^ (2 * M + 1) * (1 + |s|) ^ (2 * M + 1) * Real.exp (ℓ * τ * (1 + |s|)) ≤
          A * (2 * ℓ * t) ^ (2 * M + 1) * Y * X := by
          have : 0 ≤ ℓ * τ := by positivity
          have h9 : Real.exp (ℓ * τ * (1 + |s|)) ≤ X :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hℓτ (by linarith))
          gcongr
      _ = _ := by rw [mul_pow (2 * ℓ)]; ring
  have h10 : ∑ n ∈ range M, heatFactor n * farCoeff M ℓ P s (2 * n + 1) * t ^ (2 * n + 1) =
      ∑ n ∈ range M, heatFactor n * evenCoeff P (fun j => ℓ ^ (2 * j) * zetaMoment j s) n *
        t ^ (2 * n + 1) :=
    Finset.sum_congr rfl fun n hn => by rw [farCoeff_odd (mem_range.mp hn) hℓ]
  rw [h10]
  have h11 : 1 ≤ (1 + P) ^ M := one_le_pow₀ (by linarith)
  have h12 := pow_nonneg ht0 (2 * M + 1)
  refine (abs_sub_le _ (√Real.pi / (2 * ℓ) + ∑ j ∈ range M, (-1) ^ j / j ! *
      (ℓ ^ (2 * j) * zetaMoment j s) * τ ^ (2 * j + 1)) _).trans ?_
  rw [add_sub_add_left_eq_sub]
  calc _ ≤ ℓ⁻¹ * (A * (2 * ℓ) ^ (2 * M + 1)) * (Y * X) * t ^ (2 * M + 1) +
        C * (G * Y) * (1 + P) ^ M * t ^ (2 * M + 1) := add_le_add h9 h4
    _ ≤ ℓ⁻¹ * (A * (2 * ℓ) ^ (2 * M + 1)) * ((1 + P) ^ M * (Y * X)) * t ^ (2 * M + 1) +
        C * (G * (Y * X)) * (1 + P) ^ M * t ^ (2 * M + 1) := by
        have h13 : Y * X ≤ (1 + P) ^ M * (Y * X) := le_mul_of_one_le_left (by positivity) h11
        have h14 : Y ≤ Y * X := le_mul_of_one_le_right (by positivity) hX1
        refine add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h13 (by positivity)) h12) ?_
        gcongr
    _ = _ := by ring

/-- **Expansion of the exponential sum.** -/
theorem exists_farExp_expansion {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P s l : ℝ, 0 ≤ P → 0 < l → (1 + P) * l ≤ 1 → 2 * ℓ * l ≤ 1 →
      (∀ k, |farCoeff M ℓ P s k| ≤ C * ((1 + P) ^ (M + 1) * (1 + |s|) ^ (2 * M + 1))) ∧
      |l * farExp ℓ P s l - ∑ k ∈ range (2 * M + 1), farCoeff M ℓ P s k * l ^ k| ≤
        C * ((1 + P) ^ (M + 1) * ((1 + |s|) ^ (2 * M + 1) *
          Real.exp (2 * ℓ * l * (1 + |s|)))) * l ^ (2 * M + 1) := by
  obtain ⟨A, hA, h1⟩ := temperedTower_exp.exists_expansion_shift (2 * M)
  choose B hB h3 using exists_bernoulliFun_le
  set D : ℝ := ∑ b ∈ range (2 * M + 1), (2 * ℓ)⁻¹ * (2 * ℓ) ^ b * B b +
    (2 * ℓ)⁻¹ * (A * (2 * ℓ) ^ (2 * M + 1)) with hD
  have hS0 : 0 ≤ ∑ b ∈ range (2 * M + 1), (2 * ℓ)⁻¹ * (2 * ℓ) ^ b * B b :=
    Finset.sum_nonneg fun b _ => mul_nonneg (by positivity) (hB b)
  have hD0 : 0 ≤ D := by positivity
  set F : ℝ := (M + 1) * (2 * M + 1) + 2 * M + 2 with hF
  refine ⟨F * D, by positivity, fun P s l hP hl hPl hℓl => ?_⟩
  set Y := (1 + |s|) ^ (2 * M + 1) with hY
  have h0 : 1 ≤ 1 + |s| := by linarith [abs_nonneg s]
  let h : ℕ → ℝ := fun b =>
    (2 * ℓ)⁻¹ * (2 * ℓ) ^ b * (-expTower (0 + b) 0 * (bernoulliFun b s / b !))
  have hh : ∀ b ∈ range (2 * M + 1), |h b| ≤ D * Y := by
    intro b hb
    have h4 : |expTower (0 + b) 0| = 1 := by simp [expTower, abs_pow]
    have h5 : |bernoulliFun b s / b !| ≤ B b * Y := by
      rw [abs_div, Nat.abs_cast]
      refine (div_le_self (abs_nonneg _) (by exact_mod_cast b.factorial_pos)).trans
        ((h3 b s).trans ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h0 (mem_range.mp hb).le) (hB b)
    simp only [h]
    rw [abs_mul, abs_mul (-expTower (0 + b) 0), abs_neg, h4, one_mul, abs_of_nonneg (by positivity)]
    calc (2 * ℓ)⁻¹ * (2 * ℓ) ^ b * |bernoulliFun b s / b !| ≤
          (2 * ℓ)⁻¹ * (2 * ℓ) ^ b * (B b * Y) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (2 * ℓ)⁻¹ * (2 * ℓ) ^ b * B b * Y := by ring
      _ ≤ D * Y := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine (Finset.single_le_sum (f := fun b => (2 * ℓ)⁻¹ * (2 * ℓ) ^ b * B b)
            (fun b _ => mul_nonneg (by positivity) (hB b)) hb).trans ?_
          rw [hD]
          exact le_add_of_nonneg_right (by positivity)
  set X := Real.exp (2 * ℓ * l * (1 + |s|)) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hf : |(2 * ℓ)⁻¹ * halfSum (expTower 1) (2 * ℓ * l) s -
      ∑ b ∈ range (2 * M + 1), h b * l ^ b| ≤ D * (Y * X) * l ^ (2 * M + 1) := by
    have h2 := h1 (2 * ℓ * l) ⟨by positivity, hℓl⟩ s
    have h4 : ∑ b ∈ range (2 * M + 1), h b * l ^ b =
        (2 * ℓ)⁻¹ * halfPoly expTower 0 (2 * M + 1) (2 * ℓ * l) s := by
      rw [halfPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [h]
      rw [mul_pow (2 * ℓ)]
      ring
    rw [h4, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    calc (2 * ℓ)⁻¹ * (A * (2 * ℓ * l) ^ (2 * M + 1) * (1 + |s|) ^ (2 * M + 1) *
          Real.exp (2 * ℓ * l * (1 + |s|))) =
          (2 * ℓ)⁻¹ * (A * (2 * ℓ) ^ (2 * M + 1)) * (Y * X) * l ^ (2 * M + 1) := by
          rw [mul_pow (2 * ℓ)]
          ring
      _ ≤ _ := by
          have h6 : (2 * ℓ)⁻¹ * (A * (2 * ℓ) ^ (2 * M + 1)) ≤ D := by
            rw [hD]
            exact le_add_of_nonneg_left hS0
          gcongr
  have hE : D * Y ≤ D * (Y * X) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hX1) hD0
  constructor
  · intro k
    refine (abs_quadCoeff_le M hP hh k).trans ?_
    have h8 : (1 + P) ^ M ≤ (1 + P) ^ (M + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc (M + 1) * (2 * M + 1) * ((1 + P) ^ M * (D * Y)) ≤ F * ((1 + P) ^ (M + 1) * (D * Y)) := by
          gcongr
          rw [hF]
          have : (0 : ℝ) ≤ M := M.cast_nonneg
          linarith
      _ = _ := by ring
  · have h9 := abs_exp_mul_sub_le M hP (by positivity : 0 ≤ D * (Y * X)) hl.le hPl
      (fun b hb => (hh b hb).trans hE) hf
    rw [mul_farExp_eq hℓ]
    refine h9.trans (le_of_eq ?_)
    rw [hF]
    ring

end HearingTetrahedra.InsertionGerm
