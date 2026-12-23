import HearingTetrahedra.InsertionGerm.HalfLinePair
import HearingTetrahedra.InsertionGerm.HalfLineTail
import HearingTetrahedra.InsertionGerm.LineReduction

/-!
# A Gaussian times the deviation of a half-line sum

A sum of Gaussians over a half-line differs from half of the sum over the line by odd powers of the
mesh.  Multiplied by a further Gaussian summand, which is also odd in the mesh, the deviation has an
expansion in even powers of the mesh.
-/

noncomputable section

open Finset

namespace HearingTetrahedra.LowContactFormula

open InsertionGerm

/-- The half-line sums converge for every shift. -/
theorem summable_farGauss {ℓ P t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (hPt : P * t ^ 2 ≤ 1 / 2) (s : ℝ) :
    Summable fun g : ℕ => nearGauss P (ℓ * (g + s)) t := by
  have hτ : 0 < scaledMesh P t :=
    mul_pos ht (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  have h := (temperedTower_gauss.summable 1 (mul_pos hℓ hτ) s).mul_left ℓ⁻¹
  refine h.congr fun g => ?_
  simp only [nearGauss, gaussTower, gaussFactor, one_mul]
  rw [show scaledMesh P t * (ℓ * (g + s)) = ℓ * scaledMesh P t * (g + s) by ring]
  field_simp

/-- The half-line sums are measurable in the shift. -/
theorem measurable_farGauss_shift {ℓ P t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (hPt : P * t ^ 2 ≤ 1 / 2) :
    Measurable fun s => farGauss ℓ P s t := by
  refine measurable_of_tendsto_metrizable (f := fun T s => ∑ g ∈ range T,
    nearGauss P (ℓ * (g + s)) t) (fun T => ?_) (tendsto_pi_nhds.mpr fun s =>
      (summable_farGauss hℓ ht hPt s).hasSum.tendsto_sum_nat)
  unfold nearGauss
  fun_prop

/-- Truncation of a half-line sum with an arbitrary start. -/
theorem farGauss_truncate {ℓ P t x A L : ℝ} (hP : 0 ≤ P) (ht : 0 < t) (hPt : P * t ^ 2 ≤ 1 / 2)
    (hℓ : 0 < ℓ) {j₀ T : ℕ} (hA : 1 ≤ A + j₀) (hL : 0 ≤ L) (hT : L ≤ t * T) :
    |∑ j ∈ range (j₀ + T), nearGauss P (ℓ * (A + j) - x) t - farGauss ℓ P (A - x / ℓ) t| ≤
      8 * inverseSquares / (ℓ ^ 2 * t) *
        (Real.exp (-(ℓ ^ 2 / 4 * L ^ 2)) * Real.exp (x ^ 2 * t ^ 2)) := by
  have h1 := farGauss_sub_sum_le (x := x) hP ht hPt hℓ hA hL hT
  have hterm (j : ℕ) (c : ℝ) : nearGauss P (ℓ * (j + (c - x / ℓ))) t =
      nearGauss P (ℓ * (c + j) - x) t := by
    congr 1
    field_simp
    ring
  have h2 := (summable_farGauss (P := P) hℓ ht hPt (A - x / ℓ)).sum_add_tsum_nat_add j₀
  have h3 : ∑' j : ℕ, nearGauss P (ℓ * (((j + j₀ : ℕ) : ℝ) + (A - x / ℓ))) t =
      farGauss ℓ P (A + j₀ - x / ℓ) t := by
    rw [farGauss]
    refine tsum_congr fun j => ?_
    congr 2
    push_cast
    ring
  have h4 : farGauss ℓ P (A - x / ℓ) t = ∑ j ∈ range j₀, nearGauss P (ℓ * (A + j) - x) t +
      farGauss ℓ P (A + j₀ - x / ℓ) t := by
    rw [← h3, farGauss, ← h2]
    simp only [hterm]
  rw [h4, sum_range_add]
  have h5 : ∑ j ∈ range T, nearGauss P (ℓ * (A + ((j₀ + j : ℕ) : ℝ)) - x) t =
      ∑ j ∈ range T, nearGauss P (ℓ * (A + j₀ + j) - x) t := by
    refine sum_congr rfl fun j _ => ?_
    congr 2
    push_cast
    ring
  rw [h5, add_sub_add_left_eq_sub]
  exact h1

/-- The deviation of a half-line sum from half of the integral, times a Gaussian summand. -/
def halfDeviation (ℓ P y s t : ℝ) : ℝ :=
  nearGauss P y t * (farGauss ℓ P s t - √Real.pi / (2 * ℓ))

/-- The product of the coefficients of the two factors. -/
def deviationCoeff (M : ℕ) (ℓ P y s : ℝ) (i : ℕ × ℕ) : ℝ :=
  nearCoeff M P y (2 * i.1 + 1) * farCoeff M ℓ P s (2 * i.2 + 1)

/-- The coefficients of the two factors are bounded by powers. -/
private theorem exists_coeff_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P y s Z : ℝ, 1 ≤ P → 1 + |y| ≤ Z → 1 + |s| ≤ Z → ∀ k,
      |nearCoeff M P y k| ≤ C * ((1 + P) ^ (M + 1) * Z ^ (2 * M + 1)) ∧
        |farCoeff M ℓ P s k| ≤ C * ((1 + P) ^ (M + 1) * Z ^ (2 * M + 1)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_nearExp_expansion M
  obtain ⟨C₂, hC₂, h2⟩ := exists_farExp_expansion hℓ M
  refine ⟨C₁ + C₂, by positivity, fun P y s Z hP hy hs k => ?_⟩
  have hP0 : 0 ≤ P := by linarith
  have hy0 := abs_nonneg y
  have hs0 := abs_nonneg s
  have hZ : 0 ≤ Z := by linarith
  have e1 := (h1 P y 0 hP0 le_rfl (by simp)).1 k
  have e2 : |farCoeff M ℓ P s k| ≤ C₂ * ((1 + P) ^ (M + 1) * (1 + |s|) ^ (2 * M + 1)) := by
    have hpos : 0 < 1 + P + 2 * ℓ := by positivity
    refine (h2 P s (1 + P + 2 * ℓ)⁻¹ hP0 (inv_pos.mpr hpos) ?_ ?_).1 k
    · rw [← div_eq_mul_inv, div_le_one hpos]
      linarith
    · rw [← div_eq_mul_inv, div_le_one hpos]
      linarith
  have p1 : (1 + |y|) ^ (2 * M + 1) ≤ Z ^ (2 * M + 1) := pow_le_pow_left₀ (by linarith) hy _
  have p2 : (1 + |s|) ^ (2 * M + 1) ≤ Z ^ (2 * M + 1) := pow_le_pow_left₀ (by linarith) hs _
  constructor
  · refine e1.trans ?_
    gcongr
    linarith
  · refine e2.trans ?_
    gcongr
    linarith

/-- **Expansion of the product.** -/
theorem exists_deviation_expansion {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P y s Z : ℝ, 1 ≤ P → 1 + |y| ≤ Z → 1 + |s| ≤ Z →
      (∀ i, |deviationCoeff M ℓ P y s i| ≤ C * ((1 + P) ^ (2 * M + 2) * Z ^ (4 * M + 2))) ∧
      ∀ t X : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → P * t ^ 2 ≤ 1 / 2 → 2 * ℓ * t ≤ 1 →
        Real.exp (2 * ℓ * t * (1 + |s|)) ≤ X →
          |halfDeviation ℓ P y s t - ∑ i ∈ range M ×ˢ range M,
            heatFactor i.1 * heatFactor i.2 * t ^ (2 * (i.1 + i.2) + 2) *
              deviationCoeff M ℓ P y s i| ≤
                C * ((1 + P) ^ (2 * M + 2) * Z ^ (4 * M + 2) * X) * t ^ (2 * M + 1) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_coeff_bounds hℓ M
  obtain ⟨C₁, hC₁, h1⟩ := exists_nearGauss_expansion M
  obtain ⟨C₂, hC₂, h2⟩ := exists_farGauss_expansion hℓ M
  set H := ∑ n ∈ range M, |heatFactor n| with hH
  have hH0 : 0 ≤ H := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C₀ * C₀ + (2 * C₂ + H * C₀ * C₁), by positivity,
    fun P y s Z hP hy hs => ⟨fun i => ?_, fun t X ht hPt hℓt hX => ?_⟩⟩
  · have hZ : 0 ≤ Z := by linarith [abs_nonneg y]
    rw [deviationCoeff, abs_mul]
    calc _ ≤ C₀ * ((1 + P) ^ (M + 1) * Z ^ (2 * M + 1)) *
          (C₀ * ((1 + P) ^ (M + 1) * Z ^ (2 * M + 1))) :=
          mul_le_mul (h0 P y s Z hP hy hs _).1 (h0 P y s Z hP hy hs _).2 (abs_nonneg _)
            (by positivity)
      _ = C₀ * C₀ * ((1 + P) ^ (2 * M + 2) * Z ^ (4 * M + 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hy0 := abs_nonneg y
    have hs0 := abs_nonneg s
    have hZ1 : 1 ≤ Z := by linarith
    have hP0 : 0 ≤ P := by linarith
    have ht0 := ht.1.le
    have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hX
    set T := t ^ (2 * M + 1) with hT
    have hT0 : 0 ≤ T := pow_nonneg ht0 _
    have hQ1 : 1 ≤ 1 + P := by linarith
    set U := ∑ n ∈ range M, heatFactor n * nearCoeff M P y (2 * n + 1) * t ^ (2 * n + 1) with hU
    set W := ∑ n ∈ range M, heatFactor n * farCoeff M ℓ P s (2 * n + 1) * t ^ (2 * n + 1) with hW
    have e1 := h1 P y t hP0 ⟨ht0, ht.2⟩ hPt
    have e2 := h2 P s t hP0 ht hPt hℓt
    have hsplit : ∑ i ∈ range M ×ˢ range M, heatFactor i.1 * heatFactor i.2 *
        t ^ (2 * (i.1 + i.2) + 2) * deviationCoeff M ℓ P y s i = U * W := by
      rw [sum_product, hU, hW, sum_mul_sum]
      refine sum_congr rfl fun n _ => sum_congr rfl fun n' _ => ?_
      simp only [deviationCoeff]
      ring
    have hnear : |nearGauss P y t| ≤ 2 := by
      obtain ⟨g0, g1⟩ := scaledMesh_le ht0 hPt
      rw [nearGauss, abs_mul, abs_of_nonneg g0, abs_of_pos (Real.exp_pos _)]
      have g2 : Real.exp (-(scaledMesh P t * y) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      have g3 := mul_le_mul g1 g2 (Real.exp_pos _).le (by positivity)
      linarith [ht.2]
    have hWb : |W| ≤ H * (C₀ * ((1 + P) ^ (M + 1) * Z ^ (2 * M + 1))) := by
      rw [hW, hH, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0 _)]
      refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht0 ht.2)).trans ?_
      exact mul_le_mul_of_nonneg_left (h0 P y s Z hP hy hs _).2 (abs_nonneg _)
    have p1 : (1 + |y|) ^ (2 * M) ≤ Z ^ (2 * M + 1) :=
      (pow_le_pow_left₀ (by linarith) hy _).trans (pow_le_pow_right₀ hZ1 (by omega))
    have p2 : (1 + |s|) ^ (2 * M + 1) ≤ Z ^ (4 * M + 2) :=
      (pow_le_pow_left₀ (by linarith) hs _).trans (pow_le_pow_right₀ hZ1 (by omega))
    have p3 : (1 + P) ^ M ≤ (1 + P) ^ (2 * M + 2) := pow_le_pow_right₀ hQ1 (by omega)
    have p4 : (1 + P) ^ M ≤ (1 + P) ^ (M + 1) := pow_le_pow_right₀ hQ1 (by omega)
    have e1' : |nearGauss P y t - U| ≤ C₁ * ((1 + P) ^ (M + 1) * Z ^ (2 * M + 1)) * T := by
      refine e1.trans ?_
      gcongr
    have e2' : |farGauss ℓ P s t - √Real.pi / (2 * ℓ) - W| ≤
        C₂ * ((1 + P) ^ (2 * M + 2) * (Z ^ (4 * M + 2) * X)) * T := by
      rw [sub_sub]
      refine e2.trans ?_
      gcongr
    have hprod : halfDeviation ℓ P y s t - U * W = nearGauss P y t *
        (farGauss ℓ P s t - √Real.pi / (2 * ℓ) - W) + W * (nearGauss P y t - U) := by
      rw [halfDeviation]
      ring
    rw [hsplit, hprod]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    set Q := (1 + P) ^ (2 * M + 2) * Z ^ (4 * M + 2) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have f1 : |nearGauss P y t| * |farGauss ℓ P s t - √Real.pi / (2 * ℓ) - W| ≤
        2 * C₂ * (Q * X) * T := by
      refine (mul_le_mul hnear e2' (abs_nonneg _) zero_le_two).trans (le_of_eq ?_)
      rw [hQ]
      ring
    have f2 : |W| * |nearGauss P y t - U| ≤ H * C₀ * C₁ * (Q * X) * T := by
      refine (mul_le_mul hWb e1' (abs_nonneg _) (by positivity)).trans ?_
      calc _ = H * C₀ * C₁ * Q * T := by rw [hQ]; ring
        _ ≤ H * C₀ * C₁ * (Q * X) * T := by
          have : Q ≤ Q * X := le_mul_of_one_le_right hQ0 hX1
          gcongr
    have f3 : 0 ≤ C₀ * C₀ * (Q * X) * T := by positivity
    nlinarith

end HearingTetrahedra.LowContactFormula
