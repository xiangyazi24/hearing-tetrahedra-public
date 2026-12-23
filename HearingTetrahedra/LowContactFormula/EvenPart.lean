import HearingTetrahedra.LowContactFormula.CompanionGerm

/-!
# Sequences of the opposite parity

Closure properties of the sequences which are approximated by polynomials in the mesh with indices
of one parity, and the example of holomorphic functions of the square of the mesh.
-/

noncomputable section

open Filter Metric Finset

namespace HearingTetrahedra.LowContactFormula

open BridgeGerm

/-- Off-parity expansions are closed under addition. -/
theorem OffParity.add {r : ℕ} {E E' : ℕ → ℕ → ℝ} (h : OffParity r E) (h' : OffParity r E') :
    OffParity r fun m N => E m N + E' m N := fun J => by
  obtain ⟨Λ, hΛ, h1⟩ := h J
  obtain ⟨Λ', hΛ', h2⟩ := h' J
  refine ⟨fun m => Λ m + Λ' m, hΛ.add hΛ', ?_⟩
  filter_upwards [h1, h2] with m ⟨p, hp, h3⟩ ⟨p', hp', h4⟩
  refine ⟨fun j => p j + p' j, fun j hj => by
    beta_reduce
    rw [hp j hj, hp' j hj, add_zero], fun N hN => ?_⟩
  have h5 := h3 N hN
  have h6 := h4 N hN
  simp only [add_mul, sum_add_distrib]
  rw [abs_le] at h5 h6 ⊢
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

/-- Off-parity expansions are closed under finite sums. -/
theorem offParity_sum {ι : Type*} (T : Finset ι) {r : ℕ} {E : ι → ℕ → ℕ → ℝ}
    (h : ∀ i ∈ T, OffParity r (E i)) : OffParity r fun m N => ∑ i ∈ T, E i m N := by
  classical
  induction T using Finset.induction_on with
  | empty => exact offParity_zero r
  | insert i T hi ih =>
    have h1 := (h i (mem_insert_self i T)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    exact h1

/-- Longer polynomials with moderate coefficients may be truncated. -/
theorem offParity_of_long {r : ℕ} {E : ℕ → ℕ → ℝ} (h : ∀ J, ∃ (Λ : ℕ → ℝ) (K : ℕ), Moderate Λ ∧
    J + 1 ≤ K ∧ ∀ᶠ m in atTop, ∃ p : ℕ → ℝ, (∀ j, j % 2 = r % 2 → p j = 0) ∧
      (∀ j < K, |p j| ≤ Λ m) ∧ ∀ N, InBlock J m N →
        |E m N - ∑ j ∈ range K, p j * mesh N ^ j| ≤ Λ m * mesh N ^ (J + 1)) : OffParity r E := by
  intro J
  obtain ⟨Λ, K, hΛ, hK, h1⟩ := h J
  refine ⟨fun m => (1 + K) * Λ m, (moderate_const _).mul hΛ, h1.mono fun m ⟨p, hp, hb, h2⟩ =>
    ⟨p, hp, fun N hN => ?_⟩⟩
  have hx := mesh_nonneg N
  have hx1 := mesh_le_one N
  have hΛ0 : 0 ≤ Λ m := (abs_nonneg _).trans (hb 0 (by omega))
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hK
  have h3 : |∑ i ∈ range L, p (J + 1 + i) * mesh N ^ (J + 1 + i)| ≤
      L * (Λ m * mesh N ^ (J + 1)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i hi => ?_).trans
      (le_of_eq (by rw [card_range, nsmul_eq_mul])))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
    exact mul_le_mul (hb _ (by have := mem_range.mp hi; omega))
      (pow_le_pow_of_le_one hx hx1 (Nat.le_add_right _ _)) (pow_nonneg hx _) hΛ0
  have h4 := h2 N hN
  rw [sum_range_add] at h4
  have h5 : (L : ℝ) * (Λ m * mesh N ^ (J + 1)) ≤
      ((J + 1 + L : ℕ) : ℝ) * (Λ m * mesh N ^ (J + 1)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ _)
      (mul_nonneg hΛ0 (pow_nonneg hx _))
  beta_reduce
  rw [add_mul, one_mul, add_mul, mul_assoc]
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- Holomorphic functions of the square of the mesh, times its square, are even. -/
theorem offParity_holomorphic {Φ : ℕ → ℂ → ℂ} {ρ M : ℕ → ℝ} (hρ : ∀ m, 0 < ρ m)
    (hρM : Moderate fun m => (ρ m)⁻¹) (hM : Moderate M) (hM0 : ∀ m, 0 ≤ M m)
    (hΦ : ∀ m, DifferentiableOn ℂ (Φ m) (ball 0 (ρ m)) ∧
      ∀ t ∈ ball (0 : ℂ) (ρ m), ‖Φ m t‖ ≤ M m) :
    OffParity 1 fun m N => mesh N ^ 2 * (Φ m ((mesh N ^ 2 : ℝ) : ℂ)).re := by
  refine offParity_of_long fun J => ?_
  let Λ : ℕ → ℝ := fun m => 2 * M m * (1 + 2 * (ρ m)⁻¹) ^ (J + 1)
  have hΛ : Moderate Λ := ((moderate_const 2).mul hM).mul
    (((moderate_const 1).add ((moderate_const 2).mul hρM)).pow _)
  obtain ⟨m₀, h2⟩ := ((moderate_const 4).mul hρM).eventually_mesh_le J one_pos
  refine ⟨Λ, 2 + 2 * J + 1, hΛ, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop m₀] with m hm
  obtain ⟨β, hβ, h1⟩ := exists_taylor_of_bound (hρ m) (hM0 m) (hΦ m).1 (hΦ m).2
  have hρ' : 0 < (ρ m)⁻¹ := inv_pos.mpr (hρ m)
  have hb1 : 1 ≤ 1 + 2 * (ρ m)⁻¹ := by linarith
  have hb2 : 2 / ρ m ≤ 1 + 2 * (ρ m)⁻¹ := by
    rw [div_eq_mul_inv]
    linarith
  have hb3 : 0 ≤ 2 / ρ m := by have := hρ m; positivity
  have hpow {i : ℕ} (hi : i ≤ J + 1) : M m * (2 / ρ m) ^ i ≤ M m * (1 + 2 * (ρ m)⁻¹) ^ (J + 1) :=
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hb3 hb2 i).trans (pow_le_pow_right₀ hb1 hi)) (hM0
        m)
  have hM' := mul_nonneg (hM0 m) (pow_nonneg (zero_le_one.trans hb1) (J + 1))
  refine ⟨spread 2 fun i => (β i).re, fun j hj => ?_, fun j hj => ?_, fun N hN => ?_⟩
  · rw [spread, if_neg fun h => by omega]
  · rw [spread]
    split_ifs with h
    · refine (Complex.abs_re_le_norm _).trans ((hβ _).trans ((hpow (by omega)).trans ?_))
      simp only [Λ]
      linarith
    · rw [abs_zero]
      simp only [Λ]
      linarith
  · have hx := mesh_nonneg N
    have hx1 := mesh_le_one N
    rw [sum_spread, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hsq : mesh N ^ 2 ≤ mesh N := pow_le_of_le_one hx hx1 two_ne_zero
    have h3 : mesh N ^ 2 ≤ ρ m / 4 := by
      have h4 := h2 m hm N hN
      rw [abs_of_nonneg (by positivity)] at h4
      have h6 : 4 * (ρ m)⁻¹ * mesh N * (ρ m / 4) = mesh N := by
        have := (hρ m).ne'
        field_simp
      have := hρ m
      nlinarith
    have hnt : ‖((mesh N ^ 2 : ℝ) : ℂ)‖ = mesh N ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have h7 := h1 J _ (by rw [hnt]; exact h3)
    rw [hnt] at h7
    have h8 : (∑ i ∈ range (J + 1), β i * ((mesh N ^ 2 : ℝ) : ℂ) ^ i).re =
        ∑ i ∈ range (J + 1), (β i).re * (mesh N ^ 2) ^ i := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
    have h9 := (Complex.abs_re_le_norm _).trans h7
    rw [Complex.sub_re, h8] at h9
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx hx1)).trans (h9.trans ?_)
    refine mul_le_mul ?_ (pow_le_pow_left₀ (sq_nonneg _) hsq _) (by positivity) (by
      simp only [Λ]; linarith)
    have := hpow le_rfl
    simp only [Λ]
    linarith

end HearingTetrahedra.LowContactFormula
