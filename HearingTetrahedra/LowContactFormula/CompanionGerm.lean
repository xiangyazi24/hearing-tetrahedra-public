import HearingTetrahedra.LowContactFormula.CoefficientLimit
import HearingTetrahedra.LowContactFormula.HolomorphicTaylor
import HearingTetrahedra.BridgeGerm.MomentExpansion

/-!
# Coefficients from the values at negative arguments

Two sequences follow the same holomorphic functions, one at the inverse length and
one at its negative.  Their coefficients then agree up to alternating signs.
-/

noncomputable section

open Filter Metric Finset
open scoped Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeGerm

/-- Coefficients placed at every second index from `r` on. -/
def spread (r : ℕ) (q : ℕ → ℝ) (j : ℕ) : ℝ :=
  if r ≤ j ∧ (j - r) % 2 = 0 then q ((j - r) / 2) else 0

theorem spread_even (r : ℕ) (q : ℕ → ℝ) (k : ℕ) : spread r q (r + 2 * k) = q k := by
  rw [spread, if_pos ⟨by omega, by omega⟩]
  congr 1
  omega

theorem sum_spread (r : ℕ) (q : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    ∑ j ∈ range (r + 2 * k + 1), spread r q j * x ^ j =
      x ^ r * ∑ i ∈ range (k + 1), q i * (x ^ 2) ^ i := by
  induction k with
  | zero =>
    rw [mul_zero, add_zero, sum_range_succ, sum_eq_zero, zero_add, sum_range_one,
      show spread r q r = q 0 from spread_even r q 0, pow_zero, mul_one, mul_comm]
    intro j hj
    rw [spread, if_neg fun h => absurd (mem_range.mp hj) (by omega), zero_mul]
  | succ k ih =>
    rw [show r + 2 * (k + 1) + 1 = r + 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      ih, sum_range_succ _ (k + 1), show r + 2 * k + 1 + 1 = r + 2 * (k + 1) by ring, spread_even,
      spread, if_neg fun h => by omega, pow_add x r (2 * (k + 1)), pow_mul]
    ring

/-- Sequences which are approximated on every dyadic range by polynomials whose indices have the
parity opposite to `r`. -/
def OffParity (r : ℕ) (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ J, ∃ Λ, Moderate Λ ∧ ∀ᶠ m in atTop, ∃ p : ℕ → ℝ, (∀ j, j % 2 = r % 2 → p j = 0) ∧
    ∀ N, InBlock J m N → |E m N - ∑ j ∈ range (J + 1), p j * mesh N ^ j| ≤ Λ m * mesh N ^ (J + 1)

theorem offParity_zero (r : ℕ) : OffParity r fun _ _ => 0 := fun J =>
  ⟨fun _ => 0, moderate_const 0, Eventually.of_forall fun m =>
    ⟨fun _ => 0, fun _ _ => rfl, fun N _ => by simp⟩⟩

/-- A bounded family of holomorphic functions determines the coefficients of a sequence, up to
terms of the opposite parity. -/
theorem tendsto_taylor_coefficient {r : ℕ} {ε : ℝ} (hε : |ε| = 1) {u c : ℕ → ℝ} {Φ : ℕ → ℂ → ℂ}
    {ρ M : ℕ → ℝ} (hρ : ∀ m, 0 < ρ m) (hρM : Moderate fun m => (ρ m)⁻¹) (hM : Moderate M)
    {β : ℕ → ℕ → ℂ} (hβ : ∀ᶠ m in atTop, ∀ (J : ℕ) (t : ℂ), ‖t‖ ≤ ρ m / 4 →
      ‖Φ m t - ∑ k ∈ range (J + 1), β m k * t ^ k‖ ≤
        2 * M m * (2 / ρ m) ^ (J + 1) * ‖t‖ ^ (J + 1))
    {E : ℕ → ℕ → ℝ} (hE : OffParity r E)
    (hu : ∀ J, ∃ Λ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
      |u N - mesh N ^ r * (Φ m ((ε * mesh N ^ 2 : ℝ) : ℂ)).re - E m N| ≤ Λ m * mesh N ^ (J + 1))
    (hc : ∀ J, ExpandsThrough u c J) (k : ℕ) :
    Tendsto (fun m => ε ^ k * (β m k).re) atTop (𝓝 (c (r + 2 * k))) := by
  obtain ⟨Λ, hΛ, h1⟩ := hu (r + 2 * k)
  obtain ⟨Λ', hΛ', h1'⟩ := hE (r + 2 * k)
  have h1'' : ∃ p : ℕ → ℕ → ℝ, ∀ᶠ m in atTop, (∀ j, j % 2 = r % 2 → p m j = 0) ∧
      ∀ N, InBlock (r + 2 * k) m N → |E m N - ∑ j ∈ range (r + 2 * k + 1), p m j * mesh N ^ j| ≤
        Λ' m * mesh N ^ (r + 2 * k + 1) := by
    obtain ⟨m₁, h⟩ := eventually_atTop.mp h1'
    choose! p hp using h
    exact ⟨p, eventually_atTop.mpr ⟨m₁, hp⟩⟩
  obtain ⟨p, h1'⟩ := h1''
  obtain ⟨m₀, h2⟩ := ((moderate_const 4).mul hρM).eventually_mesh_le (r + 2 * k) one_pos
  have hD : Moderate fun m => 2 * M m * (2 * (ρ m)⁻¹) ^ (k + 1) :=
    ((moderate_const 2).mul hM).mul (((moderate_const 2).mul hρM).pow _)
  let q : ℕ → ℕ → ℝ := fun m i => ε ^ i * (β m i).re
  have key := tendsto_coefficient (hc (r + 2 * k)) ((hΛ.add hD).add hΛ')
    (p := fun m j => spread r (q m) j + p m j) (by
    filter_upwards [h1, h1', hβ, eventually_ge_atTop m₀] with m h1 h1' hβ hm N hN
    have hx := mesh_nonneg N
    have hx1 := mesh_le_one N
    have hρm := hρ m
    have h3 : mesh N ^ 2 ≤ ρ m / 4 := by
      have h4 := h2 m hm N hN
      rw [abs_of_nonneg (by positivity)] at h4
      have h5 : mesh N ^ 2 ≤ mesh N := pow_le_of_le_one hx hx1 two_ne_zero
      have h6 : 4 * (ρ m)⁻¹ * mesh N * (ρ m / 4) = mesh N := by field_simp
      nlinarith
    set t : ℂ := ((ε * mesh N ^ 2 : ℝ) : ℂ) with ht
    have hnt : ‖t‖ = mesh N ^ 2 := by
      rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_mul, hε, one_mul, abs_of_nonneg (sq_nonneg
          _)]
    have h7 := hβ k t (by rw [hnt]; exact h3)
    rw [hnt] at h7
    have h8 : (∑ i ∈ range (k + 1), β m i * t ^ i).re =
        ∑ i ∈ range (k + 1), q m i * (mesh N ^ 2) ^ i := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [ht, ← Complex.ofReal_pow, Complex.re_mul_ofReal, mul_pow]
      simp only [q]
      ring
    have h9 := (Complex.abs_re_le_norm _).trans h7
    rw [Complex.sub_re, h8] at h9
    simp only [add_mul _ _ (mesh N ^ _), sum_add_distrib]
    rw [sum_spread]
    have h10 : |mesh N ^ r * (Φ m t).re - mesh N ^ r * ∑ i ∈ range (k + 1),
        q m i * (mesh N ^ 2) ^ i| ≤
          2 * M m * (2 * (ρ m)⁻¹) ^ (k + 1) * mesh N ^ (r + 2 * k + 1) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hx r)]
      refine (mul_le_mul_of_nonneg_left h9 (pow_nonneg hx r)).trans ?_
      have h11 : 0 ≤ 2 * M m * (2 / ρ m) ^ (k + 1) := by
        by_contra h
        have h12 : 0 < mesh N ^ 2 ∨ mesh N ^ 2 = 0 := (sq_nonneg _).lt_or_eq.imp id Eq.symm
        have h13 := (abs_nonneg _).trans h9
        have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
        have h14 : 0 < (mesh N ^ 2) ^ (k + 1) := by
          have := mesh_pos hN0
          positivity
        exact h (nonneg_of_mul_nonneg_left h13 h14)
      calc mesh N ^ r * (2 * M m * (2 / ρ m) ^ (k + 1) * (mesh N ^ 2) ^ (k + 1)) =
            2 * M m * (2 / ρ m) ^ (k + 1) * mesh N ^ (r + 2 * k + 1 + 1) := by ring
        _ ≤ 2 * M m * (2 / ρ m) ^ (k + 1) * mesh N ^ (r + 2 * k + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hx1 (Nat.le_succ _)) h11
        _ = _ := by rw [div_eq_mul_inv]
    have h15 := h1 N hN
    have h16 := h1'.2 N hN
    rw [abs_le] at h10 h15 h16 ⊢
    constructor <;> linarith [h10.1, h10.2, h15.1, h15.2, h16.1, h16.2])
  refine key.congr' ?_
  filter_upwards [h1'] with m h1'
  rw [spread_even, h1'.1 _ (by omega), add_zero]

/-- **Coefficients from the values at negative arguments**, up to terms of the opposite parity. -/
theorem coefficient_of_companion {r : ℕ} {u v c b : ℕ → ℝ} {Φ : ℕ → ℂ → ℂ} {ρ M : ℕ → ℝ}
    (hρ : ∀ m, 0 < ρ m) (hρM : Moderate fun m => (ρ m)⁻¹) (hM : Moderate M) (hM0 : ∀ m, 0 ≤ M m)
    (hΦ : ∀ᶠ m in atTop, DifferentiableOn ℂ (Φ m) (ball 0 (ρ m)) ∧
      ∀ t ∈ ball (0 : ℂ) (ρ m), ‖Φ m t‖ ≤ M m)
    {E : ℕ → ℕ → ℝ} (hE : OffParity r E)
    (hu : ∀ J, ∃ Λ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
      |u N - mesh N ^ r * (Φ m ((mesh N ^ 2 : ℝ) : ℂ)).re - E m N| ≤ Λ m * mesh N ^ (J + 1))
    (hv : ∀ J, ∃ Λ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
      |v N - (Φ m ((-(mesh N ^ 2) : ℝ) : ℂ)).re| ≤ Λ m * mesh N ^ (J + 1))
    (hc : ∀ J, ExpandsThrough u c J) (hb : ∀ J, ExpandsThrough v b J) (k : ℕ) :
    c (r + 2 * k) = (-1) ^ k * b (2 * k) := by
  classical
  have h1 : ∀ m, ∃ β : ℕ → ℂ, (DifferentiableOn ℂ (Φ m) (ball 0 (ρ m)) ∧
      ∀ t ∈ ball (0 : ℂ) (ρ m), ‖Φ m t‖ ≤ M m) → ∀ (J : ℕ) (t : ℂ), ‖t‖ ≤ ρ m / 4 →
        ‖Φ m t - ∑ k ∈ range (J + 1), β k * t ^ k‖ ≤
          2 * M m * (2 / ρ m) ^ (J + 1) * ‖t‖ ^ (J + 1) := fun m => by
    by_cases h : DifferentiableOn ℂ (Φ m) (ball 0 (ρ m)) ∧ ∀ t ∈ ball (0 : ℂ) (ρ m), ‖Φ m t‖ ≤ M m
    · obtain ⟨β, -, hβ⟩ := exists_taylor_of_bound (hρ m) (hM0 m) h.1 h.2
      exact ⟨β, fun _ => hβ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose β hβ using h1
  have h2 := hΦ.mono fun m hm => hβ m hm
  have h3 := tendsto_taylor_coefficient (ε := 1) (by simp) hρ hρM hM h2 hE
    (by simpa only [one_mul] using hu) hc k
  have h4 := tendsto_taylor_coefficient (r := 0) (ε := -1) (by simp) hρ hρM hM h2 (offParity_zero 0)
    (by simpa only [neg_mul, one_mul, pow_zero, sub_zero] using hv) hb k
  have h5 := h4.const_mul ((-1 : ℝ) ^ k)
  have h6 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  simp only [← mul_assoc, h6, one_mul, one_pow] at h5 h3
  rw [zero_add] at h5
  exact tendsto_nhds_unique h3 h5

end HearingTetrahedra.LowContactFormula
