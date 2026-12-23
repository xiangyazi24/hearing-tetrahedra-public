import HearingTetrahedra.BridgeGerm.BlockExpansion

/-!
# Limits of Taylor coefficients from one side

A sequence of functions on small positive arguments with polynomial approximations, whose errors
grow moderately, and with an exponentially fast limit that has an expansion itself.  The
coefficients converge to the coefficients of the limit.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

/-- **Convergence of the coefficients.** -/
theorem tendsto_coefficients {J r : ℕ} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    {Λ A : ℕ → ℝ} (hΛ : Moderate Λ) (hA : Moderate A) {q : ℕ → ℕ → ℝ} {Q : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {D : ℝ}
    (h1 : ∀ᶠ m in atTop, ∀ l : ℝ, 0 < l → A m * l ≤ 1 → l ≤ ε →
      |F m l - ∑ k ∈ range (J + 1), q m k * l ^ k| ≤ Λ m * l ^ (J + 1))
    (h2 : ∀ᶠ m in atTop, ∀ l : ℝ, 0 < l → l ≤ ε → l ^ r * |F m l - G l| ≤
      Λ m * ρ ^ ((J + r + 1) * m))
    (h3 : ∀ l : ℝ, 0 < l → l ≤ ε → |G l - ∑ k ∈ range (J + 1), Q k * l ^ k| ≤ D * l ^ (J + 1))
    {k : ℕ} (hk : k ≤ J) : Tendsto (fun m => q m k) atTop (𝓝 (Q k)) := by
  let z : Fin (J + 1) → ℝ := fun i => (i : ℕ) + 1
  have hz : Function.Injective z := fun i j hij => Fin.ext (by
    have : ((i : ℕ) : ℝ) = j := add_right_cancel hij
    exact_mod_cast this)
  obtain ⟨K, hK, hcoef⟩ := exists_coefficient_bound hz
  obtain ⟨B, hB, hB1⟩ := hΛ.exists_mul_pow_le (q := √ρ) (Real.sqrt_nonneg _)
    ((Real.sqrt_lt' one_pos).mpr (by simpa using hρ1))
  obtain ⟨B', hB', hB1'⟩ := hA.exists_mul_pow_le (q := √ρ) (Real.sqrt_nonneg _)
    ((Real.sqrt_lt' one_pos).mpr (by simpa using hρ1))
  set s := √ρ with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hρ0
  have hs1 : s < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hρ1)
  have hss : s * s = ρ := Real.mul_self_sqrt hρ0.le
  have hspow : Tendsto (fun m : ℕ => s ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1
  have hJ : (0 : ℝ) < J + 1 := by positivity
  set L := (B + |D|) * (J + 1) ^ (J + 1) + B with hL
  have hL0 : 0 ≤ L := by positivity
  have hlim : Tendsto (fun m : ℕ => K * (L * s ^ m)) atTop (𝓝 0) := by
    simpa using (hspow.const_mul L).const_mul K
  have hsmall1 : ∀ᶠ m : ℕ in atTop, (J + 1) * ρ ^ m ≤ ε := by
    have h4 : Tendsto (fun m : ℕ => ((J : ℝ) + 1) * ρ ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul ((J : ℝ) + 1)
    exact h4.eventually_le_const hε
  have hsmall2 : ∀ᶠ m : ℕ in atTop, B' * (J + 1) * s ^ m ≤ 1 := by
    have h4 : Tendsto (fun m : ℕ => B' * ((J : ℝ) + 1) * s ^ m) atTop (𝓝 0) := by
      simpa using hspow.const_mul (B' * ((J : ℝ) + 1))
    exact h4.eventually_le_const one_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) ?_ hlim
  filter_upwards [h1, h2, hsmall1, hsmall2] with m k1 k2 k3 k4
  have hρm : 0 < ρ ^ m := pow_pos hρ0 m
  have hsm : 0 < s ^ m := pow_pos hs0 m
  have hsm1 : s ^ m ≤ 1 := pow_le_one₀ hs0.le hs1.le
  have hssm : s ^ m * s ^ m = ρ ^ m := by rw [← mul_pow, hss]
  have hΛm : |Λ m| * ρ ^ m ≤ B * s ^ m := by
    rw [← hssm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB1 m) hsm.le
  have h6 := hcoef (fun j => (q m j - Q j) * ρ ^ (m * (j : ℕ))) (L * s ^ m * ρ ^ (m * J))
    (by positivity) (fun i => ?_) ⟨k, Nat.lt_succ_of_le hk⟩
  · dsimp only at h6
    rw [abs_mul, abs_of_pos (pow_pos hρ0 _)] at h6
    have h7 : ρ ^ (m * J) ≤ ρ ^ (m * k) :=
      pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.mul_le_mul_left m hk)
    have h8 : |q m k - Q k| * ρ ^ (m * k) ≤ K * (L * s ^ m) * ρ ^ (m * k) := by
      refine h6.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left h7 (by positivity)
    exact le_of_mul_le_mul_right h8 (pow_pos hρ0 _)
  · set l := ρ ^ m * z i with hl
    have hz1 : 1 ≤ z i := by simp [z]
    have hzJ : z i ≤ J + 1 := by
      have := i.2
      simp only [z]
      have h9 : ((i : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.mp this
      linarith
    have hz0 : 0 < z i := zero_lt_one.trans_le hz1
    have hl0 : 0 < l := by positivity
    have hlJ : l ≤ (J + 1) * ρ ^ m := by
      rw [hl, mul_comm]
      exact mul_le_mul_of_nonneg_right hzJ hρm.le
    have hlε : l ≤ ε := hlJ.trans k3
    have hAl : A m * l ≤ 1 := by
      calc A m * l ≤ |A m| * ((J + 1) * (s ^ m * s ^ m)) := by
            rw [hssm]
            exact mul_le_mul (le_abs_self _) hlJ hl0.le (abs_nonneg _)
        _ = |A m| * s ^ m * ((J + 1) * s ^ m) := by ring
        _ ≤ B' * ((J + 1) * s ^ m) := mul_le_mul_of_nonneg_right (hB1' m) (by positivity)
        _ ≤ 1 := by linarith
    have h9 := k1 l hl0 hAl hlε
    have h10 := k2 l hl0 hlε
    have h11 := h3 l hl0 hlε
    have hρl : ρ ^ m ≤ l := le_mul_of_one_le_right hρm.le hz1
    have hpow : l ^ (J + 1) ≤ (J + 1) ^ (J + 1) * (ρ ^ m * ρ ^ (m * J)) := by
      refine (pow_le_pow_left₀ hl0.le hlJ _).trans (le_of_eq ?_)
      rw [mul_pow, ← pow_mul, mul_add, mul_one, pow_add ρ]
      ring
    have h12 : |F m l - G l| ≤ B * s ^ m * ρ ^ (m * J) := by
      have h13 : ρ ^ (m * r) ≤ l ^ r := by
        rw [pow_mul]
        exact pow_le_pow_left₀ hρm.le hρl r
      have h14 : ρ ^ (m * r) * |F m l - G l| ≤ ρ ^ (m * r) * (B * s ^ m * ρ ^ (m * J)) := by
        refine ((mul_le_mul_of_nonneg_right h13 (abs_nonneg _)).trans h10).trans ?_
        calc Λ m * ρ ^ ((J + r + 1) * m) ≤ |Λ m| * ρ ^ ((J + r + 1) * m) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ = ρ ^ (m * r) * (|Λ m| * ρ ^ m * ρ ^ (m * J)) := by
              rw [show (J + r + 1) * m = m * r + (m + m * J) by ring, pow_add, pow_add]
              ring
          _ ≤ _ := by gcongr
      exact le_of_mul_le_mul_left h14 (by positivity)
    have h15 : (|Λ m| + |D|) * l ^ (J + 1) ≤
        (B + |D|) * (J + 1) ^ (J + 1) * (s ^ m * ρ ^ (m * J)) := by
      have h16 : (|Λ m| + |D|) * ρ ^ m ≤ (B + |D|) * s ^ m := by
        have h17 : ρ ^ m ≤ s ^ m := by
          rw [← hssm]
          exact mul_le_of_le_one_left hsm.le hsm1
        rw [add_mul, add_mul]
        exact add_le_add hΛm (mul_le_mul_of_nonneg_left h17 (abs_nonneg _))
      calc (|Λ m| + |D|) * l ^ (J + 1) ≤
            (|Λ m| + |D|) * ((J + 1) ^ (J + 1) * (ρ ^ m * ρ ^ (m * J))) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (|Λ m| + |D|) * ρ ^ m * ((J + 1) ^ (J + 1) * ρ ^ (m * J)) := by ring
        _ ≤ (B + |D|) * s ^ m * ((J + 1) ^ (J + 1) * ρ ^ (m * J)) :=
            mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = _ := by ring
    have h18 : ∑ j : Fin (J + 1), (q m j - Q j) * ρ ^ (m * (j : ℕ)) * z i ^ (j : ℕ) =
        -(F m l - ∑ k ∈ range (J + 1), q m k * l ^ k) + (F m l - G l) +
          (G l - ∑ k ∈ range (J + 1), Q k * l ^ k) := by
      have h19 : ∑ j : Fin (J + 1), (q m j - Q j) * ρ ^ (m * (j : ℕ)) * z i ^ (j : ℕ) =
          ∑ k ∈ range (J + 1), q m k * l ^ k - ∑ k ∈ range (J + 1), Q k * l ^ k := by
        rw [Finset.sum_range, Finset.sum_range, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hl, mul_pow, ← pow_mul]
        ring
      rw [h19]
      ring
    rw [h18]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    have hlp : 0 ≤ l ^ (J + 1) := by positivity
    calc _ ≤ |Λ m| * l ^ (J + 1) + B * s ^ m * ρ ^ (m * J) + |D| * l ^ (J + 1) :=
          add_le_add_three (h9.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlp)) h12
            (h11.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlp))
      _ = (|Λ m| + |D|) * l ^ (J + 1) + B * (s ^ m * ρ ^ (m * J)) := by ring
      _ ≤ (B + |D|) * (J + 1) ^ (J + 1) * (s ^ m * ρ ^ (m * J)) + B * (s ^ m * ρ ^ (m * J)) :=
          add_le_add_left h15 _
      _ = _ := by rw [hL]; ring

end HearingTetrahedra.InsertionGerm
