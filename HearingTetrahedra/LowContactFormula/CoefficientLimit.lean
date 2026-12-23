import HearingTetrahedra.BridgeGerm.BlockExpansion

/-!
# Coefficients of local expansions converge

A sequence with an expansion in the inverse square root of the length is also
approximated on every dyadic range by a polynomial with its own coefficients.
If the errors have moderate constants, these coefficients converge to the
coefficients of the expansion.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeGerm BridgeCoefficient

/-- The coefficients `c` give an expansion of the sequence through the order `J`. -/
def ExpandsThrough (u c : ℕ → ℝ) (J : ℕ) : Prop :=
  Tendsto (fun N : ℕ => √(N : ℝ) ^ J * (u N - ∑ j ∈ range (J + 1), c j * mesh N ^ j)) atTop (𝓝 0)

/-- A sequence with all its readings has an expansion. -/
theorem expandsThrough_of_reading {u c : ℕ → ℝ} {J : ℕ}
    (h : Tendsto (residual (fun k => u (k + 1)) c J) atTop (𝓝 (c J))) : ExpandsThrough u c J := by
  unfold ExpandsThrough
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := h.sub_const (c J)
  rw [sub_self] at h1
  refine h1.congr fun k => ?_
  have h0 : √((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : √((k : ℝ) + 1) ^ J * (√((k : ℝ) + 1))⁻¹ ^ J = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  rw [residual_eq, Finset.sum_range_succ]
  simp only [mesh, Nat.cast_add, Nat.cast_one]
  linear_combination c J * h2

/-- An error of the next order gives an expansion. -/
theorem expandsThrough_of_bound {u c : ℕ → ℝ} {J : ℕ} {C : ℝ}
    (h : ∀ᶠ N in atTop, |u N - ∑ j ∈ range (J + 1), c j * mesh N ^ j| ≤ C * mesh N ^ (J + 1)) :
    ExpandsThrough u c J := by
  have hm : Tendsto mesh atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hz : Tendsto (fun N => C * mesh N) atTop (𝓝 0) := by simpa using hm.const_mul C
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [h, eventually_gt_atTop 0] with N hN h0
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h0)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hs J)]
  refine (mul_le_mul_of_nonneg_left hN (pow_pos hs J).le).trans (le_of_eq ?_)
  have h1 : √(N : ℝ) ^ J * mesh N ^ J = 1 := by
    rw [mesh, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow]
  rw [pow_succ]
  linear_combination C * mesh N * h1

/-- **Convergence of the last coefficient.** -/
theorem tendsto_coefficient {u c : ℕ → ℝ} {J : ℕ} (hc : ExpandsThrough u c J) {Λ : ℕ → ℝ}
    (hΛ : Moderate Λ) {p : ℕ → ℕ → ℝ}
    (h : ∀ᶠ m in atTop, ∀ N, InBlock J m N →
      |u N - ∑ j ∈ range (J + 1), p m j * mesh N ^ j| ≤ Λ m * mesh N ^ (J + 1)) :
    Tendsto (fun m => p m J) atTop (𝓝 (c J)) := by
  set q := dyadicRoot
  have hq0 : 0 < q := dyadicRoot_pos
  let z : Fin (J + 1) → ℝ := fun i => (√((i : ℕ) + 2 : ℝ))⁻¹
  have hz : Function.Injective z := by
    intro i j hij
    have h1 : √((i : ℕ) + 2 : ℝ) = √((j : ℕ) + 2 : ℝ) := inv_injective hij
    rw [Real.sqrt_inj (by positivity) (by positivity)] at h1
    exact Fin.ext (by exact_mod_cast add_right_cancel h1)
  obtain ⟨K, hK, hcoef⟩ := exists_coefficient_bound hz
  obtain ⟨B, hB, hB1⟩ := hΛ.exists_mul_pow_le hq0.le dyadicRoot_lt_one
  have hsmall : Tendsto (fun m : ℕ => B * q ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le dyadicRoot_lt_one).const_mul B
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε / (4 * (K + 1)) := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hc _ hε'
  have hpow : Tendsto (fun m : ℕ => 2 ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [h, hpow.eventually_ge_atTop N₀, hsmall.eventually (gt_mem_nhds hε')]
    with m h4 h2 h3
  have h6 := hcoef (fun j => (c j - p m j) * q ^ (2 * m * j))
    ((B * q ^ m + ε / (4 * (K + 1))) * q ^ (2 * m * J)) (by positivity) (fun i => ?_) (Fin.last J)
  · simp only [Fin.val_last] at h6
    rw [abs_mul, abs_of_pos (pow_pos hq0 _), ← mul_assoc] at h6
    have h7 := le_of_mul_le_mul_right h6 (pow_pos hq0 _)
    rw [Real.dist_eq, abs_sub_comm]
    refine (h7.trans ?_).trans_lt (half_lt_self hε)
    calc K * (B * q ^ m + ε / (4 * (K + 1))) ≤ (K + 1) * (2 * (ε / (4 * (K + 1)))) := by
          refine mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = ε / 2 := by field_simp; ring
  · set N := ((i : ℕ) + 2) * 2 ^ m
    have hi := i.2
    have h8 : 2 ^ m ≤ N := Nat.le_mul_of_pos_left _ (by omega)
    have hin : InBlock J m N := ⟨h8, Nat.mul_le_mul_right _ (by omega)⟩
    have hN0 : 0 < N := (pow_pos two_pos m).trans_le h8
    have hmesh : mesh N = q ^ (2 * m) * z i := by
      rw [← inv_sqrt_mul_two_pow, mesh]
      simp [N]
    have h9 := h4 N hin
    have h10 := hN₀ N (h2.trans h8)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity)] at h10
    have hs : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN0)
    have h11 : |u N - ∑ j ∈ range (J + 1), c j * mesh N ^ j| ≤
        ε / (4 * (K + 1)) * mesh N ^ J := by
      rw [mesh, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs J), mul_comm]
      exact h10.le
    have hm1 := mesh_le_dyadicRoot h8
    have h12 : mesh N ^ J ≤ q ^ (2 * m * J) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (mesh_nonneg N) hm1 J
    have h13 : Λ m * mesh N ^ (J + 1) ≤ B * q ^ m * q ^ (2 * m * J) := by
      have h14 : mesh N ^ (J + 1) ≤ q ^ m * q ^ m * q ^ (2 * m * J) := by
        rw [pow_succ, mul_comm, ← pow_add, ← two_mul]
        exact mul_le_mul hm1 h12 (pow_nonneg (mesh_nonneg N) _) (by positivity)
      calc Λ m * mesh N ^ (J + 1) ≤ |Λ m| * (q ^ m * q ^ m * q ^ (2 * m * J)) :=
            mul_le_mul (le_abs_self _) h14 (pow_nonneg (mesh_nonneg N) _) (abs_nonneg _)
        _ = |Λ m| * q ^ m * (q ^ m * q ^ (2 * m * J)) := by ring
        _ ≤ B * (q ^ m * q ^ (2 * m * J)) := mul_le_mul_of_nonneg_right (hB1 m) (by positivity)
        _ = _ := by ring
    have h15 : ∑ j : Fin (J + 1), (c j - p m j) * q ^ (2 * m * (j : ℕ)) * z i ^ (j : ℕ) =
        (u N - ∑ j ∈ range (J + 1), p m j * mesh N ^ j) -
          (u N - ∑ j ∈ range (J + 1), c j * mesh N ^ j) := by
      rw [Finset.sum_range, Finset.sum_range, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmesh, mul_pow, ← pow_mul]
      ring
    rw [h15, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h9.trans h13)
      (h11.trans (mul_le_mul_of_nonneg_left h12 hε'.le)))

end HearingTetrahedra.LowContactFormula
