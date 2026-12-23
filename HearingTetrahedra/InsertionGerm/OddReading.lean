import HearingTetrahedra.BridgeGerm.BlockExpansion

/-!
# Values of the odd readings

A function that is approximated on every dyadic range by a polynomial in the inverse square root,
whose coefficients of odd index are prescribed and converge, has these limits as its readings of odd
index.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeCoefficient

/-- Approximation by a polynomial in the mesh with prescribed coefficients of odd index. -/
def OddApprox (J m : ℕ) (Λ : ℝ) (τ : ℕ → ℝ) (u : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℝ, (∀ j ∈ range (J + 1), |p j| ≤ Λ) ∧
    (∀ n, 2 * n + 1 ∈ range (J + 1) → p (2 * n + 1) = τ n) ∧ ∀ N, InBlock J m N →
      |u N - ∑ j ∈ range (J + 1), p j * mesh N ^ j| ≤ Λ * mesh N ^ (J + 1)

variable {J m : ℕ} {Λ Λ' : ℝ} {u v : ℕ → ℝ} {τ τ' : ℕ → ℝ}

/-- Changing the function by an error of higher order. -/
theorem OddApprox.of_close (h : OddApprox J m Λ τ v) (hΛ : 0 ≤ Λ')
    (huv : ∀ N, InBlock J m N → |u N - v N| ≤ Λ' * mesh N ^ (J + 1)) :
    OddApprox J m (Λ + Λ') τ u := by
  obtain ⟨p, hp, hτ, h1⟩ := h
  refine ⟨p, fun j hj => (hp j hj).trans (by linarith), hτ, fun N hN => ?_⟩
  rw [show u N - ∑ j ∈ range (J + 1), p j * mesh N ^ j =
    (v N - ∑ j ∈ range (J + 1), p j * mesh N ^ j) + (u N - v N) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1 N hN) (huv N hN))

/-- Multiples. -/
theorem OddApprox.const_mul (h : OddApprox J m Λ τ u) (c : ℝ) :
    OddApprox J m (|c| * Λ) (fun n => c * τ n) fun N => c * u N := by
  obtain ⟨p, hp, hτ, h1⟩ := h
  refine ⟨fun j => c * p j, fun j hj => ?_, fun n hn => congrArg (c * ·) (hτ n hn), fun N hN => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hp j hj) (abs_nonneg c)
  · have h2 : c * u N - ∑ j ∈ range (J + 1), c * p j * mesh N ^ j =
        c * (u N - ∑ j ∈ range (J + 1), p j * mesh N ^ j) := by
      rw [mul_sub, Finset.mul_sum]
      simp only [mul_assoc]
    rw [h2, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 N hN) (abs_nonneg c)

/-- Finite sums. -/
theorem oddApprox_sum {ι : Type*} (s : Finset ι) {Λ : ι → ℝ} {τ : ι → ℕ → ℝ} {u : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, OddApprox J m (Λ i) (τ i) (u i)) :
    OddApprox J m (∑ i ∈ s, Λ i) (fun n => ∑ i ∈ s, τ i n) fun N => ∑ i ∈ s, u i N := by
  classical
  choose! p hp hτ h1 using h
  refine ⟨fun j => ∑ i ∈ s, p i j, fun j hj => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => hp i hi j hj), fun n hn => Finset.sum_congr rfl fun i hi =>
      hτ i hi n hn, fun N hN => ?_⟩
  have h2 : ∑ i ∈ s, u i N - ∑ j ∈ range (J + 1), (∑ i ∈ s, p i j) * mesh N ^ j =
      ∑ i ∈ s, (u i N - ∑ j ∈ range (J + 1), p i j * mesh N ^ j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := s)]
    simp only [Finset.sum_mul]
  rw [h2, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h1 i hi N hN)

/-- Sums of two functions. -/
theorem OddApprox.add (h : OddApprox J m Λ τ u) (h' : OddApprox J m Λ' τ' v) :
    OddApprox J m (Λ + Λ') (fun n => τ n + τ' n) fun N => u N + v N := by
  have h1 := oddApprox_sum (Finset.univ : Finset (Fin 2)) (Λ := ![Λ, Λ']) (u := ![u, v])
    (τ := ![τ, τ']) (J := J) (m := m) fun i _ => by
      refine Fin.cases h (fun i => ?_) i
      have : i = 0 := Subsingleton.elim _ _
      subst this
      exact h'
  simpa [Fin.sum_univ_two] using h1

/-- A sequence with all its readings differs from its expansion by a term of smaller order. -/
theorem tendsto_reading_error {u c : ℕ → ℝ} {J : ℕ}
    (h : Tendsto (residual (fun k => u (k + 1)) c J) atTop (𝓝 (c J))) :
    Tendsto (fun N : ℕ => √(N : ℝ) ^ J * (u N - ∑ j ∈ range (J + 1), c j * mesh N ^ j)) atTop
      (𝓝 0) := by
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

/-- **Values of the odd readings.** -/
theorem odd_reading_eq {u c : ℕ → ℝ}
    (hc : ∀ j, Tendsto (residual (fun k => u (k + 1)) c j) atTop (𝓝 (c j))) {n : ℕ}
    {Λ : ℕ → ℝ} (hΛ : Moderate Λ) {τ : ℕ → ℕ → ℝ} {l : ℝ}
    (hτ : Tendsto (fun m => τ m n) atTop (𝓝 l))
    (h : ∀ᶠ m in atTop, OddApprox (2 * n + 1) m (Λ m) (τ m) u) : c (2 * n + 1) = l := by
  set J := 2 * n + 1 with hJ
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
  refine tendsto_nhds_unique (f := fun _ : ℕ => c J) (l := atTop) tendsto_const_nhds
    (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  have hε' : 0 < ε / (4 * (K + 1)) := by positivity
  have herr := Metric.tendsto_atTop.mp (tendsto_reading_error (hc J)) _ hε'
  obtain ⟨N₀, hN₀⟩ := herr
  have hpow : Tendsto (fun m : ℕ => 2 ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h5 : ∀ᶠ m in atTop, |c J - τ m n| ≤ ε / 2 := by
    filter_upwards [h, hpow.eventually_ge_atTop N₀, hsmall.eventually (gt_mem_nhds hε')]
      with m h1 h2 h3
    obtain ⟨p, -, hp, h4⟩ := h1
    have hmem : J ∈ range (J + 1) := Finset.self_mem_range_succ J
    rw [← hp n hmem]
    have h6 := hcoef (fun j => (c j - p j) * q ^ (2 * m * j))
      ((B * q ^ m + ε / (4 * (K + 1))) * q ^ (2 * m * J)) (by positivity) (fun i => ?_) (Fin.last J)
    · simp only [Fin.val_last] at h6
      rw [abs_mul, abs_of_pos (pow_pos hq0 _), ← mul_assoc] at h6
      have h7 := le_of_mul_le_mul_right h6 (pow_pos hq0 _)
      refine h7.trans ?_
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
      have h15 : ∑ j : Fin (J + 1), (c j - p j) * q ^ (2 * m * (j : ℕ)) * z i ^ (j : ℕ) =
          (u N - ∑ j ∈ range (J + 1), p j * mesh N ^ j) -
            (u N - ∑ j ∈ range (J + 1), c j * mesh N ^ j) := by
        rw [Finset.sum_range, Finset.sum_range, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hmesh, mul_pow, ← pow_mul]
        ring
      rw [h15, add_mul]
      exact (abs_sub _ _).trans (add_le_add (h9.trans h13)
        (h11.trans (mul_le_mul_of_nonneg_left h12 hε'.le)))
  filter_upwards [h5, Metric.tendsto_nhds.mp hτ (ε / 2) (half_pos hε)] with m h6 h7
  rw [Real.dist_eq] at h7 ⊢
  calc |c J - l| = |(c J - τ m n) + (τ m n - l)| := by ring_nf
    _ < ε / 2 + ε / 2 := (abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt h6 h7)
    _ = ε := add_halves ε

end HearingTetrahedra.InsertionGerm
