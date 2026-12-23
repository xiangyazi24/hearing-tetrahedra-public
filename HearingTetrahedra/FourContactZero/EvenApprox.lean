import HearingTetrahedra.BridgeGerm.BlockTail
import HearingTetrahedra.BridgeGerm.ExponentLattice

/-!
# Approximation by constants with quadratic error

On a dyadic range of lengths a function of the length is approximated by one constant, with an error of
the order of the square of the mesh.  If the constants in the errors grow at most like a power of the
index of the range, the first coefficient of the expansion in the mesh vanishes.  The approximating
constants of different ranges need not be compared.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace HearingTetrahedra.FourContactZero

open BridgeGerm

/-- Approximation by a constant with quadratic error on a dyadic range. -/
def EvenApprox (m : ℕ) (Λ : ℝ) (u : ℕ → ℝ) : Prop :=
  ∃ p : ℝ, |p| ≤ Λ ∧ ∀ N, InBlock 1 m N → |u N - p| ≤ Λ * mesh N ^ 2

variable {m : ℕ} {Λ Λ' : ℝ} {u v : ℕ → ℝ}

/-- The constant is nonnegative. -/
theorem EvenApprox.nonneg (h : EvenApprox m Λ u) : 0 ≤ Λ := by
  obtain ⟨p, hp, -⟩ := h
  exact (abs_nonneg p).trans hp

/-- Changing the function by a quadratic error. -/
theorem EvenApprox.of_close (h : EvenApprox m Λ v) (hΛ : 0 ≤ Λ')
    (huv : ∀ N, InBlock 1 m N → |u N - v N| ≤ Λ' * mesh N ^ 2) : EvenApprox m (Λ + Λ') u := by
  obtain ⟨p, hp, h1⟩ := h
  refine ⟨p, hp.trans (by linarith), fun N hN => ?_⟩
  rw [show u N - p = (v N - p) + (u N - v N) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1 N hN) (huv N hN))

/-- Functions that agree on the range. -/
theorem EvenApprox.congr (h : EvenApprox m Λ v) (huv : ∀ N, InBlock 1 m N → u N = v N) :
    EvenApprox m Λ u := by
  obtain ⟨p, hp, h1⟩ := h
  exact ⟨p, hp, fun N hN => by rw [huv N hN]; exact h1 N hN⟩

/-- Finite sums. -/
theorem evenApprox_sum {ι : Type*} (s : Finset ι) {Λ : ι → ℝ} {u : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, EvenApprox m (Λ i) (u i)) :
    EvenApprox m (∑ i ∈ s, Λ i) fun N => ∑ i ∈ s, u i N := by
  classical
  choose! p hp h1 using h
  refine ⟨∑ i ∈ s, p i, (abs_sum_le_sum_abs _ _).trans (sum_le_sum hp), fun N hN => ?_⟩
  rw [← sum_sub_distrib, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h1 i hi N hN)

/-- Approximated functions are bounded on the range. -/
theorem EvenApprox.abs_le (h : EvenApprox m Λ u) {N : ℕ} (hN : InBlock 1 m N) : |u N| ≤ 2 * Λ := by
  have h0 := h.nonneg
  obtain ⟨p, hp, h1⟩ := h
  have h2 := (h1 N hN).trans (mul_le_of_le_one_right h0
    (pow_le_one₀ (mesh_nonneg N) (mesh_le_one N)))
  calc |u N| = |(u N - p) + p| := by rw [sub_add_cancel]
    _ ≤ Λ + Λ := (abs_add_le _ _).trans (add_le_add h2 hp)
    _ = 2 * Λ := by ring

/-- Products. -/
theorem EvenApprox.mul (h : EvenApprox m Λ u) (h' : EvenApprox m Λ' v) :
    EvenApprox m (3 * (Λ * Λ')) fun N => u N * v N := by
  have h0 := h.nonneg
  have h0' := h'.nonneg
  have hu := fun N hN => h.abs_le (N := N) hN
  obtain ⟨p, hp, h1⟩ := h
  obtain ⟨q, hq, h2⟩ := h'
  have hΛ : 0 ≤ Λ * Λ' := mul_nonneg h0 h0'
  refine ⟨p * q, ?_, fun N hN => ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul hp hq (abs_nonneg _) h0).trans (by linarith)
  · rw [show u N * v N - p * q = u N * (v N - q) + (u N - p) * q by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |u N| * |v N - q| + |u N - p| * |q| ≤
          2 * Λ * (Λ' * mesh N ^ 2) + Λ * mesh N ^ 2 * Λ' :=
          add_le_add (mul_le_mul (hu N hN) (h2 N hN) (abs_nonneg _) (by positivity))
            (mul_le_mul (h1 N hN) hq (abs_nonneg _) (by positivity))
      _ = _ := by ring

/-- The mesh of a length is half the mesh of a quarter of the length. -/
theorem mesh_four_mul (N : ℕ) : mesh (4 * N) = mesh N / 2 := by
  have h : √((4 * N : ℕ) : ℝ) = 2 * √(N : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [mesh, mesh, h, mul_inv]
  ring

/-- **The first coefficient vanishes.**  If a sequence with a limit and a first correction of the order of the
mesh is approximated by constants with quadratic errors on all large dyadic ranges, the first correction is
zero. -/
theorem first_coefficient_eq_zero {u : ℕ → ℝ} {c₀ c₁ : ℝ} {Λ : ℕ → ℝ} {m₀ : ℕ} (hΛ : Moderate Λ)
    (h : ∀ m ≥ m₀, EvenApprox m (Λ m) u)
    (hu : Tendsto (fun k : ℕ => √((k : ℝ) + 1) * (u (k + 1) - c₀)) atTop (𝓝 c₁)) : c₁ = 0 := by
  have hu' : Tendsto (fun N : ℕ => √(N : ℝ) * (u N - c₀)) atTop (𝓝 c₁) := by
    refine (tendsto_add_atTop_iff_nat 1).mp (hu.congr fun k => ?_)
    push_cast
    rfl
  have h1 : Tendsto (fun m : ℕ => 2 ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h2 : Tendsto (fun m : ℕ => 4 * 2 ^ m) atTop atTop :=
    tendsto_atTop_mono (fun m => by omega) h1
  have h3 := (hu'.comp h1).sub ((hu'.comp h2).div_const 2)
  have h4 : Tendsto (fun m : ℕ => 2 * (|Λ m| * mesh (2 ^ m))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m₁, hm₁⟩ := hΛ.eventually_mesh_le 1 (by positivity : 0 < ε / 4)
    refine ⟨m₁, fun m hm => ?_⟩
    have h5 := hm₁ m hm (2 ^ m) ⟨le_rfl, by omega⟩
    have h6 : 0 ≤ |Λ m| * mesh (2 ^ m) := mul_nonneg (abs_nonneg _) (mesh_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    linarith
  have h5 : Tendsto (fun m : ℕ => √((2 ^ m : ℕ) : ℝ) * (u (2 ^ m) - c₀) -
      √((4 * 2 ^ m : ℕ) : ℝ) * (u (4 * 2 ^ m) - c₀) / 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨m₀, fun m hm => ?_⟩) h4
    obtain ⟨p, -, hp⟩ := h m hm
    have hN1 : InBlock 1 m (2 ^ m) := ⟨le_rfl, by omega⟩
    have hN2 : InBlock 1 m (4 * 2 ^ m) := ⟨by omega, by omega⟩
    have k1 := hp _ hN1
    have k2 := hp _ hN2
    have hpos : 0 < 2 ^ m := pow_pos two_pos m
    have hr : √((4 * 2 ^ m : ℕ) : ℝ) = 2 * √((2 ^ m : ℕ) : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hx := mesh_pos hpos
    have hxr : √((2 ^ m : ℕ) : ℝ) * mesh (2 ^ m) = 1 := by
      rw [mesh]
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by exact_mod_cast hpos)).ne'
    have hr0 := Real.sqrt_nonneg ((2 ^ m : ℕ) : ℝ)
    rw [mesh_four_mul] at k2
    rw [hr, Real.norm_eq_abs, show √((2 ^ m : ℕ) : ℝ) * (u (2 ^ m) - c₀) -
      2 * √((2 ^ m : ℕ) : ℝ) * (u (4 * 2 ^ m) - c₀) / 2 =
        √((2 ^ m : ℕ) : ℝ) * ((u (2 ^ m) - p) - (u (4 * 2 ^ m) - p)) by ring, abs_mul,
      abs_of_nonneg hr0]
    have h6 : Λ m ≤ |Λ m| := le_abs_self _
    have h7 : |(u (2 ^ m) - p) - (u (4 * 2 ^ m) - p)| ≤ 2 * (|Λ m| * mesh (2 ^ m) ^ 2) := by
      refine (abs_sub _ _).trans ?_
      have h8 : Λ m * mesh (2 ^ m) ^ 2 ≤ |Λ m| * mesh (2 ^ m) ^ 2 := by gcongr
      have h9 : Λ m * (mesh (2 ^ m) / 2) ^ 2 ≤ |Λ m| * mesh (2 ^ m) ^ 2 := by
        calc Λ m * (mesh (2 ^ m) / 2) ^ 2 ≤ |Λ m| * (mesh (2 ^ m) / 2) ^ 2 := by gcongr
          _ ≤ |Λ m| * mesh (2 ^ m) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            nlinarith
      linarith
    calc √((2 ^ m : ℕ) : ℝ) * |(u (2 ^ m) - p) - (u (4 * 2 ^ m) - p)| ≤
          √((2 ^ m : ℕ) : ℝ) * (2 * (|Λ m| * mesh (2 ^ m) ^ 2)) := by gcongr
      _ = 2 * (|Λ m| * mesh (2 ^ m)) * (√((2 ^ m : ℕ) : ℝ) * mesh (2 ^ m)) := by ring
      _ = _ := by rw [hxr, mul_one]
  have h6 := tendsto_nhds_unique h3 h5
  linarith

end HearingTetrahedra.FourContactZero
