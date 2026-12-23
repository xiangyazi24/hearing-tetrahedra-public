import HearingTetrahedra.HeatTrace.MomentCoefficient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Asymptotic expansions from local polynomial approximations

Suppose that on every dyadic range of the index a sequence is approximated by a polynomial in the
inverse square root of the index, with coefficients that may depend on the range, and that the
error is smaller than the last retained power.  Then the coefficients converge and the sequence has
one asymptotic expansion.  No information on the size of the local coefficients is needed.
-/

noncomputable section

open Filter
open scoped Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeCoefficient

/-- A polynomial with small values at fixed distinct points has small coefficients. -/
theorem exists_coefficient_bound {J : ℕ} {z : Fin (J + 1) → ℝ} (hz : Function.Injective z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Fin (J + 1) → ℝ) (e : ℝ), 0 ≤ e →
      (∀ i, |∑ j, p j * z i ^ (j : ℕ)| ≤ e) → ∀ j, |p j| ≤ K * e := by
  let L : (Fin (J + 1) → ℝ) →ₗ[ℝ] (Fin (J + 1) → ℝ) := (Matrix.vandermonde z).mulVecLin
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    refine Matrix.mulVec_injective_of_isUnit ?_
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  obtain ⟨K, _, hK⟩ := L.exists_antilipschitzWith hL
  refine ⟨K, K.2, fun p e he h j => ?_⟩
  have h1 := hK.le_mul_dist p 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h1
  have h2 : ‖L p‖ ≤ e := (pi_norm_le_iff_of_nonneg he).mpr fun i => by
    have h3 : L p i = ∑ j, p j * z i ^ (j : ℕ) := by
      change ∑ j, Matrix.vandermonde z i j * p j = _
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.vandermonde_apply, mul_comm]
    rw [h3, Real.norm_eq_abs]
    exact h i
  exact (norm_le_pi_norm p j).trans (h1.trans (mul_le_mul_of_nonneg_left h2 K.2))

/-- The fourth root of one half. -/
def dyadicRoot : ℝ := √(√(1 / 2))

/-- The fourth root of one half is positive. -/
theorem dyadicRoot_pos : 0 < dyadicRoot := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

/-- The fourth root of one half is less than one. -/
theorem dyadicRoot_lt_one : dyadicRoot < 1 := by
  have h : √(1 / 2 : ℝ) < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num)
  exact (Real.sqrt_lt' one_pos).mpr (by simpa using h)

/-- The inverse square root of a multiple of a power of two. -/
theorem inv_sqrt_mul_two_pow (r : ℝ) (m : ℕ) :
    (√(r * 2 ^ m))⁻¹ = dyadicRoot ^ (2 * m) * (√r)⁻¹ := by
  have h1 : dyadicRoot ^ 2 = √(1 / 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : √((2 : ℝ) ^ m) = √2 ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [Real.sqrt_mul' _ (by positivity), mul_inv, h2, pow_mul, h1, Real.sqrt_div zero_le_one,
    Real.sqrt_one, one_div, inv_pow, mul_comm]

/-- The local approximation through one order. -/
def LocallyPolynomial (u : ℕ → ℝ) (J : ℕ) : Prop :=
  ∃ (C : ℝ) (m₀ : ℕ), ∀ m ≥ m₀, ∃ p : Fin (J + 1) → ℝ, ∀ N : ℕ, 2 ^ m ≤ N → N ≤ (J + 4) * 2 ^ m →
    |u N - ∑ j, p j * (√(N : ℝ))⁻¹ ^ (j : ℕ)| ≤ C * dyadicRoot ^ ((2 * J + 1) * m)

/-- Local approximations through one order combine to one approximation. -/
theorem LocallyPolynomial.exists_coefficients {u : ℕ → ℝ} {J : ℕ} (h : LocallyPolynomial u J) :
    ∃ (c : Fin (J + 1) → ℝ) (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ m ≥ m₀, ∀ N : ℕ, 2 ^ m ≤ N →
      N ≤ 2 * 2 ^ m → |u N - ∑ j, c j * (√(N : ℝ))⁻¹ ^ (j : ℕ)| ≤
        C * dyadicRoot ^ ((2 * J + 1) * m) := by
  obtain ⟨C₀, m₀, h⟩ := h
  set q := dyadicRoot with hq
  have hq0 : 0 < q := dyadicRoot_pos
  have hq1 : q < 1 := dyadicRoot_lt_one
  choose! p hp using h
  let C := |C₀|
  have hC : 0 ≤ C := abs_nonneg _
  have hp' : ∀ m ≥ m₀, ∀ N : ℕ, 2 ^ m ≤ N → N ≤ (J + 4) * 2 ^ m →
      |u N - ∑ j, p m j * (√(N : ℝ))⁻¹ ^ (j : ℕ)| ≤ C * q ^ ((2 * J + 1) * m) :=
    fun m hm N h1 h2 => (hp m hm N h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  let z : Fin (J + 1) → ℝ := fun i => (√((i : ℕ) + 2 : ℝ))⁻¹
  have hz : Function.Injective z := by
    intro i j hij
    have h1 : √((i : ℕ) + 2 : ℝ) = √((j : ℕ) + 2 : ℝ) := inv_injective hij
    rw [Real.sqrt_inj (by positivity) (by positivity)] at h1
    exact Fin.ext (by exact_mod_cast add_right_cancel h1)
  obtain ⟨K, hK, hcoef⟩ := exists_coefficient_bound hz
  have hdiff (m : ℕ) (hm : m₀ ≤ m) (j : Fin (J + 1)) :
      |p m j - p (m + 1) j| ≤ 2 * K * C * q ^ ((2 * (J - j) + 1) * m) := by
    have h1 := hcoef (fun j => (p m j - p (m + 1) j) * q ^ (2 * m * j))
      (2 * C * q ^ ((2 * J + 1) * m)) (by positivity) (fun i => ?_) j
    · rw [abs_mul, abs_of_pos (pow_pos hq0 _)] at h1
      have h2 : (2 * J + 1) * m = (2 * (J - j) + 1) * m + 2 * m * j := by
        have h3 : J = (J - j) + j := (Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.2)).symm
        conv_lhs => rw [h3]
        ring
      rw [h2, pow_add] at h1
      have h4 : 0 < q ^ (2 * m * (j : ℕ)) := pow_pos hq0 _
      refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) h4
      ring
    · have hi := i.2
      have h2 : (((i : ℕ) + 2) * 2 ^ m : ℕ) ≤ (J + 4) * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 ^ m ≤ ((i : ℕ) + 2) * 2 ^ m := Nat.le_mul_of_pos_left _ (by omega)
      have h4 : 2 ^ (m + 1) ≤ ((i : ℕ) + 2) * 2 ^ m := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)
      have h5 : ((i : ℕ) + 2) * 2 ^ m ≤ (J + 4) * 2 ^ (m + 1) := h2.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.le_succ m)))
      have k1 := hp' m hm _ h3 h2
      have k2 := hp' (m + 1) (by omega) _ h4 h5
      have k3 : q ^ ((2 * J + 1) * (m + 1)) ≤ q ^ ((2 * J + 1) * m) :=
        pow_le_pow_of_le_one hq0.le hq1.le (Nat.mul_le_mul_left _ (Nat.le_succ m))
      have k4 := mul_le_mul_of_nonneg_left k3 hC
      have k5 : (√((((i : ℕ) + 2) * 2 ^ m : ℕ) : ℝ))⁻¹ = q ^ (2 * m) * z i := by
        push_cast
        exact inv_sqrt_mul_two_pow _ m
      rw [k5] at k1 k2
      have k6 : ∑ j, (p m j - p (m + 1) j) * q ^ (2 * m * (j : ℕ)) * z i ^ (j : ℕ) =
          ∑ j, p m j * (q ^ (2 * m) * z i) ^ (j : ℕ) -
            ∑ j, p (m + 1) j * (q ^ (2 * m) * z i) ^ (j : ℕ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← pow_mul]
        ring
      rw [k6]
      rw [abs_le] at k1 k2 ⊢
      constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  have hlim (j : Fin (J + 1)) : ∃ c : ℝ, ∀ m ≥ m₀,
      |p m j - c| ≤ 2 * K * C / (1 - q) * q ^ ((2 * (J - j) + 1) * m) := by
    set e := 2 * (J - (j : ℕ)) + 1 with he
    have hqe1 : q ^ e ≤ q := by
      calc q ^ e ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
        _ = q := pow_one q
    have hgeo : ∀ k, dist (p (m₀ + k) j) (p (m₀ + (k + 1)) j) ≤
        2 * K * C * q ^ (e * m₀) * (q ^ e) ^ k := by
      intro k
      rw [Real.dist_eq]
      refine (hdiff (m₀ + k) (by omega) j).trans (le_of_eq ?_)
      rw [mul_add, pow_add, pow_mul q e k]
      ring
    have hqe : q ^ e < 1 := hqe1.trans_lt hq1
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hqe hgeo)
    refine ⟨c, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 := dist_le_of_le_geometric_of_tendsto _ _ hqe hgeo hc k
    rw [Real.dist_eq] at h1
    refine h1.trans ?_
    have h2 : 2 * K * C * q ^ (e * m₀) * (q ^ e) ^ k = 2 * K * C * q ^ (e * (m₀ + k)) := by
      rw [mul_add, pow_add q (e * m₀), pow_mul q e k]
      ring
    rw [h2, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  choose c hc using hlim
  refine ⟨c, C + ∑ _j : Fin (J + 1), 2 * K * C / (1 - q), m₀, ?_, fun m hm N h1 h2 => ?_⟩
  · have : 0 < 1 - q := by linarith
    exact add_nonneg hC (Finset.sum_nonneg fun _ _ => div_nonneg (by positivity) this.le)
  have hx : (√(N : ℝ))⁻¹ ≤ q ^ (2 * m) := by
    have h3 := inv_sqrt_mul_two_pow 1 m
    rw [one_mul, Real.sqrt_one, inv_one, mul_one] at h3
    rw [← h3]
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
    exact_mod_cast h1
  have hx0 : 0 ≤ (√(N : ℝ))⁻¹ := by positivity
  have h3 := hp' m hm N h1 (h2.trans (Nat.mul_le_mul_right _ (by omega)))
  have h4 : |∑ j, (p m j - c j) * (√(N : ℝ))⁻¹ ^ (j : ℕ)| ≤
      ∑ _j : Fin (J + 1), 2 * K * C / (1 - q) * q ^ ((2 * J + 1) * m) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
    have h5 : (2 * J + 1) * m = (2 * (J - j) + 1) * m + 2 * m * j := by
      have h6 : J = (J - j) + j := (Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.2)).symm
      conv_lhs => rw [h6]
      ring
    rw [h5, pow_add, ← mul_assoc, pow_mul q (2 * m)]
    have h7 : 0 < 1 - q := by linarith
    exact mul_le_mul (hc j m hm) (pow_le_pow_left₀ hx0 hx _) (pow_nonneg hx0 _) (by positivity)
  have h5 : u N - ∑ j, c j * (√(N : ℝ))⁻¹ ^ (j : ℕ) =
      (u N - ∑ j, p m j * (√(N : ℝ))⁻¹ ^ (j : ℕ)) +
        ∑ j, (p m j - c j) * (√(N : ℝ))⁻¹ ^ (j : ℕ) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [h5, add_mul, Finset.sum_mul]
  exact (abs_add_le _ _).trans (add_le_add h3 h4)

/-- The iterated residual in closed form. -/
theorem residual_eq (u c : ℕ → ℝ) (j k : ℕ) : BridgeCoefficient.residual u c j k =
    √((k : ℝ) + 1) ^ j * (u k - ∑ i ∈ Finset.range j, c i * (√((k : ℝ) + 1))⁻¹ ^ i) := by
  have h0 : √((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  induction j with
  | zero => simp [BridgeCoefficient.residual]
  | succ j ih =>
    change √((k : ℝ) + 1) * (BridgeCoefficient.residual u c j k - c j) = _
    rw [ih, Finset.sum_range_succ, pow_succ]
    have h1 : √((k : ℝ) + 1) ^ j * (√((k : ℝ) + 1))⁻¹ ^ j = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
    linear_combination (√((k : ℝ) + 1) * c j) * h1

/-- One approximation through an order gives the readings through that order. -/
theorem LocallyPolynomial.exists_through {u : ℕ → ℝ} {J : ℕ} (h : LocallyPolynomial u J) :
    ∃ c : ℕ → ℝ, Through (fun k => u (k + 1)) c J := by
  obtain ⟨c, C, m₀, hC, h⟩ := h.exists_coefficients
  have hq0 := dyadicRoot_pos
  have hq1 := dyadicRoot_lt_one
  let c' : ℕ → ℝ := fun j => if hj : j < J + 1 then c ⟨j, hj⟩ else 0
  refine ⟨c', fun j hj => ?_⟩
  have hs : Tendsto (fun k : ℕ => √((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hinv : Tendsto (fun k : ℕ => (√((k : ℝ) + 1))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hlog : Tendsto (fun k : ℕ => Nat.log 2 (k + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 ^ b, fun k hk =>
      Nat.le_log_of_pow_le one_lt_two (hk.trans (Nat.le_succ k))⟩
  have herr : Tendsto (fun k : ℕ => √((k : ℝ) + 1) ^ j *
      (u (k + 1) - ∑ i ∈ Finset.range (J + 1), c' i * (√((k : ℝ) + 1))⁻¹ ^ i)) atTop (𝓝 0) := by
    have hb : Tendsto (fun k : ℕ => √2 ^ J * C * dyadicRoot ^ Nat.log 2 (k + 1)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp hlog).const_mul (√2 ^ J * C)
      simpa using this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hlog.eventually_ge_atTop m₀] with k hk
    set m := Nat.log 2 (k + 1)
    have h1 : 2 ^ m ≤ k + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
    have h2 : k + 1 ≤ 2 * 2 ^ m := by
      have := Nat.lt_pow_succ_log_self one_lt_two (k + 1)
      rw [pow_succ, mul_comm] at this
      exact this.le
    have h3 := h m hk (k + 1) h1 h2
    have h4 : ∑ i ∈ Finset.range (J + 1), c' i * (√((k : ℝ) + 1))⁻¹ ^ i =
        ∑ i : Fin (J + 1), c i * (√((k + 1 : ℕ) : ℝ))⁻¹ ^ (i : ℕ) := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c', i.2, dif_pos, Nat.cast_add, Nat.cast_one]
    have h5 : 1 ≤ √((k : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith [k.cast_nonneg (α := ℝ)])
    have h6 : √((k : ℝ) + 1) * dyadicRoot ^ (2 * m) ≤ √2 := by
      have h7 := inv_sqrt_mul_two_pow 1 m
      rw [one_mul, Real.sqrt_one, inv_one, mul_one] at h7
      rw [← h7, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity)),
        ← Real.sqrt_mul zero_le_two]
      refine Real.sqrt_le_sqrt ?_
      exact_mod_cast h2
    rw [Real.norm_eq_abs, abs_mul, h4, abs_of_nonneg (by positivity)]
    calc √((k : ℝ) + 1) ^ j * |_| ≤ √((k : ℝ) + 1) ^ J * (C * dyadicRoot ^ ((2 * J + 1) * m)) :=
          mul_le_mul (pow_le_pow_right₀ h5 hj) h3 (abs_nonneg _) (by positivity)
      _ = (√((k : ℝ) + 1) * dyadicRoot ^ (2 * m)) ^ J * C * dyadicRoot ^ m := by
          rw [add_mul, one_mul, pow_add, mul_pow, ← pow_mul,
            show 2 * J * m = 2 * m * J by ring]
          ring
      _ ≤ √2 ^ J * C * dyadicRoot ^ m := by gcongr
  have hrest : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (J - j), c' (j + 1 + i) *
      (√((k : ℝ) + 1))⁻¹ ^ (i + 1)) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.range (J - j)) fun i _ =>
      (hinv.pow (i + 1)).const_mul (c' (j + 1 + i))
    simpa using h1
  have hsum := (herr.add hrest).add_const (c' j)
  rw [zero_add, zero_add] at hsum
  refine hsum.congr fun k => ?_
  have h0 : √((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcancel : √((k : ℝ) + 1) ^ j * (√((k : ℝ) + 1))⁻¹ ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  rw [residual_eq, show J + 1 = j + 1 + (J - j) by omega, Finset.sum_range_add,
    Finset.sum_range_succ]
  have h2 : √((k : ℝ) + 1) ^ j * ∑ i ∈ Finset.range (J - j), c' (j + 1 + i) *
      (√((k : ℝ) + 1))⁻¹ ^ (j + 1 + i) = ∑ i ∈ Finset.range (J - j), c' (j + 1 + i) *
        (√((k : ℝ) + 1))⁻¹ ^ (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show j + 1 + i = j + (i + 1) by ring, pow_add]
    linear_combination (c' (j + (i + 1)) * (√((k : ℝ) + 1))⁻¹ ^ (i + 1)) * hcancel
  linear_combination (-1 : ℝ) * h2 - c' j * hcancel

/-- **Expansions from local approximations.**  A sequence that is locally polynomial through every
order has a complete sequence of readings. -/
theorem exists_complete_readings {u : ℕ → ℝ} (h : ∀ J, LocallyPolynomial u J) :
    ∃ c : ℕ → ℝ, ∀ j, Tendsto (residual (fun k => u (k + 1)) c j) atTop (𝓝 (c j)) := by
  choose c hc using fun J => (h J).exists_through
  refine ⟨fun j => c j j, fun j => ?_⟩
  have h1 (i : ℕ) (hi : i ≤ j) : c i i = c j i :=
    reading_unique (hc i) (fun l hl => hc j l (hl.trans hi)) le_rfl
  have h2 : residual (fun k => u (k + 1)) (fun j => c j j) j =
      residual (fun k => u (k + 1)) (c j) j := by
    funext k
    rw [residual_eq, residual_eq]
    congr 2
    exact Finset.sum_congr rfl fun i hi => by rw [h1 i (Finset.mem_range.mp hi).le]
  rw [h2]
  exact hc j j le_rfl

end HearingTetrahedra.BridgeGerm
