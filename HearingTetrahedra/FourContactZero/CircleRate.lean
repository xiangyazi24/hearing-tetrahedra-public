import HearingTetrahedra.BridgeGerm.OrderDensity

/-!
# The rate on the unit circle

The rate of a schedule on a circle of given length is the length times a continuous function of the
normalized places.  This function is at most the squared maximal radius, and it takes this value only at the
optimal places of an order.  If labels at the same place have orthogonal directions, the function is an
exact negative quadratic form near each of its maximizers.
-/

noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.FourContactZero

open BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Definition

variable {I : Type*} [Fintype I]

/-- The rate of places on the circle of length one. -/
def circleRate (a : I → V) (τ : I → ℝ) : ℝ :=
  -(1 / 2) * ∑ i, ∑ j, turn 1 (τ i - τ j) * ⟪a i, a j⟫

/-- The function `turn` is continuous. -/
theorem continuous_turn : Continuous (turn 1) := by
  unfold turn
  fun_prop

/-- The rate is a continuous function of the places. -/
theorem continuous_circleRate (a : I → V) : Continuous (circleRate a) := by
  have := continuous_turn
  unfold circleRate
  fun_prop

/-- The rate of a schedule in terms of normalized places. -/
theorem rate_eq_circleRate [FiniteDimensional ℝ V] {N : ℕ} (hN : 0 < N) {a : I → V}
    (ha : ∑ i, a i = 0) {t : I → ℕ} (ht : ∀ i, t i ≤ N) :
    rate N a t = N * circleRate a fun i => (t i : ℝ) / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h (x y : ℝ) : turn N (x - y) = N * turn 1 (x / N - y / N) := by
    rw [turn, turn, ← sub_div, abs_div, abs_of_pos hN0]
    field_simp
  rw [rate_eq_sum_turn hN ha ht, circleRate]
  simp only [h, mul_assoc, ← Finset.mul_sum]
  ring

/-- The function `turn` at two differences of size at most one that differ by an integer. -/
theorem turn_eq_of_int {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) {k : ℤ} (h : x = y + k) :
    turn 1 x = turn 1 y := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  have hk1 : -2 ≤ k := by
    have : (-2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk2 : k ≤ 2 := by
    have : (k : ℝ) ≤ 2 := by linarith
    exact_mod_cast this
  subst h
  rw [turn, turn]
  obtain rfl | rfl | rfl | rfl | rfl : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · push_cast at *
    rw [show y = 1 by linarith]
    norm_num
  · push_cast at *
    rw [abs_of_nonneg (by linarith : 0 ≤ y), abs_of_nonpos (by linarith)]
    ring
  · simp
  · push_cast at *
    rw [abs_of_nonpos (by linarith : y ≤ 0), abs_of_nonneg (by linarith)]
    ring
  · push_cast at *
    rw [show y = -1 by linarith]
    norm_num

/-- Turning the places around the circle does not change the rate. -/
theorem circleRate_fract (a : I → V) {τ : I → ℝ} (hτ : ∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) :
    circleRate a (fun i => Int.fract (τ i + r)) = circleRate a τ := by
  rw [circleRate, circleRate]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h1 := Int.fract_nonneg (τ i + r)
  have h2 := (Int.fract_lt_one (τ i + r)).le
  have h3 := Int.fract_nonneg (τ j + r)
  have h4 := (Int.fract_lt_one (τ j + r)).le
  refine turn_eq_of_int (k := ⌊τ j + r⌋ - ⌊τ i + r⌋) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith [(hτ i).1, (hτ j).2], by linarith [(hτ i).2, (hτ j).1]⟩) ?_
  rw [Int.fract, Int.fract]
  push_cast
  ring

/-- The rate is Lipschitz in the place of one label. -/
theorem exists_circleRate_lipschitz [DecidableEq I] (a : I → V) (k : I) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ τ τ' : I → ℝ, (∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, τ' i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i ≠ k, τ i = τ' i) → |circleRate a τ - circleRate a τ'| ≤ L * |τ k - τ' k| := by
  refine ⟨1 / 2 * ∑ i, ∑ j, 6 * |⟪a i, a j⟫|, by positivity, fun τ τ' h h' hne => ?_⟩
  have hsub (i : I) : |τ i - τ' i| ≤ |τ k - τ' k| := by
    by_cases hi : i = k
    · rw [hi]
    · rw [hne i hi, sub_self, abs_zero]
      exact abs_nonneg _
  have hturn {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |turn 1 x - turn 1 y| ≤ 3 * |x - y| := by
    rw [turn, turn, div_one, div_one,
      show |x| - x ^ 2 - (|y| - y ^ 2) = (|x| - |y|) - (x + y) * (x - y) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h1 := abs_abs_sub_abs_le_abs_sub x y
    have h2 : |x + y| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (x - y))
    linarith
  rw [circleRate, circleRate, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (by norm_num)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_mul, abs_mul]
  have hd {σ : I → ℝ} (hσ : ∀ i, σ i ∈ Set.Icc (0 : ℝ) 1) : |σ i - σ j| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hσ i).1, (hσ j).2], by linarith [(hσ i).2, (hσ j).1]⟩
  have h1 : |τ i - τ j - (τ' i - τ' j)| ≤ 2 * |τ k - τ' k| := by
    rw [show τ i - τ j - (τ' i - τ' j) = (τ i - τ' i) - (τ j - τ' j) by ring]
    exact (abs_sub _ _).trans (by linarith [hsub i, hsub j])
  calc _ ≤ 3 * (2 * |τ k - τ' k|) * |⟪a i, a j⟫| :=
        mul_le_mul_of_nonneg_right ((hturn (hd h) (hd h')).trans (by linarith)) (abs_nonneg _)
    _ = _ := by ring

/-- The quadratic part of the rate. -/
theorem sum_sq_sub_mul_inner {a : I → V} (ha : ∑ i, a i = 0) (u : I → ℝ) :
    ∑ i, ∑ j, (u i - u j) ^ 2 * ⟪a i, a j⟫ = -(2 * ‖∑ i, u i • a i‖ ^ 2) := by
  have h1 : ∑ i, ∑ j, u i ^ 2 * ⟪a i, a j⟫ = 0 := by
    simp_rw [← Finset.mul_sum, ← inner_sum, ha, inner_zero_right, mul_zero]
    exact Finset.sum_const_zero
  have h2 : ∑ i, ∑ j, u j ^ 2 * ⟪a i, a j⟫ = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← sum_inner, ha, inner_zero_left, mul_zero]
    exact Finset.sum_const_zero
  have h3 : ‖∑ i, u i • a i‖ ^ 2 = ∑ i, ∑ j, u i * u j * ⟪a i, a j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have h4 (i j : I) : (u i - u j) ^ 2 * ⟪a i, a j⟫ = u i ^ 2 * ⟪a i, a j⟫ + u j ^ 2 * ⟪a i, a j⟫ -
      2 * (u i * u j * ⟪a i, a j⟫) := by ring
  have h5 : ∑ i, ∑ j, 2 * (u i * u j * ⟪a i, a j⟫) = 2 * ‖∑ i, u i • a i‖ ^ 2 := by
    simp only [h3, Finset.mul_sum]
  simp only [h4, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h5]
  ring

/-- **The rate near a maximizer.**  If labels at the same place have orthogonal directions and the rate
does not exceed its value at the given places, the rate is an exact quadratic form near these places. -/
theorem exists_quadratic_neighborhood {a : I → V} (ha : ∑ i, a i = 0) {M : ℝ}
    (hle : ∀ τ : I → ℝ, (∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) → circleRate a τ ≤ M) {τ : I → ℝ}
    (hτ : ∀ i, τ i ∈ Set.Ioo (0 : ℝ) 1) (hmax : circleRate a τ = M)
    (horth : ∀ i j, i ≠ j → τ i = τ j → ⟪a i, a j⟫ = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : I → ℝ, (∀ i, |u i| ≤ δ) →
      circleRate a (fun i => τ i + u i) = M - ‖∑ i, u i • a i‖ ^ 2 := by
  classical
  obtain ⟨δ, hδ, hsep, hin⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ i j, τ i ≠ τ j → 2 * δ ≤ |τ i - τ j|) ∧
      ∀ i, δ ≤ τ i ∧ δ ≤ 1 - τ i := by
    have hsmall {b : ℝ} (hb : 0 < b) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ b :=
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds hb)
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, τ i ≠ τ j → 2 * δ ≤ |τ i - τ j| := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : τ i = τ j
      · exact Eventually.of_forall fun δ h' => absurd h h'
      · filter_upwards [hsmall (half_pos (abs_pos.mpr (sub_ne_zero.mpr h)))] with δ h2 _
        linarith
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ ≤ τ i ∧ δ ≤ 1 - τ i :=
      eventually_all.mpr fun i => (hsmall (hτ i).1).and (hsmall (sub_pos.mpr (hτ i).2))
    obtain ⟨δ, h3, h4, h5⟩ := ((eventually_mem_nhdsWithin.and (h1.and h2))).exists
    exact ⟨δ, h3, h4, h5⟩
  let s : I → I → ℝ := fun i j => if 0 ≤ τ i - τ j then 1 else -1
  let L : (I → ℝ) → ℝ := fun u =>
    -(1 / 2) * ∑ i, ∑ j, (s i j - 2 * (τ i - τ j)) * (u i - u j) * ⟪a i, a j⟫
  have hexp (u : I → ℝ) (hu : ∀ i, |u i| ≤ δ) :
      circleRate a (fun i => τ i + u i) = M + L u - ‖∑ i, u i • a i‖ ^ 2 := by
    have hterm (i j : I) : turn 1 (τ i + u i - (τ j + u j)) * ⟪a i, a j⟫ =
        turn 1 (τ i - τ j) * ⟪a i, a j⟫ + (s i j - 2 * (τ i - τ j)) * (u i - u j) * ⟪a i, a j⟫ -
          (u i - u j) ^ 2 * ⟪a i, a j⟫ := by
      by_cases hij : i = j
      · subst hij
        simp [turn]
      by_cases hd : τ i = τ j
      · rw [horth i j hij hd]
        ring
      · have h1 := hsep i j hd
        have h2 := abs_le.mp (hu i)
        have h3 := abs_le.mp (hu j)
        rw [← add_mul, ← sub_mul]
        congr 1
        rw [turn, turn, div_one, div_one]
        simp only [s]
        split_ifs with h4
        · rw [abs_of_nonneg h4] at h1 ⊢
          rw [abs_of_nonneg (by linarith)]
          ring
        · rw [not_le] at h4
          rw [abs_of_neg h4] at h1 ⊢
          rw [abs_of_nonpos (by linarith)]
          ring
    have h5 : circleRate a (fun i => τ i + u i) = -(1 / 2) * ∑ i, ∑ j,
        (turn 1 (τ i - τ j) * ⟪a i, a j⟫ + (s i j - 2 * (τ i - τ j)) * (u i - u j) * ⟪a i, a j⟫ -
          (u i - u j) ^ 2 * ⟪a i, a j⟫) := by
      rw [circleRate]
      simp only [hterm]
    rw [h5]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_sq_sub_mul_inner ha, ← hmax, circleRate]
    simp only [L]
    ring
  have hL (r : ℝ) (u : I → ℝ) : L (fun i => r * u i) = r * L u := by
    simp only [L]
    rw [mul_left_comm r]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨δ, hδ, fun u hu => ?_⟩
  rw [hexp u hu]
  have hbound (r : ℝ) (hr : |r| ≤ 1) : r * L u ≤ r ^ 2 * ‖∑ i, u i • a i‖ ^ 2 := by
    have hru (i : I) : |r * u i| ≤ δ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (hu i)
    have h1 := hexp (fun i => r * u i) hru
    have h2 := hle (fun i => τ i + r * u i) fun i => by
      have h3 := abs_le.mp (hru i)
      have h4 := hin i
      exact ⟨by linarith, by linarith⟩
    have h3 : ∑ i, (r * u i) • a i = r • ∑ i, u i • a i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
    rw [h1, hL, h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
    linarith
  have hzero : L u = 0 := by
    by_contra h
    set Q := ‖∑ i, u i • a i‖ ^ 2
    have hQ : 0 ≤ Q := sq_nonneg _
    have hpos : 0 < |L u| := abs_pos.mpr h
    let r : ℝ := min 1 (|L u| / (2 * (Q + 1)))
    have hr0 : 0 < r := lt_min one_pos (by positivity)
    have hr1 : r ≤ 1 := min_le_left _ _
    have hrQ : r * (2 * (Q + 1)) ≤ |L u| := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    have h1 := hbound r (by rw [abs_of_pos hr0]; exact hr1)
    have h2 := hbound (-r) (by rw [abs_neg, abs_of_pos hr0]; exact hr1)
    have h3 : r * |L u| ≤ r * (r * Q) := by
      rcases abs_cases (L u) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] <;> nlinarith
    have h4 := le_of_mul_le_mul_left h3 hr0
    nlinarith
  rw [hzero, add_zero]

end Definition

variable {n : ℕ} {a : Fin (n + 1) → V}

variable [FiniteDimensional ℝ V]

/-- The scaled integer parts of the multiples of a number tend to the number. -/
theorem tendsto_floor_div {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ => (⌊x * (N : ℝ)⌋₊ : ℝ) / N) atTop (𝓝 x) :=
  (tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop

/-- **The maximum of the rate on the circle.** -/
theorem circleRate_le (ha : ∑ i, a i = 0)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) {τ : Fin (n + 1) → ℝ} (hτ : ∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) :
    circleRate a τ ≤ R ^ 2 := by
  rw [← circleRate_fract a hτ 0]
  set τ' : Fin (n + 1) → ℝ := fun i => Int.fract (τ i + 0)
  have h0 (i) : 0 ≤ τ' i := Int.fract_nonneg _
  have h1 (i) : τ' i < 1 := Int.fract_lt_one _
  have hlim : Tendsto (fun N : ℕ => fun i => (⌊τ' i * (N : ℝ)⌋₊ : ℝ) / N) atTop (𝓝 τ') :=
    tendsto_pi_nhds.mpr fun i => tendsto_floor_div (h0 i)
  refine le_of_tendsto (((continuous_circleRate a).tendsto τ').comp hlim)
    (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt (i) : ⌊τ' i * (N : ℝ)⌋₊ < N := by
    rw [Nat.floor_lt (mul_nonneg (h0 i) hN0.le)]
    exact mul_lt_of_lt_one_left hN0 (h1 i)
  have h2 := rate_le ha B hR hlt
  rw [rate_eq_circleRate hN ha fun i => (hlt i).le] at h2
  exact le_of_mul_le_mul_left h2 hN0

/-- **The rate of places in a given order.** -/
theorem circleRate_eq_of_ball (ha : ∑ i, a i = 0) {σ : Equiv.Perm (Fin n)}
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {τ : Fin n → ℝ}
    (hσ : Monotone fun j => τ (σ j)) (hτ : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1) :
    circleRate a (Fin.cons 0 τ) = B.radius ^ 2 - ∑ k, orderGap 1 τ σ k * B.slack k -
      ‖∑ j, (τ j - optimum B j) • a j.succ‖ ^ 2 := by
  let Ψ : (Fin n → ℝ) → ℝ := fun τ => B.radius ^ 2 -
    ∑ k, (B.weight k + gapMap σ k fun j => τ j - optimum B j) * B.slack k -
      ‖∑ j, (τ j - optimum B j) • a j.succ‖ ^ 2
  have hgap (M : ℝ) (u : Fin n → ℝ) (k) : orderGap M u σ k =
      M * B.weight k + gapMap σ k fun j => u j - M * optimum B j := orderGap_displaced B M u k
  have hΨ : Continuous Ψ := by
    have h (k : Fin (n + 1)) : Continuous fun τ : Fin n → ℝ =>
        gapMap σ k fun j => τ j - optimum B j :=
      (LinearMap.continuous_of_finiteDimensional (gapMap σ k)).comp (by fun_prop)
    simp only [Ψ]
    fun_prop
  have hc : Continuous fun τ : Fin n → ℝ => circleRate a (Fin.cons 0 τ) :=
    (continuous_circleRate a).comp (continuous_pi fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using continuous_const
      · simpa using continuous_apply j)
  have hlim : Tendsto (fun N : ℕ => fun j => (⌊τ j * (N : ℝ)⌋₊ : ℝ) / N) atTop (𝓝 τ) :=
    tendsto_pi_nhds.mpr fun j => tendsto_floor_div (hτ j).1
  have heq : ∀ᶠ N : ℕ in atTop, circleRate a (Fin.cons 0 fun j => (⌊τ j * (N : ℝ)⌋₊ : ℝ) / N) =
      Ψ fun j => (⌊τ j * (N : ℝ)⌋₊ : ℝ) / N := by
    refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    let u : Fin n → ℕ := fun j => ⌊τ j * (N : ℝ)⌋₊
    have huN (j) : u j ≤ N := by
      refine Nat.floor_le_of_le ?_
      exact mul_le_of_le_one_left hN0.le (hτ j).2
    have hmono : Monotone fun j => u (σ j) := fun i j hij =>
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (hσ hij) hN0.le)
    have h1 := rate_eq_of_ball hN ha B hmono huN
    have h2 (i : Fin (n + 1)) : (Fin.cons 0 u : Fin (n + 1) → ℕ) i ≤ N :=
      Fin.cases (Nat.zero_le _) huN i
    rw [rate_eq_circleRate hN ha h2] at h1
    have h3 : (fun i => (((Fin.cons 0 u : Fin (n + 1) → ℕ) i : ℕ) : ℝ) / N) =
        Fin.cons 0 fun j => (u j : ℝ) / N := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
    have hdis : (fun j => (u j : ℝ) - N * optimum B j) =
        (N : ℝ) • fun j => (u j : ℝ) / N - optimum B j := by
      funext j
      rw [Pi.smul_apply, smul_eq_mul]
      field_simp
    have h4 : ∑ j, ((u j : ℝ) - N * optimum B j) • a j.succ =
        (N : ℝ) • ∑ j, ((u j : ℝ) / N - optimum B j) • a j.succ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      congr 1
      exact congrFun hdis j
    have h5 : ∑ k, orderGap N (fun j => (u j : ℝ)) σ k * B.slack k =
        N * ∑ k, (B.weight k + gapMap σ k fun j => (u j : ℝ) / N - optimum B j) * B.slack k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hgap, hdis, map_smul, smul_eq_mul]
      ring
    rw [h3, h4, h5, norm_smul, mul_pow, Real.norm_of_nonneg hN0.le] at h1
    refine mul_left_cancel₀ hN0.ne' (h1.trans ?_)
    simp only [Ψ, u]
    field_simp
  have h1 := tendsto_nhds_unique (((hc.tendsto τ).comp hlim).congr' heq) ((hΨ.tendsto τ).comp hlim)
  rw [h1]
  simp only [Ψ]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hgap 1 τ k]
  simp only [one_mul]

/-- **Maximizers are optimal places.** -/
theorem eq_optimum_of_circleRate_eq (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) {σ : Equiv.Perm (Fin n)}
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ} (hR : B.radius ≤ R)
    {τ : Fin n → ℝ} (hσ : Monotone fun j => τ (σ j)) (hτ : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1)
    (hmax : circleRate a (Fin.cons 0 τ) = R ^ 2) : B.radius = R ∧ τ = optimum B := by
  have hgap (k) : 0 ≤ orderGap 1 τ σ k := by
    obtain ⟨k, hk⟩ := k
    rw [orderGap, sub_nonneg]
    cases k with
    | zero =>
      simp only [orderTime]
      split_ifs
      · exact (hτ _).1
      · exact zero_le_one
    | succ j =>
      have hj : j < n := by omega
      simp only [orderTime, dif_pos hj]
      split_ifs with h
      · exact hσ (by simp : (⟨j, hj⟩ : Fin n) ≤ ⟨j + 1, h⟩)
      · exact (hτ _).2
  have h1 := circleRate_eq_of_ball ha B hσ hτ
  have h2 : 0 ≤ ∑ k, orderGap 1 τ σ k * B.slack k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hgap k) (B.slack_nonneg k)
  have h3 := pow_le_pow_left₀ B.radius_nonneg hR 2
  have h4 := sq_nonneg ‖∑ j, (τ j - optimum B j) • a j.succ‖
  constructor
  · exact (pow_left_inj₀ B.radius_nonneg (B.radius_nonneg.trans hR) two_ne_zero).mp (by linarith)
  · have h5 : ∑ j, (τ j - optimum B j) • a j.succ = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff]
      linarith
    funext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hb _ h5 j)

end HearingTetrahedra.FourContactZero
