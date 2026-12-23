import HearingTetrahedra.BridgeGerm.CyclicRate
import HearingTetrahedra.BridgeGerm.OrderRate
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The exponent of a schedule

A ball enclosing the cumulative sums of an order, with its center written as a convex combination
of the sums on the sphere, gives an exact formula for the rate: the squared radius times the
length, minus the slacks weighted by the gaps, minus the squared norm of a linear combination of
the displaced anchors divided by the length.  The rate of every choice of anchors is therefore at
most the largest squared radius times the length.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An enclosing ball of finitely many points, centered at a convex combination of points on its
sphere. -/
structure EnclosingBall {K : Type*} [Fintype K] (p : K → V) where
  /-- The convex weights of the center. -/
  weight : K → ℝ
  /-- The weights are nonnegative. -/
  weight_nonneg : ∀ k, 0 ≤ weight k
  /-- The weights sum to one. -/
  weight_sum : ∑ k, weight k = 1
  /-- The radius. -/
  radius : ℝ
  /-- The radius is nonnegative. -/
  radius_nonneg : 0 ≤ radius
  /-- All points lie in the ball. -/
  encloses : ∀ k, ‖p k - ∑ l, weight l • p l‖ ≤ radius
  /-- Points of positive weight lie on the sphere. -/
  touches : ∀ k, 0 < weight k → ‖p k - ∑ l, weight l • p l‖ = radius

namespace EnclosingBall

variable {K : Type*} [Fintype K] {p : K → V} (B : EnclosingBall p)

/-- The center of the ball. -/
def center : V := ∑ l, B.weight l • p l

/-- The slack of a point is the deficit of its squared distance from the center. -/
def slack (k : K) : ℝ := B.radius ^ 2 - ‖p k - B.center‖ ^ 2

/-- Slacks are nonnegative. -/
theorem slack_nonneg (k : K) : 0 ≤ B.slack k :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (B.encloses k) 2)

/-- Points of positive weight have no slack. -/
theorem slack_eq_zero {k : K} (hk : 0 < B.weight k) : B.slack k = 0 := by
  rw [slack, center, B.touches k hk, sub_self]

/-- The variance of the points with arbitrary weights of given total mass. -/
theorem variance_eq (g : K → ℝ) {N : ℝ} (hN : 0 < N) (hg : ∑ k, g k = N) :
    ∑ k, g k * ‖p k‖ ^ 2 - ‖∑ k, g k • p k‖ ^ 2 / N =
      N * B.radius ^ 2 - ∑ k, g k * B.slack k -
        ‖∑ k, (g k - N * B.weight k) • p k‖ ^ 2 / N := by
  have h1 : ∑ k, (g k - N * B.weight k) • p k = ∑ k, g k • p k - N • B.center := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, center, Finset.smul_sum]
  have h2 (k : K) : g k * B.slack k =
      g k * B.radius ^ 2 - g k * ‖p k‖ ^ 2 + 2 * ⟪g k • p k, B.center⟫ - g k * ‖B.center‖ ^ 2 := by
    rw [slack, @norm_sub_sq_real, real_inner_smul_left]
    ring
  simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← sum_inner, hg]
  rw [h1, @norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_of_nonneg hN.le]
  field_simp
  ring

end EnclosingBall

variable {n : ℕ} {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- The positions of the anchors with prescribed gaps. -/
def positions (w : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => (k : ℕ) ≤ σ.symm j), w k

/-- The gaps of these positions are the prescribed ones. -/
theorem orderGap_positions (w : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin n)) {M : ℝ}
    (hw : ∑ k, w k = M) (k : Fin (n + 1)) : orderGap M (positions w σ) σ k = w k := by
  have h (m : ℕ) (hm : m ≤ n + 1) : orderTime M (positions w σ) σ m =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => (k : ℕ) < m), w k := by
    cases m with
    | zero => simp [orderTime]
    | succ j =>
      simp only [orderTime]
      split_ifs with hj
      · rw [positions, Equiv.symm_apply_apply]
        exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
      · rw [← hw]
        refine (Finset.sum_congr (Finset.filter_true_of_mem fun i _ => ?_) fun _ _ => rfl).symm
        have := i.2
        omega
  have hk := k.2
  rw [orderGap, h _ (by omega), h _ (by omega)]
  have h1 : Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k + 1) =
      insert k (Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [h1, Finset.sum_insert (by simp), add_sub_cancel_right]

/-- The optimal positions of the anchors on the unit interval for one order. -/
def optimum (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) : Fin n → ℝ :=
  positions B.weight σ

/-- The gaps of the optimal positions are the weights. -/
theorem orderGap_optimum (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k : Fin (n + 1)) : orderGap 1 (optimum B) σ k = B.weight k :=
  orderGap_positions B.weight σ B.weight_sum k

/-- Optimal positions lie in the unit interval. -/
theorem optimum_mem (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (j : Fin n) :
    optimum B j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [optimum, positions]
  refine ⟨Finset.sum_nonneg fun k _ => B.weight_nonneg k, ?_⟩
  rw [← B.weight_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun k _ _ => B.weight_nonneg k

/-- The gaps in terms of the displacement from the optimal positions. -/
theorem orderGap_displaced (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (N : ℝ)
    (u : Fin n → ℝ) (k : Fin (n + 1)) :
    orderGap N u σ k = N * B.weight k + orderGap 0 (fun j => u j - N * optimum B j) σ k := by
  have h := orderGap_add_smul 0 1 N (fun j => u j - N * optimum B j) (optimum B) σ k
  simp only [zero_add, mul_one, sub_add_cancel] at h
  rw [h, orderGap_optimum, add_comm]

variable [FiniteDimensional ℝ V]

/-- **The exact exponent of a schedule.** -/
theorem rate_eq_of_ball {N : ℕ} (hN : 0 < N) (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {u : Fin n → ℕ}
    (hu : Monotone fun j => u (σ j)) (huN : ∀ j, u j ≤ N) :
    rate N a (Fin.cons 0 u) = N * B.radius ^ 2 -
      ∑ k, orderGap N (fun j => (u j : ℝ)) σ k * B.slack k -
        ‖∑ j, ((u j : ℝ) - N * optimum B j) • a j.succ‖ ^ 2 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [rate_eq_gaps hN ha σ hu huN, B.variance_eq _ hN0 (sum_orderGap _ _ σ)]
  congr 3
  have h1 (k : Fin (n + 1)) : orderGap N (fun j => (u j : ℝ)) σ k - N * B.weight k =
      orderGap 0 (fun j => (u j : ℝ) - N * optimum B j) σ k := by
    rw [orderGap_displaced B]
    ring
  simp_rw [h1]
  rw [sum_orderGap_smul ha, norm_neg]

/-- Gaps of ordered anchors are nonnegative. -/
theorem orderGap_nonneg {N : ℕ} {u : Fin n → ℕ} (hu : Monotone fun j => u (σ j))
    (huN : ∀ j, u j ≤ N) (k : Fin (n + 1)) : 0 ≤ orderGap N (fun j => (u j : ℝ)) σ k := by
  obtain ⟨k, hk⟩ := k
  rw [orderGap, sub_nonneg]
  cases k with
  | zero =>
    simp only [orderTime]
    split_ifs <;> exact Nat.cast_nonneg _
  | succ j =>
    have hj : j < n := by omega
    simp only [orderTime, dif_pos hj]
    split_ifs with h
    · exact_mod_cast hu (by simp : (⟨j, hj⟩ : Fin n) ≤ ⟨j + 1, h⟩)
    · exact_mod_cast huN _

/-- The rate of a schedule is at most the squared radius times the length, minus the Gaussian
cost of the displacement. -/
theorem rate_le_of_ball {N : ℕ} (hN : 0 < N) (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {u : Fin n → ℕ}
    (hu : Monotone fun j => u (σ j)) (huN : ∀ j, u j ≤ N) :
    rate N a (Fin.cons 0 u) ≤ N * B.radius ^ 2 -
      ‖∑ j, ((u j : ℝ) - N * optimum B j) • a j.succ‖ ^ 2 / N := by
  rw [rate_eq_of_ball hN ha B hu huN]
  have : 0 ≤ ∑ k, orderGap N (fun j => (u j : ℝ)) σ k * B.slack k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (orderGap_nonneg hu huN k) (B.slack_nonneg k)
  linarith

/-- Every choice of anchors is a turned schedule starting at zero. -/
theorem exists_turn {N : ℕ} {s : Fin (n + 1) → ℕ} (hs : ∀ i, s i < N) :
    ∃ u : Fin n → ℕ, (∀ j, u j < N) ∧
      s = fun i => (s 0 + (Fin.cons 0 u : Fin (n + 1) → ℕ) i) % N := by
  have h0 := hs 0
  refine ⟨fun j => (s j.succ + (N - s 0)) % N, fun j => Nat.mod_lt _ (by omega), ?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero, add_zero, Nat.mod_eq_of_lt h0]
  · rw [Fin.cons_succ, Nat.add_mod_mod, show s 0 + (s j.succ + (N - s 0)) = s j.succ + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (hs _)]

/-- **The maximal rate.**  The rate of every choice of anchors is at most the squared radius times
the length, if the balls of all orders have at most this radius. -/
theorem rate_le {N : ℕ} (ha : ∑ i, a i = 0)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) {s : Fin (n + 1) → ℕ} (hs : ∀ i, s i < N) :
    rate N a s ≤ N * R ^ 2 := by
  have hN : 0 < N := (Nat.zero_le _).trans_lt (hs 0)
  obtain ⟨u, hu, hsu⟩ := exists_turn hs
  have hcons (i : Fin (n + 1)) : (Fin.cons 0 u : Fin (n + 1) → ℕ) i < N := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hN
    · simpa using hu j
  rw [hsu, rate_mod (hs 0) ha hcons]
  refine (rate_le_of_ball hN ha (B (Tuple.sort u)) (Tuple.monotone_sort u)
    fun j => (hu j).le).trans ?_
  have h1 := pow_le_pow_left₀ (B (Tuple.sort u)).radius_nonneg (hR (Tuple.sort u)) 2
  have h2 : 0 ≤ ‖∑ j, ((u j : ℝ) - N * optimum (B (Tuple.sort u)) j) • a j.succ‖ ^ 2 / N := by
    positivity
  have h3 := mul_le_mul_of_nonneg_left h1 (N.cast_nonneg (α := ℝ))
  linarith

omit [FiniteDimensional ℝ V] in
/-- Linearly independent directions give a coercive quadratic form of the displacements. -/
theorem exists_coercive {b : Fin n → V} (hb : LinearIndependent ℝ b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y : Fin n → ℝ, κ * ∑ j, y j ^ 2 ≤ ‖∑ j, y j • b j‖ ^ 2 := by
  obtain ⟨K, hK, hL⟩ := (Fintype.linearCombination ℝ b).exists_antilipschitzWith (by
    rw [LinearMap.ker_eq_bot]
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp hb)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / ((n + 1) * (K : ℝ) ^ 2), by positivity, fun y => ?_⟩
  have h1 : ‖y‖ ≤ K * ‖∑ j, y j • b j‖ := by
    have h2 := hL.le_mul_dist y 0
    simpa [Fintype.linearCombination_apply] using h2
  have h2 : ∑ j, y j ^ 2 ≤ (n + 1) * (K * ‖∑ j, y j • b j‖) ^ 2 := by
    calc ∑ j, y j ^ 2 ≤ ∑ _j : Fin n, (K * ‖∑ j, y j • b j‖) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm y j).trans h1) 2
      _ = n * (K * ‖∑ j, y j • b j‖) ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith

end HearingTetrahedra.BridgeGerm
