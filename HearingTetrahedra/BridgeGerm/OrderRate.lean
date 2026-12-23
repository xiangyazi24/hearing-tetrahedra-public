import HearingTetrahedra.BridgeGerm.WindowRecord

/-!
# The rate of an ordered choice of anchors

One anchor is placed at time zero and the others are listed in increasing order.  The rate is then
the variance of the cumulative sums of the directions, weighted by the gaps between consecutive
anchors.  Relative to an enclosing ball of the cumulative sums, it is the squared radius times the
length, minus the slacks weighted by the gaps, minus a positive quadratic form in the displacement
of the anchors.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The times in increasing order: zero, the listed anchors, and the end of the interval. -/
def orderTime {n : ℕ} (N : ℝ) (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℕ → ℝ
  | 0 => 0
  | j + 1 => if h : j < n then u (σ ⟨j, h⟩) else N

/-- The gaps between consecutive times. -/
def orderGap {n : ℕ} (N : ℝ) (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : ℝ :=
  orderTime N u σ (k + 1) - orderTime N u σ k

/-- The cumulative sums of the directions in the given order, starting with the first label. -/
def orderPoint {n : ℕ} (a : Fin (n + 1) → V) (σ : Equiv.Perm (Fin n)) (k : ℕ) : V :=
  a 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k), a (σ j).succ

omit [InnerProductSpace ℝ V] in
/-- One more direction is added at each step. -/
theorem orderPoint_succ {n : ℕ} (a : Fin (n + 1) → V) (σ : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : k < n) : orderPoint a σ (k + 1) = orderPoint a σ k + a (σ ⟨k, hk⟩).succ := by
  have h : Finset.univ.filter (fun j : Fin n => (j : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin n => (j : ℕ) < k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [orderPoint, orderPoint, h, Finset.sum_insert (by simp), add_assoc]
  congr 1
  exact add_comm _ _

omit [InnerProductSpace ℝ V] in
/-- The last cumulative sum is the sum of all directions. -/
theorem orderPoint_last {n : ℕ} (a : Fin (n + 1) → V) (σ : Equiv.Perm (Fin n)) :
    orderPoint a σ n = ∑ i, a i := by
  have h : Finset.univ.filter (fun j : Fin n => (j : ℕ) < n) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.2
  rw [orderPoint, h, Fin.sum_univ_succ, Equiv.sum_comp σ fun j => a j.succ]

/-- The gaps sum to the length of the interval. -/
theorem sum_orderGap {n : ℕ} (N : ℝ) (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ k, orderGap N u σ k = N := by
  simp only [orderGap]
  rw [Fin.sum_univ_eq_sum_range (fun k => orderTime N u σ (k + 1) - orderTime N u σ k) (n + 1),
    Finset.sum_range_sub]
  simp [orderTime]

/-- The gaps are linear in the length and the anchors. -/
theorem orderGap_add_smul {n : ℕ} (N M r : ℝ) (u v : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) :
    orderGap (N + r * M) (fun j => u j + r * v j) σ k = orderGap N u σ k + r * orderGap M v σ k := by
  have h (m : ℕ) : orderTime (N + r * M) (fun j => u j + r * v j) σ m =
      orderTime N u σ m + r * orderTime M v σ m := by
    cases m with
    | zero => simp [orderTime]
    | succ j =>
      simp only [orderTime]
      split_ifs <;> rfl
  rw [orderGap, h, h, orderGap, orderGap]
  ring

omit [InnerProductSpace ℝ V] in
/-- Summation by parts along a sequence of times. -/
theorem sum_by_parts {W : Type*} [AddCommGroup W] (f : ℕ → V →+ W) (p : ℕ → V) (n : ℕ)
    (h0 : f 0 = 0) :
    ∑ j ∈ Finset.range n, f (j + 1) (p (j + 1) - p j) =
      f n (p n) - ∑ j ∈ Finset.range n, (f (j + 1) - f j) (p j) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, map_sub, AddMonoidHom.sub_apply]
    abel

omit [InnerProductSpace ℝ V] in
/-- Summation by parts for the directions in a given order. -/
theorem sum_orderPoint {n : ℕ} {W : Type*} [AddCommGroup W] {a : Fin (n + 1) → V}
    (ha : ∑ i, a i = 0) (σ : Equiv.Perm (Fin n)) (f : ℕ → V →+ W) (h0 : f 0 = 0) :
    ∑ j : Fin n, f (j + 1) (a (σ j).succ) =
      -∑ k : Fin (n + 1), (f (k + 1) - f k) (orderPoint a σ k) := by
  have h := sum_by_parts f (orderPoint a σ) n h0
  rw [orderPoint_last, ha, map_zero, zero_sub] at h
  rw [Fin.sum_univ_eq_sum_range (fun k => (f (k + 1) - f k) (orderPoint a σ k)) (n + 1),
    Finset.sum_range_succ, orderPoint_last, ha, map_zero, add_zero, ← h,
    ← Fin.sum_univ_eq_sum_range (fun j => f (j + 1) (orderPoint a σ (j + 1) - orderPoint a σ j)) n]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [orderPoint_succ a σ j.2, add_sub_cancel_left]

/-- The displacement of the mean is a combination of the directions, the same for all orders. -/
theorem sum_orderGap_smul {n : ℕ} {a : Fin (n + 1) → V} (ha : ∑ i, a i = 0) (N : ℝ)
    (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ k : Fin (n + 1), orderGap N u σ k • orderPoint a σ k = -∑ j, u j • a j.succ := by
  have h := sum_orderPoint ha σ
    (fun k => (LinearMap.toAddMonoidHom (orderTime N u σ k • (LinearMap.id : V →ₗ[ℝ] V)))) (by
      ext x
      simp [orderTime])
  have h1 (k : Fin (n + 1)) : orderGap N u σ k • orderPoint a σ k =
      ((orderTime N u σ (k + 1) • (LinearMap.id : V →ₗ[ℝ] V)).toAddMonoidHom -
        (orderTime N u σ k • (LinearMap.id : V →ₗ[ℝ] V)).toAddMonoidHom) (orderPoint a σ k) := by
    simp [orderGap, sub_smul]
  rw [Finset.sum_congr rfl fun k _ => h1 k, eq_neg_iff_add_eq_zero, add_comm,
    ← eq_neg_iff_add_eq_zero, ← h, ← Equiv.sum_comp σ fun j => u j • a j.succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [orderTime]

variable [FiniteDimensional ℝ V]

/-- Increments as additive functions of the direction. -/
def incrementHom (u w : ℝ) : V →+ TimeSpace V where
  toFun := increment u w
  map_zero' := by simp [increment]
  map_add' x y := by simp [increment, inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]

/-- The rate of ordered anchors is the variance of the cumulative sums weighted by the gaps. -/
theorem rate_eq_gaps {n N : ℕ} (hN : 0 < N) {a : Fin (n + 1) → V} (ha : ∑ i, a i = 0)
    {u : Fin n → ℕ} (σ : Equiv.Perm (Fin n)) (hu : Monotone fun j => u (σ j)) (huN : ∀ j, u j ≤ N) :
    rate N a (Fin.cons 0 u) =
      ∑ k : Fin (n + 1), orderGap N (fun j => (u j : ℝ)) σ k * ‖orderPoint a σ k‖ ^ 2 -
        ‖∑ k : Fin (n + 1), orderGap N (fun j => (u j : ℝ)) σ k • orderPoint a σ k‖ ^ 2 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set T := orderTime (N : ℝ) (fun j => (u j : ℝ)) σ with hT
  set g := orderGap (N : ℝ) (fun j => (u j : ℝ)) σ with hg
  set p := orderPoint a σ with hp
  set m := ∑ k : Fin (n + 1), g k • p k with hm
  have hTmono : ∀ i ≤ n, T i ≤ T (i + 1) := by
    intro i hi
    cases i with
    | zero =>
      simp only [hT, orderTime]
      split_ifs
      · exact Nat.cast_nonneg _
      · exact hN0.le
    | succ j =>
      have hj : j < n := hi
      simp only [hT, orderTime, dif_pos hj]
      split_ifs with h
      · exact_mod_cast hu (by simp : (⟨j, hj⟩ : Fin n) ≤ ⟨j + 1, h⟩)
      · exact_mod_cast huN _
  have hTle : ∀ i j, i ≤ j → j ≤ n + 1 → T i ≤ T j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (hTmono j (by omega))
  have hT0 : T 0 = 0 := rfl
  have hTN : T (n + 1) = N := by simp [hT, orderTime]
  have hTnn (k : ℕ) (hk : k ≤ n + 1) : 0 ≤ T k := hT0 ▸ hTle 0 k (Nat.zero_le _) hk
  have hTub (k : ℕ) (hk : k ≤ n + 1) : T k ≤ N := hTN ▸ hTle k (n + 1) hk le_rfl
  have hscore : score N a (Fin.cons 0 u) =
      -(∑ k : Fin (n + 1), increment (T (k + 1)) (T k) (p k) - (1 / (N : ℝ)) • increment N 0 m) := by
    have h1 := sum_orderPoint ha σ (fun k => incrementHom (V := V) (T k) 0) (by
      ext1 x
      simp [incrementHom, hT0, increment])
    have h2 (k : Fin (n + 1)) :
        (incrementHom (V := V) (T (k + 1)) 0 - incrementHom (V := V) (T k) 0) (p k) =
        increment (T (k + 1)) (T k) (p k) := by
      change increment (T (k + 1)) 0 (p k) - increment (T k) 0 (p k) = _
      simp only [increment, ← Finset.sum_sub_distrib, ← smul_sub, sub_sub_sub_cancel_right]
    rw [Finset.sum_congr rfl fun k _ => h2 k] at h1
    have h3 : ∑ j, (u j : ℝ) • a j.succ = -m := by
      rw [hm, sum_orderGap_smul ha, neg_neg]
    have h4 : ∑ j : Fin n, ((u (σ j) : ℝ) / N) • increment N 0 (a (σ j).succ) =
        (1 / (N : ℝ)) • increment N 0 (-m) := by
      rw [← h3, ← Equiv.sum_comp σ fun j => (u j : ℝ) • a j.succ]
      change _ = (1 / (N : ℝ)) • incrementHom (N : ℝ) 0 _
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = (1 / (N : ℝ)) • increment (N : ℝ) 0 ((u (σ j) : ℝ) • a (σ j).succ)
      simp only [increment, Finset.smul_sum, smul_smul, real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      ring
    have h5 : increment (V := V) (N : ℝ) 0 (-m) = -increment N 0 m :=
      map_neg (incrementHom (V := V) (N : ℝ) 0) m
    rw [h5, smul_neg] at h4
    rw [score, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_zero]
    have h6 : pathVector (V := V) N 0 (a 0) = 0 := by simp [pathVector, increment]
    rw [h6, zero_add, ← Equiv.sum_comp σ fun j => pathVector N (u j) (a j.succ)]
    simp only [pathVector]
    rw [Finset.sum_sub_distrib, h4, neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg, ← h1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = increment (T (j + 1)) 0 (a (σ j).succ)
    simp [hT, orderTime]
  have hii (k l : Fin (n + 1)) : ⟪increment (T (k + 1)) (T k) (p k),
      increment (T (l + 1)) (T l) (p l)⟫ = if k = l then 2 * (g k * ‖p k‖ ^ 2) else 0 := by
    have hk := k.2
    have hl := l.2
    rw [inner_increment (hTnn _ (by omega)) (hTnn _ (by omega)) (hTnn _ (by omega))
      (hTnn _ (by omega))]
    split_ifs with h
    · subst h
      have h1 := hTmono k (by omega)
      rw [min_self, min_self, min_eq_right h1, min_eq_left h1, real_inner_self_eq_norm_sq]
      change 2 * (T (k + 1) - T k - (T k - T k)) * _ = 2 * ((T (k + 1) - T k) * _)
      ring
    · rcases lt_or_gt_of_ne h with h' | h'
      · have h'' : (k : ℕ) + 1 ≤ l := h'
        rw [min_eq_left (hTle _ _ (by omega) (by omega)), min_eq_left (hTle _ _ h'' (by omega)),
          min_eq_left (hTle _ _ (by omega) (by omega)), min_eq_left (hTle _ _ (by omega) (by omega))]
        ring
      · have h'' : (l : ℕ) + 1 ≤ k := h'
        rw [min_eq_right (hTle _ _ (by omega) (by omega)), min_eq_right (hTle _ _ (by omega)
          (by omega)), min_eq_right (hTle _ _ h'' (by omega)),
          min_eq_right (hTle _ _ (by omega) (by omega))]
        ring
  have hiN (k : Fin (n + 1)) : ⟪increment (T (k + 1)) (T k) (p k), increment (N : ℝ) 0 m⟫ =
      2 * ⟪g k • p k, m⟫ := by
    have hk := k.2
    rw [inner_increment (hTnn _ (by omega)) (hTnn _ (by omega)) hN0.le le_rfl,
      min_eq_left (hTub _ (by omega)), min_eq_right (hTnn _ (by omega)),
      min_eq_left (hTub _ (by omega)), min_eq_right (hTnn _ (by omega)), real_inner_smul_left]
    change _ = 2 * ((T (k + 1) - T k) * _)
    ring
  have hNN : ⟪increment (V := V) (N : ℝ) 0 m, increment (N : ℝ) 0 m⟫ = 2 * N * ‖m‖ ^ 2 := by
    rw [inner_increment hN0.le le_rfl hN0.le le_rfl, min_self, min_self, min_eq_right hN0.le,
      min_eq_left hN0.le, real_inner_self_eq_norm_sq]
    ring
  rw [rate, hscore, norm_neg, @norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ k, _), sum_inner]
  simp_rw [inner_sum, hii, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [real_inner_smul_right, sum_inner, Finset.sum_congr rfl fun k _ => hiN k, ← Finset.mul_sum,
    ← Finset.mul_sum, ← sum_inner, ← hm, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
    ← real_inner_self_eq_norm_sq (increment (N : ℝ) 0 m), hNN,
    Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

end HearingTetrahedra.BridgeGerm
