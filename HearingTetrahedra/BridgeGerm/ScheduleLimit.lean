import HearingTetrahedra.BridgeGerm.AmplitudeLimit
import HearingTetrahedra.BridgeGerm.LatticeIntegral
import HearingTetrahedra.BridgeGerm.OrderedSum

/-!
# Schedules on the Gaussian scale

The first anchor is placed at a fixed fraction of the interval, and the others are displaced from
their optimal positions by multiples of the square root of the length.  For almost every choice of
these parameters the anchors separate if no gap of weight zero is negative, and the gaps have
explicit limits.
-/

noncomputable section

open Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

variable {n : ℕ}

/-- If all gaps are at least `d`, then any two times differ by at least `d`. -/
theorem orderTime_sub_ge {N d : ℝ} {u : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} (hd : 0 ≤ d)
    (h : ∀ k, d ≤ orderGap N u σ k) {i j : ℕ} (hij : i < j) (hj : j ≤ n + 1) :
    d ≤ orderTime N u σ j - orderTime N u σ i := by
  have hstep (m : ℕ) (hm : m < n + 1) : d ≤ orderTime N u σ (m + 1) - orderTime N u σ m := h ⟨m, hm⟩
  induction j, hij using Nat.le_induction with
  | base => exact hstep i hj
  | succ j hij ih =>
    have := ih (by omega)
    have := hstep j hj
    linarith

/-- The time of a label in the order. -/
theorem orderTime_symm (N : ℝ) (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    orderTime N u σ (σ.symm j + 1) = u j := by
  simp [orderTime]

/-- The end of the interval is the last time. -/
theorem orderTime_last (N : ℝ) (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    orderTime N u σ (n + 1) = N := by simp [orderTime]

/-- Separated gaps separate the anchors from each other around the circle. -/
theorem relative_separated {N : ℕ} {d : ℕ} {u : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (h : ∀ k, (d : ℝ) ≤ orderGap N (fun j => (u j : ℝ)) σ k) {i l : Fin (n + 1)} (hil : i ≠ l) :
    let U : Fin (n + 1) → ℕ := Fin.cons 0 u
    U i + d ≤ U l ∧ U l + d ≤ N + U i ∨ U l + d ≤ U i ∧ U i + d ≤ N + U l := by
  intro U
  let pos : Fin (n + 1) → ℕ := Fin.cons 0 fun j => (σ.symm j : ℕ) + 1
  have hpos (i : Fin (n + 1)) : orderTime N (fun j => (u j : ℝ)) σ (pos i) = (U i : ℝ) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pos, U, orderTime]
    · simp only [pos, U, Fin.cons_succ]
      exact orderTime_symm _ _ _ _
  have hlt (i : Fin (n + 1)) : pos i < n + 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pos]
    · simp only [pos, Fin.cons_succ]
      have := (σ.symm j).2
      omega
  have hne : pos i ≠ pos l := by
    intro he
    apply hil
    revert he
    refine Fin.cases ?_ (fun j => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) l
    · exact fun _ => rfl
    · intro he
      simp [pos] at he
    · intro he
      simp [pos] at he
    · intro he
      simp only [pos, Fin.cons_succ, add_left_inj] at he
      rw [σ.symm.injective (Fin.ext he)]
  have key {i l : Fin (n + 1)} (hp : pos i < pos l) : U i + d ≤ U l ∧ U l + d ≤ N + U i := by
    have h1 := orderTime_sub_ge d.cast_nonneg h hp (hlt l).le
    have h2 := orderTime_sub_ge d.cast_nonneg h (hlt l) le_rfl
    rw [hpos, hpos] at h1
    rw [orderTime_last, hpos] at h2
    constructor
    · have h3 : (U i : ℝ) + d ≤ U l := by linarith
      exact_mod_cast h3
    · have h3 : (U l : ℝ) + d ≤ N + U i := by linarith [(U i).cast_nonneg (α := ℝ)]
      exact_mod_cast h3
  rcases lt_or_gt_of_ne hne with hp | hp
  · exact Or.inl (key hp)
  · exact Or.inr (key hp)

/-- Turning keeps separated points separated. -/
theorem turned_separated {N s u v d : ℕ} (hs : s < N) (hu : u < N) (hv : v < N)
    (h : u + d ≤ v ∧ v + d ≤ N + u ∨ v + d ≤ u ∧ u + d ≤ N + v) :
    (d : ℝ) ≤ |(((s + u) % N : ℕ) : ℝ) - ((s + v) % N : ℕ)| := by
  have hmod (x : ℕ) (hx : x < N) : (s + x < N ∧ (s + x) % N = s + x) ∨
      (N ≤ s + x ∧ (s + x) % N = s + x - N) := by
    rcases lt_or_ge (s + x) N with h | h
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · exact Or.inr ⟨h, by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]⟩
  have h1 : (s + u) % N + d ≤ (s + v) % N ∨ (s + v) % N + d ≤ (s + u) % N := by
    rcases hmod u hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hmod v hv with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h2, h4] <;> omega
  rcases h1 with h1 | h1
  · have h2 : (((s + u) % N : ℕ) : ℝ) + d ≤ ((s + v) % N : ℕ) := by exact_mod_cast h1
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · have h2 : (((s + v) % N : ℕ) : ℝ) + d ≤ ((s + u) % N : ℕ) := by exact_mod_cast h1
    exact le_trans (by linarith) (le_abs_self _)

/-- Gaps depend continuously on the anchors. -/
theorem tendsto_orderGap {u : ℕ → Fin n → ℝ} {z : Fin n → ℝ}
    (h : ∀ j, Tendsto (fun N => u N j) atTop (𝓝 (z j))) (σ : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) :
    Tendsto (fun N => orderGap 0 (u N) σ k) atTop (𝓝 (orderGap 0 z σ k)) := by
  have h1 (m : ℕ) : Tendsto (fun N => orderTime 0 (u N) σ m) atTop (𝓝 (orderTime 0 z σ m)) := by
    cases m with
    | zero => exact tendsto_const_nhds
    | succ j =>
      simp only [orderTime]
      split_ifs with hj
      · exact h _
      · exact tendsto_const_nhds
  exact (h1 _).sub (h1 _)

/-- Gaps are homogeneous. -/
theorem orderGap_zero_smul (r : ℝ) (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    orderGap 0 (fun j => r * z j) σ k = r * orderGap 0 z σ k := by
  have h := orderGap_add_smul 0 0 r (fun _ => 0) z σ k
  simp only [zero_add, mul_zero] at h
  rw [h]
  have h0 : orderGap 0 (fun _ : Fin n => (0 : ℝ)) σ k = 0 := by
    have h1 (m : ℕ) : orderTime 0 (fun _ : Fin n => (0 : ℝ)) σ m = 0 := by
      cases m <;> simp [orderTime]
    rw [orderGap, h1, h1, sub_zero]
  rw [h0, zero_add]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a : Fin (n + 1) → V}
  {σ : Equiv.Perm (Fin n)}

/-- The integer points on the Gaussian scale around the optimal schedule. -/
def scaledPoint (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (y : Fin (n + 1) → ℝ) (N : ℕ) (i : Fin (n + 1)) : ℤ :=
  ⌊(Fin.cons 0 (fun j => N * optimum B j) : Fin (n + 1) → ℝ) i +
    (Fin.cons (N : ℝ) (fun _ => √(N : ℝ)) : Fin (n + 1) → ℝ) i * y i⌋

/-- The first coordinate of a scaled point. -/
theorem scaledPoint_zero (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (y : Fin (n + 1) → ℝ) (N : ℕ) : scaledPoint B y N 0 = ⌊N * y 0⌋ := by
  simp [scaledPoint]

/-- The other coordinates of a scaled point. -/
theorem scaledPoint_succ (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (y : Fin (n + 1) → ℝ) (N : ℕ) (j : Fin n) :
    scaledPoint B y N j.succ = ⌊N * optimum B j + √N * y j.succ⌋ := by
  simp [scaledPoint]

/-- The displacement of a scaled point divided by the square root of the length. -/
def displacement (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (y : Fin (n + 1) → ℝ) (N : ℕ) (j : Fin n) : ℝ :=
  ((scaledPoint B y N j.succ : ℝ) - N * optimum B j) / √N

/-- The displacements converge to the parameters. -/
theorem tendsto_displacement (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (y : Fin (n + 1) → ℝ) (j : Fin n) :
    Tendsto (fun N => displacement B y N j) atTop (𝓝 (y j.succ)) := by
  simp only [displacement, scaledPoint_succ]
  exact tendsto_floor_scaled (fun N => N * optimum B j) (y j.succ)

/-- The gaps of a scaled point. -/
theorem orderGap_scaledPoint (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (y : Fin (n + 1) → ℝ) {N : ℕ} (hN : 0 < N) (k : Fin (n + 1)) :
    orderGap N (fun j => (scaledPoint B y N j.succ : ℝ)) σ k =
      N * B.weight k + √N * orderGap 0 (displacement B y N) σ k := by
  have h0 : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
  rw [orderGap_displaced B, ← orderGap_zero_smul]
  congr 2
  funext j
  rw [displacement, mul_div_cancel₀ _ h0]

/-- A negative gap of weight zero eventually makes the gap of the schedule negative. -/
theorem eventually_gap_neg (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    {y : Fin (n + 1) → ℝ} {k : Fin (n + 1)} (hw : B.weight k = 0)
    (hy : orderGap 0 (fun j => y j.succ) σ k < 0) :
    ∀ᶠ N : ℕ in atTop, orderGap N (fun j => (scaledPoint B y N j.succ : ℝ)) σ k < 0 := by
  filter_upwards [(tendsto_orderGap (tendsto_displacement B y) σ k).eventually (gt_mem_nhds hy),
    eventually_gt_atTop 0] with N h1 hN
  rw [orderGap_scaledPoint B y hN, hw, mul_zero, zero_add]
  exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by exact_mod_cast hN)) h1

/-- If the gaps of weight zero are positive, all gaps of the schedule tend to infinity. -/
theorem tendsto_gap_atTop (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    {y : Fin (n + 1) → ℝ}
    (hy : ∀ k, B.weight k = 0 → 0 < orderGap 0 (fun j => y j.succ) σ k) (k : Fin (n + 1)) :
    Tendsto (fun N : ℕ => orderGap N (fun j => (scaledPoint B y N j.succ : ℝ)) σ k) atTop atTop := by
  have hsqrt : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hgap := tendsto_orderGap (tendsto_displacement B y) σ k
  have hform : ∀ᶠ N : ℕ in atTop, √(N : ℝ) * (√N * B.weight k +
      orderGap 0 (displacement B y N) σ k) =
        orderGap N (fun j => (scaledPoint B y N j.succ : ℝ)) σ k := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [orderGap_scaledPoint B y hN]
    linear_combination B.weight k * Real.mul_self_sqrt (N.cast_nonneg (α := ℝ))
  refine Tendsto.congr' hform ?_
  rcases (B.weight_nonneg k).eq_or_lt with hw | hw
  · simp only [← hw, mul_zero, zero_add]
    exact hsqrt.atTop_mul_pos (hy k hw.symm) hgap
  · exact hsqrt.atTop_mul_atTop₀ ((hsqrt.atTop_mul_const hw).atTop_add hgap)

/-- The fraction of the interval at which a turned anchor sits. -/
theorem tendsto_scaledPoint_div (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (y : Fin (n + 1) → ℝ) :
    Tendsto (fun N : ℕ => (scaledPoint B y N 0 : ℝ) / N) atTop (𝓝 (y 0)) ∧
      ∀ j : Fin n, Tendsto (fun N : ℕ => (scaledPoint B y N j.succ : ℝ) / N) atTop
        (𝓝 (optimum B j)) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hcast
  constructor
  · have h2 : Tendsto (fun N : ℕ => y 0 - 1 / (N : ℝ)) atTop (𝓝 (y 0)) := by
      simpa using (tendsto_const_nhds (x := y 0)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hcast)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
    · filter_upwards [hcast.eventually_gt_atTop 0] with N hN
      rw [scaledPoint_zero, le_div_iff₀ hN, sub_mul, one_div_mul_cancel hN.ne']
      linarith [Int.lt_floor_add_one ((N : ℝ) * y 0)]
    · filter_upwards [hcast.eventually_gt_atTop 0] with N hN
      rw [scaledPoint_zero, div_le_iff₀ hN]
      linarith [Int.floor_le ((N : ℝ) * y 0)]
  · intro j
    have h1 : Tendsto (fun N : ℕ => optimum B j + displacement B y N j / √(N : ℝ)) atTop
        (𝓝 (optimum B j)) := by
      simpa using (tendsto_const_nhds (x := optimum B j)).add
        ((tendsto_displacement B y j).div_atTop hsqrt)
    refine h1.congr' ?_
    filter_upwards [hcast.eventually_gt_atTop 0] with N hN
    have h2 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN.le
    have h3 : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    rw [displacement, div_div, ← sq, h2]
    field_simp
    ring

/-- A point whose fraction is not an integer stays away from the ends after turning. -/
theorem eventually_mod_away {x : ℕ → ℕ} {θ : ℝ}
    (hx : Tendsto (fun N : ℕ => (x N : ℝ) / N) atTop (𝓝 θ)) (h0 : 0 < θ) (h1 : θ ≠ 1)
    (h2 : θ < 2) (d : ℕ) : ∀ᶠ N in atTop, d ≤ x N % N ∧ x N % N + d < N := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun N : ℕ => (d : ℝ) / N) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (d : ℝ))).div_atTop hcast
  have hlow := hx.sub hd
  have hup := hx.add hd
  rw [sub_zero] at hlow
  rw [add_zero] at hup
  rcases lt_or_gt_of_ne h1 with h | h
  · filter_upwards [hlow.eventually (lt_mem_nhds h0), hup.eventually (gt_mem_nhds h),
      eventually_gt_atTop 0] with N h3 h4 hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [← sub_div, lt_div_iff₀ hN0, zero_mul, sub_pos] at h3
    rw [← add_div, div_lt_one hN0] at h4
    have h5 : d < x N := by exact_mod_cast h3
    have h6 : x N + d < N := by exact_mod_cast h4
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · filter_upwards [hlow.eventually (lt_mem_nhds h), hup.eventually (gt_mem_nhds h2),
      eventually_gt_atTop 0] with N h3 h4 hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [← sub_div, lt_div_iff₀ hN0, one_mul] at h3
    rw [← add_div, div_lt_iff₀ hN0] at h4
    have h5 : N + d < x N := by
      have : (N : ℝ) + d < x N := by linarith
      exact_mod_cast this
    have h6 : x N + d < 2 * N := by exact_mod_cast h4
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

end HearingTetrahedra.BridgeGerm
