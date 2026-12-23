import HearingTetrahedra.BridgeGerm.ScheduleLimit

/-!
# The limiting density of one order

Each order contributes to the leading coefficient a Gaussian density restricted to the cone on which
the gaps of weight zero are nonnegative, provided its ball has the maximal radius and all of its
points lie on the sphere.  The summand of the sum over anchors converges to this density for almost
every value of the scaled parameters.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- The ball of the order has the given radius and all points of weight zero are on the sphere. -/
def HasFullContact (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (R : ℝ) : Prop :=
  B.radius = R ∧ ∀ k, B.weight k = 0 → B.slack k = 0

/-- The displacements for which no gap of weight zero is negative. -/
def gapCone (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) : Set (Fin n → ℝ) :=
  {z | ∀ k, B.weight k = 0 → 0 ≤ orderGap 0 z σ k}

/-- The quadratic form of the displacements. -/
def directionForm (a : Fin (n + 1) → V) (z : Fin n → ℝ) : ℝ := ‖∑ j, z j • a j.succ‖ ^ 2

/-- The quadratic form is homogeneous of degree two. -/
theorem directionForm_smul (a : Fin (n + 1) → V) (r : ℝ) (z : Fin n → ℝ) :
    directionForm a (fun j => r * z j) = r ^ 2 * directionForm a z := by
  simp only [directionForm, mul_smul]
  rw [← Finset.smul_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The quadratic form is continuous. -/
theorem continuous_directionForm (a : Fin (n + 1) → V) : Continuous (directionForm a) := by
  unfold directionForm
  fun_prop

/-- The limiting density of one order. -/
def orderDensity (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (R : ℝ)
    (z : Fin n → ℝ) : ℝ≥0∞ := by
  classical
  exact if HasFullContact B R ∧ z ∈ gapCone B then
    (∏ i, ENNReal.ofReal (‖a i‖ ^ 2)) * ENNReal.ofReal (Real.exp (-directionForm a z)) else 0

/-- Relative positions in the box are the coordinates. -/
theorem relative_cast {N : ℕ} {g : Fin (n + 1) → ℤ} (hg : InBox N g) (j : Fin n) :
    ((relative g j : ℕ) : ℝ) = g j.succ := by
  have h := Int.toNat_of_nonneg (hg j.succ).1
  rw [relative]
  exact_mod_cast h

/-- A schedule in the box with all gaps at least one has the given order. -/
theorem inBox_and_sort_of_gaps {N : ℕ} {g : Fin (n + 1) → ℤ} (h0 : 0 ≤ g 0 ∧ g 0 < N)
    (h : ∀ k, (1 : ℝ) ≤ orderGap N (fun j => (g j.succ : ℝ)) σ k) :
    InBox N g ∧ σ = Tuple.sort (relative g) := by
  have hT (j : Fin n) := orderTime_symm (N : ℝ) (fun j => (g j.succ : ℝ)) σ j
  have hbox : InBox N g := by
    intro i
    refine Fin.cases h0 (fun j => ?_) i
    have hj := (σ.symm j).2
    have h1 := orderTime_sub_ge zero_le_one h (Nat.succ_pos (σ.symm j)) (by omega)
    have h2 := orderTime_sub_ge zero_le_one h (by omega : (σ.symm j : ℕ) + 1 < n + 1) le_rfl
    rw [Nat.succ_eq_add_one, hT] at h1
    rw [orderTime_last, hT] at h2
    have h3 : orderTime (N : ℝ) (fun j => (g j.succ : ℝ)) σ 0 = 0 := rfl
    rw [h3] at h1
    constructor
    · have : (0 : ℝ) ≤ g j.succ := by linarith
      exact_mod_cast this
    · have : (g j.succ : ℝ) < (N : ℤ) := by
        push_cast
        linarith
      exact_mod_cast this
  refine ⟨hbox, Tuple.eq_sort_iff.mpr ?_⟩
  have hlt {i j : Fin n} (hij : i < j) : relative g (σ i) < relative g (σ j) := by
    have h1 := orderTime_sub_ge zero_le_one h (by simpa using hij : (i : ℕ) + 1 < j + 1)
      (by omega)
    have h2 (i : Fin n) : orderTime (N : ℝ) (fun j => (g j.succ : ℝ)) σ (i + 1) =
        ((relative g (σ i) : ℕ) : ℝ) := by
      rw [relative_cast hbox]
      simp [orderTime]
    rw [h2, h2] at h1
    have h3 : ((relative g (σ i) : ℕ) : ℝ) < relative g (σ j) := by linarith
    exact_mod_cast h3
  exact ⟨StrictMono.monotone fun i j hij => hlt hij, fun i j hij he => absurd he (hlt hij).ne⟩

/-- The gap of an order as a linear functional of the displacements. -/
def gapMap (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun z := orderGap 0 z σ k
  map_add' y z := by
    have h := orderGap_add_smul 0 0 1 y z σ k
    simp only [one_mul, add_zero] at h
    exact h
  map_smul' r z := orderGap_zero_smul r z σ k

/-- The gap functionals do not vanish. -/
theorem gapMap_ne_zero (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    gapMap σ k ≠ 0 := by
  intro h0
  by_cases hk : (k : ℕ) < n
  · have h := LinearMap.congr_fun h0 fun j => if (k : ℕ) ≤ σ.symm j then 1 else 0
    have h1 : orderTime 0 (fun j => if (k : ℕ) ≤ σ.symm j then (1 : ℝ) else 0) σ (k + 1) = 1 := by
      simp [orderTime, hk]
    have h2 : orderTime 0 (fun j => if (k : ℕ) ≤ σ.symm j then (1 : ℝ) else 0) σ k = 0 := by
      obtain ⟨k, hk'⟩ := k
      cases k with
      | zero => rfl
      | succ m =>
        have : m < n := by omega
        simp [orderTime, this]
    change orderTime _ _ _ _ - orderTime _ _ _ _ = (0 : ℝ) at h
    rw [h1, h2] at h
    norm_num at h
  · have hk' : (k : ℕ) = n := by have := k.2; omega
    have h := LinearMap.congr_fun h0 fun _ => 1
    change orderTime 0 (fun _ => (1 : ℝ)) σ (k + 1) - orderTime 0 (fun _ => (1 : ℝ)) σ k = 0 at h
    rw [hk', orderTime_last] at h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [orderTime] at h

/-- For almost every parameter no gap functional vanishes. -/
theorem ae_gap_ne_zero (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ y : Fin (n + 1) → ℝ, ∀ k, orderGap 0 (fun j => y j.succ) σ k ≠ 0 := by
  refine ae_all_iff.mpr fun k => ?_
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := gapMap σ k ∘ₗ LinearMap.funLeft ℝ ℝ Fin.succ
  have hL : LinearMap.ker L ≠ ⊤ := by
    intro h
    refine gapMap_ne_zero hn σ k (LinearMap.ext fun z => ?_)
    have h1 : L (Fin.cons 0 z) = 0 := by
      rw [← LinearMap.mem_ker, h]
      exact Submodule.mem_top
    have h2 : L (Fin.cons 0 z) = gapMap σ k z := by
      change gapMap σ k (fun j => (Fin.cons 0 z : Fin (n + 1) → ℝ) j.succ) = _
      simp only [Fin.cons_succ]
    rw [← h2, h1, LinearMap.zero_apply]
  have h := Measure.addHaar_submodule (volume : Measure (Fin (n + 1) → ℝ)) (LinearMap.ker L) hL
  refine (measure_eq_zero_iff_ae_notMem.mp h).mono fun y hy h0 => hy ?_
  exact LinearMap.mem_ker.mpr h0

/-- For almost every parameter the first coordinate avoids a given value. -/
theorem ae_first_ne (c : ℝ) : ∀ᵐ y : Fin (n + 1) → ℝ, y 0 ≠ c := by
  have h : ∀ᵐ x : ℝ, x ≠ c := compl_mem_ae_iff.mpr (measure_singleton c)
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n + 1) => (volume : Measure ℝ))
    (i := 0)).eventually h

variable [FiniteDimensional ℝ V]

/-- The rate of the turned schedule of a point in the box. -/
theorem rate_turned {N : ℕ} (hN : 0 < N) (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {g : Fin (n + 1) → ℤ}
    (hg : InBox N g) (hσ : σ = Tuple.sort (relative g)) :
    rate N a (turned N g) = N * B.radius ^ 2 -
      ∑ k, orderGap N (fun j => (g j.succ : ℝ)) σ k * B.slack k -
        directionForm a (fun j => g j.succ - N * optimum B j) / N := by
  have h0 := hg 0
  have hcons (i : Fin (n + 1)) : (Fin.cons 0 (relative g) : Fin (n + 1) → ℕ) i < N := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hN
    · simpa using relative_lt hg j
  have hmono : Monotone fun j => relative g (σ j) := by
    rw [hσ]
    exact Tuple.monotone_sort (relative g)
  have h1 := rate_mod (N := N) (s := (g 0).toNat) (by omega) ha hcons
  have h2 := rate_eq_of_ball hN ha B hmono fun j => (relative_lt hg j).le
  simp only [relative_cast hg] at h2
  exact h1.trans h2

/-- The gaps of a point in the box in its own order are nonnegative. -/
theorem gap_nonneg_of_sort {N : ℕ} {g : Fin (n + 1) → ℤ} (hg : InBox N g)
    (hσ : σ = Tuple.sort (relative g)) (k : Fin (n + 1)) :
    0 ≤ orderGap N (fun j => (g j.succ : ℝ)) σ k := by
  have hmono : Monotone fun j => relative g (σ j) := by
    rw [hσ]
    exact Tuple.monotone_sort (relative g)
  have h := orderGap_nonneg hmono (fun j => (relative_lt hg j).le) k
  simpa only [relative_cast hg] using h

end HearingTetrahedra.BridgeGerm
