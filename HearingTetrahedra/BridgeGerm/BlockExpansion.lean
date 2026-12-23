import HearingTetrahedra.BridgeGerm.LocalPolynomial

/-!
# Expansions on dyadic ranges

On a dyadic range of lengths a function of the length is approximated by a polynomial of fixed degree
in the inverse square root, with one constant for the coefficients and for the error.  These
approximations are closed under sums and products.  Constants that grow at most like a power of the
index of the range are harmless.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace HearingTetrahedra.BridgeGerm

/-- The inverse square root of the length. -/
def mesh (N : ℕ) : ℝ := (√(N : ℝ))⁻¹

/-- The mesh is nonnegative. -/
theorem mesh_nonneg (N : ℕ) : 0 ≤ mesh N := inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- The mesh is at most one. -/
theorem mesh_le_one (N : ℕ) : mesh N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [mesh]
  · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hN))

/-- The mesh is positive for positive lengths. -/
theorem mesh_pos {N : ℕ} (hN : 0 < N) : 0 < mesh N :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN))

/-- The square of the mesh. -/
theorem mesh_sq (N : ℕ) : mesh N ^ 2 = (N : ℝ)⁻¹ := by
  rw [mesh, inv_pow, Real.sq_sqrt N.cast_nonneg]

/-- The dyadic range of lengths used for the expansion through an order. -/
def InBlock (J m N : ℕ) : Prop := 2 ^ m ≤ N ∧ N ≤ (J + 4) * 2 ^ m

/-- Approximation by a polynomial in the mesh on a dyadic range. -/
def BlockApprox (J m : ℕ) (Λ : ℝ) (u : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℝ, (∀ j ∈ range (J + 1), |p j| ≤ Λ) ∧ ∀ N, InBlock J m N →
    |u N - ∑ j ∈ range (J + 1), p j * mesh N ^ j| ≤ Λ * mesh N ^ (J + 1)

variable {J m : ℕ} {Λ Λ' : ℝ} {u v : ℕ → ℝ}

/-- The constant is nonnegative. -/
theorem BlockApprox.nonneg (h : BlockApprox J m Λ u) : 0 ≤ Λ := by
  obtain ⟨p, hp, -⟩ := h
  exact (abs_nonneg _).trans (hp 0 (mem_range.mpr (Nat.succ_pos J)))

/-- The constant may be increased. -/
theorem BlockApprox.mono (h : BlockApprox J m Λ u) (hΛ : Λ ≤ Λ') : BlockApprox J m Λ' u := by
  obtain ⟨p, hp, h1⟩ := h
  exact ⟨p, fun j hj => (hp j hj).trans hΛ, fun N hN => (h1 N hN).trans
    (mul_le_mul_of_nonneg_right hΛ (pow_nonneg (mesh_nonneg N) _))⟩

/-- Changing the function by an error of higher order. -/
theorem BlockApprox.of_close (h : BlockApprox J m Λ v) (hΛ : 0 ≤ Λ')
    (huv : ∀ N, InBlock J m N → |u N - v N| ≤ Λ' * mesh N ^ (J + 1)) :
    BlockApprox J m (Λ + Λ') u := by
  obtain ⟨p, hp, h1⟩ := h
  refine ⟨p, fun j hj => (hp j hj).trans (by linarith), fun N hN => ?_⟩
  rw [show u N - ∑ j ∈ range (J + 1), p j * mesh N ^ j =
    (v N - ∑ j ∈ range (J + 1), p j * mesh N ^ j) + (u N - v N) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1 N hN) (huv N hN))

/-- Functions that agree on the range. -/
theorem BlockApprox.congr (h : BlockApprox J m Λ v) (huv : ∀ N, InBlock J m N → u N = v N) :
    BlockApprox J m Λ u := by
  obtain ⟨p, hp, h1⟩ := h
  exact ⟨p, hp, fun N hN => by rw [huv N hN]; exact h1 N hN⟩

/-- Powers of the mesh. -/
theorem blockApprox_pow (J m k : ℕ) : BlockApprox J m 1 fun N => mesh N ^ k := by
  rcases lt_or_ge k (J + 1) with hk | hk
  · refine ⟨fun j => if j = k then 1 else 0, fun j _ => ?_, fun N _ => ?_⟩
    · beta_reduce
      split_ifs <;> simp
    · beta_reduce
      rw [Finset.sum_eq_single k (fun j _ hj => by rw [if_neg hj, zero_mul])
        fun h => absurd (mem_range.mpr hk) h, if_pos rfl, one_mul, sub_self, abs_zero, one_mul]
      exact pow_nonneg (mesh_nonneg N) _
  · refine ⟨fun _ => 0, fun j _ => by simp, fun N _ => ?_⟩
    simp only [zero_mul, sum_const_zero, sub_zero, one_mul]
    rw [abs_of_nonneg (pow_nonneg (mesh_nonneg N) _)]
    exact pow_le_pow_of_le_one (mesh_nonneg N) (mesh_le_one N) hk

/-- Multiples. -/
theorem BlockApprox.const_mul (h : BlockApprox J m Λ u) (c : ℝ) :
    BlockApprox J m (|c| * Λ) fun N => c * u N := by
  obtain ⟨p, hp, h1⟩ := h
  refine ⟨fun j => c * p j, fun j hj => ?_, fun N hN => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hp j hj) (abs_nonneg c)
  · have h2 : c * u N - ∑ j ∈ range (J + 1), c * p j * mesh N ^ j =
        c * (u N - ∑ j ∈ range (J + 1), p j * mesh N ^ j) := by
      rw [mul_sub, Finset.mul_sum]
      simp only [mul_assoc]
    rw [h2, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 N hN) (abs_nonneg c)

/-- Constants. -/
theorem blockApprox_const (J m : ℕ) (c : ℝ) : BlockApprox J m |c| fun _ => c := by
  have h := (blockApprox_pow J m 0).const_mul c
  simpa using h

/-- Finite sums. -/
theorem blockApprox_sum {ι : Type*} (s : Finset ι) {Λ : ι → ℝ} {u : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, BlockApprox J m (Λ i) (u i)) :
    BlockApprox J m (∑ i ∈ s, Λ i) fun N => ∑ i ∈ s, u i N := by
  classical
  choose! p hp h1 using h
  refine ⟨fun j => ∑ i ∈ s, p i j, fun j hj => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => hp i hi j hj), fun N hN => ?_⟩
  have h2 : ∑ i ∈ s, u i N - ∑ j ∈ range (J + 1), (∑ i ∈ s, p i j) * mesh N ^ j =
      ∑ i ∈ s, (u i N - ∑ j ∈ range (J + 1), p i j * mesh N ^ j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := s)]
    simp only [Finset.sum_mul]
  rw [h2, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h1 i hi N hN)

/-- Sums of two functions. -/
theorem BlockApprox.add (h : BlockApprox J m Λ u) (h' : BlockApprox J m Λ' v) :
    BlockApprox J m (Λ + Λ') fun N => u N + v N := by
  have h1 := blockApprox_sum (Finset.univ : Finset (Fin 2)) (Λ := ![Λ, Λ']) (u := ![u, v])
    (J := J) (m := m) fun i _ => by
      refine Fin.cases h (fun i => ?_) i
      have : i = 0 := Subsingleton.elim _ _
      subst this
      exact h'
  simpa [Fin.sum_univ_two] using h1

/-- Values of polynomials in the mesh. -/
theorem abs_blockSum_le {p : ℕ → ℝ} (hp : ∀ j ∈ range (J + 1), |p j| ≤ Λ) (N : ℕ) :
    |∑ j ∈ range (J + 1), p j * mesh N ^ j| ≤ (J + 1) * Λ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans_eq
    (by rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; rfl))
  have h0 := (abs_nonneg _).trans (hp j hj)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (mesh_nonneg N) _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (mesh_nonneg N) (mesh_le_one N))).trans
    (hp j hj)

/-- Approximated functions are bounded on the range. -/
theorem BlockApprox.abs_le (h : BlockApprox J m Λ u) {N : ℕ} (hN : InBlock J m N) :
    |u N| ≤ (J + 2) * Λ := by
  have h0 := h.nonneg
  obtain ⟨p, hp, h1⟩ := h
  have h2 := abs_blockSum_le hp N
  have h3 := (h1 N hN).trans (mul_le_of_le_one_right h0
    (pow_le_one₀ (mesh_nonneg N) (mesh_le_one N)))
  calc |u N| = |(u N - ∑ j ∈ range (J + 1), p j * mesh N ^ j) +
        ∑ j ∈ range (J + 1), p j * mesh N ^ j| := by rw [sub_add_cancel]
    _ ≤ Λ + (J + 1) * Λ := (abs_add_le _ _).trans (add_le_add h3 h2)
    _ = _ := by ring

/-- Products. -/
theorem BlockApprox.mul (h : BlockApprox J m Λ u) (h' : BlockApprox J m Λ' v) :
    BlockApprox J m ((J + 2) ^ 2 * (Λ * Λ')) fun N => u N * v N := by
  have h0 := h.nonneg
  have h0' := h'.nonneg
  have hu := fun N hN => h.abs_le (N := N) hN
  obtain ⟨p, hp, h1⟩ := h
  obtain ⟨q, hq, h2⟩ := h'
  have h3 : BlockApprox J m ((J + 1) * ((J + 1) * (Λ * Λ'))) fun N =>
      ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1), p i * q j * mesh N ^ (i + j) := by
    refine (blockApprox_sum (range (J + 1)) (Λ := fun _ => (J + 1) * (Λ * Λ')) fun i hi =>
      (blockApprox_sum (range (J + 1)) (Λ := fun _ => Λ * Λ') fun j hj =>
        ((blockApprox_pow J m (i + j)).const_mul (p i * q j)).mono ?_).mono ?_).mono ?_
    · rw [mul_one, abs_mul]
      exact mul_le_mul (hp i hi) (hq j hj) (abs_nonneg _) h0
    · simp
    · simp
  refine (h3.of_close (Λ' := (2 * J + 3) * (Λ * Λ')) (by positivity) fun N hN => ?_).mono
    (le_of_eq (by ring))
  have hx := pow_nonneg (mesh_nonneg N) (J + 1)
  have h4 : ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1), p i * q j * mesh N ^ (i + j) =
      (∑ i ∈ range (J + 1), p i * mesh N ^ i) * ∑ j ∈ range (J + 1), q j * mesh N ^ j := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h4, show ∀ a b P Q : ℝ, a * b - P * Q = a * (b - Q) + (a - P) * Q by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc |u N| * |_| + |_| * |_| ≤ (J + 2) * Λ * (Λ' * mesh N ^ (J + 1)) +
        Λ * mesh N ^ (J + 1) * ((J + 1) * Λ') :=
        add_le_add (mul_le_mul (hu N hN) (h2 N hN) (abs_nonneg _) (by positivity))
          (mul_le_mul (h1 N hN) (abs_blockSum_le hq N) (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- Products of finitely many functions with a common constant. -/
theorem blockApprox_prod {r : ℕ} {u : Fin r → ℕ → ℝ} (h : ∀ k, BlockApprox J m Λ (u k)) :
    BlockApprox J m (((J + 2) ^ 2 * Λ) ^ r) fun N => ∏ k, u k N := by
  induction r with
  | zero => simpa using blockApprox_const J m 1
  | succ r ih =>
    have h1 := (h 0).mul (ih fun k => h k.succ)
    simp only [Fin.prod_univ_succ]
    exact h1.mono (le_of_eq (by ring))

/-- Growth at most like a power. -/
def Moderate (Λ : ℕ → ℝ) : Prop := ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ m, |Λ m| ≤ C * (m + 1) ^ k

/-- Smaller functions have moderate growth. -/
theorem Moderate.mono {Λ Λ' : ℕ → ℝ} (h : Moderate Λ) (h' : ∀ m, |Λ' m| ≤ Λ m) :
    Moderate Λ' := by
  obtain ⟨C, k, hC, h⟩ := h
  exact ⟨C, k, hC, fun m => (h' m).trans ((le_abs_self _).trans (h m))⟩

/-- Constants have moderate growth. -/
theorem moderate_const (c : ℝ) : Moderate fun _ => c := ⟨|c|, 0, abs_nonneg c, by simp⟩

/-- The index has moderate growth. -/
theorem moderate_id : Moderate fun m => m :=
  ⟨1, 1, zero_le_one, fun m => by rw [Nat.abs_cast]; simp⟩

/-- Sums have moderate growth. -/
theorem Moderate.add {Λ Λ' : ℕ → ℝ} (h : Moderate Λ) (h' : Moderate Λ') :
    Moderate fun m => Λ m + Λ' m := by
  obtain ⟨C, k, hC, h⟩ := h
  obtain ⟨C', k', hC', h'⟩ := h'
  refine ⟨C + C', max k k', add_nonneg hC hC', fun m => ?_⟩
  have h1 : (1 : ℝ) ≤ m + 1 := by linarith [m.cast_nonneg (α := ℝ)]
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((h m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC))
    ((h' m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hC')))

/-- Products have moderate growth. -/
theorem Moderate.mul {Λ Λ' : ℕ → ℝ} (h : Moderate Λ) (h' : Moderate Λ') :
    Moderate fun m => Λ m * Λ' m := by
  obtain ⟨C, k, hC, h⟩ := h
  obtain ⟨C', k', hC', h'⟩ := h'
  refine ⟨C * C', k + k', mul_nonneg hC hC', fun m => ?_⟩
  rw [abs_mul]
  calc _ ≤ C * (m + 1) ^ k * (C' * (m + 1) ^ k') :=
        mul_le_mul (h m) (h' m) (abs_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- Powers have moderate growth. -/
theorem Moderate.pow {Λ : ℕ → ℝ} (h : Moderate Λ) (r : ℕ) : Moderate fun m => Λ m ^ r := by
  induction r with
  | zero => simpa using moderate_const 1
  | succ r ih => simpa only [pow_succ] using ih.mul h

/-- Finite sums have moderate growth. -/
theorem moderate_sum {ι : Type*} (s : Finset ι) {Λ : ι → ℕ → ℝ} (h : ∀ i ∈ s, Moderate (Λ i)) :
    Moderate fun m => ∑ i ∈ s, Λ i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using moderate_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Exponential decay beats moderate growth. -/
theorem Moderate.exists_mul_pow_le {Λ : ℕ → ℝ} (h : Moderate Λ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m, |Λ m| * q ^ m ≤ C := by
  obtain ⟨C, k, hC, h⟩ := h
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ k * q ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_nonneg hq0])
  obtain ⟨B, hB⟩ := h1.bddAbove_range
  have hB' (m : ℕ) : (m : ℝ) ^ k * q ^ m ≤ B := hB ⟨m, rfl⟩
  have hB0 : 0 ≤ B := (mul_nonneg (pow_nonneg (Nat.cast_nonneg 0) k) (pow_nonneg hq0 0)).trans
    (hB' 0)
  refine ⟨C * (2 ^ k * (B + 1)), by positivity, fun m => ?_⟩
  refine (mul_le_mul_of_nonneg_right (h m) (pow_nonneg hq0 m)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hqm : q ^ m ≤ 1 := pow_le_one₀ hq0 hq1.le
  have hqm0 : 0 ≤ q ^ m := pow_nonneg hq0 m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]
    nlinarith
  · have h2 : ((m : ℝ) + 1) ^ k ≤ 2 ^ k * (m : ℝ) ^ k := by
      rw [← mul_pow]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact pow_le_pow_left₀ (by positivity) (by linarith) k
    calc ((m : ℝ) + 1) ^ k * q ^ m ≤ 2 ^ k * (m : ℝ) ^ k * q ^ m :=
          mul_le_mul_of_nonneg_right h2 hqm0
      _ = 2 ^ k * ((m : ℝ) ^ k * q ^ m) := by ring
      _ ≤ 2 ^ k * (B + 1) := mul_le_mul_of_nonneg_left (by linarith [hB' m]) (by positivity)

/-- The mesh on a dyadic range. -/
theorem mesh_le_dyadicRoot {N : ℕ} (hN : 2 ^ m ≤ N) : mesh N ≤ dyadicRoot ^ (2 * m) := by
  have h3 := inv_sqrt_mul_two_pow 1 m
  rw [one_mul, Real.sqrt_one, inv_one, mul_one] at h3
  rw [← h3]
  refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
  exact_mod_cast hN

/-- **Expansions with moderate constants suffice.** -/
theorem locallyPolynomial_of_blockApprox {u : ℕ → ℝ} {J m₀ : ℕ} {Λ : ℕ → ℝ} (hΛ : Moderate Λ)
    (h : ∀ m ≥ m₀, BlockApprox J m (Λ m) u) : LocallyPolynomial u J := by
  obtain ⟨C, hC, h1⟩ := hΛ.exists_mul_pow_le dyadicRoot_pos.le dyadicRoot_lt_one
  choose! p _ hp using h
  refine ⟨C, m₀, fun m hm => ⟨fun j => p m j, fun N h2 h3 => ?_⟩⟩
  have h4 := hp m hm N ⟨h2, h3⟩
  rw [Finset.sum_range] at h4
  refine h4.trans ?_
  have h5 : mesh N ^ (J + 1) ≤ dyadicRoot ^ m * dyadicRoot ^ ((2 * J + 1) * m) := by
    refine (pow_le_pow_left₀ (mesh_nonneg N) (mesh_le_dyadicRoot h2) _).trans (le_of_eq ?_)
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  calc Λ m * mesh N ^ (J + 1) ≤ |Λ m| * (dyadicRoot ^ m * dyadicRoot ^ ((2 * J + 1) * m)) :=
        mul_le_mul (le_abs_self _) h5 (pow_nonneg (mesh_nonneg N) _) (abs_nonneg _)
    _ = |Λ m| * dyadicRoot ^ m * dyadicRoot ^ ((2 * J + 1) * m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h1 m) (pow_nonneg dyadicRoot_pos.le _)

end HearingTetrahedra.BridgeGerm
