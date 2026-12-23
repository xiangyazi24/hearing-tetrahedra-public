import HearingTetrahedra.InsertionGerm.OddReading

/-!
# Approximations of a definite parity

Approximations on dyadic ranges by polynomials in the mesh that contain only powers of one parity.
-/

noncomputable section

open Finset

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

/-- Approximation by a polynomial in the mesh with powers of the parity of `δ` only. -/
def ParityApprox (δ J m : ℕ) (Λ : ℝ) (u : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℝ, (∀ j ∈ range (J + 1), |p j| ≤ Λ) ∧ (∀ j, Odd (j + δ) → p j = 0) ∧
    ∀ N, InBlock J m N → |u N - ∑ j ∈ range (J + 1), p j * mesh N ^ j| ≤ Λ * mesh N ^ (J + 1)

variable {δ δ' J m : ℕ} {Λ Λ' : ℝ} {u v : ℕ → ℝ}

/-- The parity may be forgotten. -/
theorem ParityApprox.blockApprox (h : ParityApprox δ J m Λ u) : BlockApprox J m Λ u := by
  obtain ⟨p, hp, -, h1⟩ := h
  exact ⟨p, hp, h1⟩

/-- The parity matters only modulo two. -/
theorem ParityApprox.of_even (h : ParityApprox δ J m Λ u) (hδ : Even (δ + δ')) :
    ParityApprox δ' J m Λ u := by
  obtain ⟨p, hp, hp', h1⟩ := h
  refine ⟨p, hp, fun j hj => hp' j ?_, h1⟩
  rw [Nat.odd_iff] at hj ⊢
  rw [Nat.even_iff] at hδ
  omega

/-- Approximations by even polynomials have vanishing odd coefficients. -/
theorem ParityApprox.oddApprox (h : ParityApprox 0 J m Λ u) :
    OddApprox J m Λ (fun _ => 0) u := by
  obtain ⟨p, hp, hp', h1⟩ := h
  exact ⟨p, hp, fun n _ => hp' _ ⟨n, rfl⟩, h1⟩

/-- The constant may be increased. -/
theorem ParityApprox.mono (h : ParityApprox δ J m Λ u) (hΛ : Λ ≤ Λ') :
    ParityApprox δ J m Λ' u := by
  obtain ⟨p, hp, hp', h1⟩ := h
  exact ⟨p, fun j hj => (hp j hj).trans hΛ, hp', fun N hN => (h1 N hN).trans
    (mul_le_mul_of_nonneg_right hΛ (pow_nonneg (mesh_nonneg N) _))⟩

/-- Changing the function by an error of higher order. -/
theorem ParityApprox.of_close (h : ParityApprox δ J m Λ v) (hΛ : 0 ≤ Λ')
    (huv : ∀ N, InBlock J m N → |u N - v N| ≤ Λ' * mesh N ^ (J + 1)) :
    ParityApprox δ J m (Λ + Λ') u := by
  obtain ⟨p, hp, hp', h1⟩ := h
  refine ⟨p, fun j hj => (hp j hj).trans (by linarith), hp', fun N hN => ?_⟩
  rw [show u N - ∑ j ∈ range (J + 1), p j * mesh N ^ j =
    (v N - ∑ j ∈ range (J + 1), p j * mesh N ^ j) + (u N - v N) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1 N hN) (huv N hN))

/-- Functions that agree on the range. -/
theorem ParityApprox.congr (h : ParityApprox δ J m Λ v) (huv : ∀ N, InBlock J m N → u N = v N) :
    ParityApprox δ J m Λ u := by
  obtain ⟨p, hp, hp', h1⟩ := h
  exact ⟨p, hp, hp', fun N hN => by rw [huv N hN]; exact h1 N hN⟩

/-- The zero function has every parity. -/
theorem parityApprox_zero (δ J m : ℕ) (hΛ : 0 ≤ Λ) : ParityApprox δ J m Λ fun _ => 0 :=
  ⟨fun _ => 0, fun _ _ => by rwa [abs_zero], fun _ _ => rfl, fun N _ => by
    simpa using mul_nonneg hΛ (pow_nonneg (mesh_nonneg N) (J + 1))⟩

/-- Powers of the mesh. -/
theorem parityApprox_pow (J m k : ℕ) : ParityApprox k J m 1 fun N => mesh N ^ k := by
  rcases lt_or_ge k (J + 1) with hk | hk
  · refine ⟨fun j => if j = k then 1 else 0, fun j _ => ?_, fun j hj => ?_, fun N _ => ?_⟩
    · beta_reduce
      split_ifs <;> simp
    · beta_reduce
      rw [if_neg]
      rintro rfl
      exact (Nat.not_odd_iff_even.mpr ⟨j, rfl⟩) hj
    · beta_reduce
      rw [Finset.sum_eq_single k (fun j _ hj => by rw [if_neg hj, zero_mul])
        fun h => absurd (mem_range.mpr hk) h, if_pos rfl, one_mul, sub_self, abs_zero, one_mul]
      exact pow_nonneg (mesh_nonneg N) _
  · refine ⟨fun _ => 0, fun j _ => by simp, fun _ _ => rfl, fun N _ => ?_⟩
    simp only [zero_mul, sum_const_zero, sub_zero, one_mul]
    rw [abs_of_nonneg (pow_nonneg (mesh_nonneg N) _)]
    exact pow_le_pow_of_le_one (mesh_nonneg N) (mesh_le_one N) hk

/-- Multiples. -/
theorem ParityApprox.const_mul (h : ParityApprox δ J m Λ u) (c : ℝ) :
    ParityApprox δ J m (|c| * Λ) fun N => c * u N := by
  obtain ⟨p, hp, hp', h1⟩ := h
  refine ⟨fun j => c * p j, fun j hj => ?_, fun j hj => ?_, fun N hN => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hp j hj) (abs_nonneg c)
  · beta_reduce
    rw [hp' j hj, mul_zero]
  · have h2 : c * u N - ∑ j ∈ range (J + 1), c * p j * mesh N ^ j =
        c * (u N - ∑ j ∈ range (J + 1), p j * mesh N ^ j) := by
      rw [mul_sub, Finset.mul_sum]
      simp only [mul_assoc]
    rw [h2, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 N hN) (abs_nonneg c)

/-- Constants. -/
theorem parityApprox_const (J m : ℕ) (c : ℝ) : ParityApprox 0 J m |c| fun _ => c := by
  have h := (parityApprox_pow J m 0).const_mul c
  simpa using h

/-- Finite sums. -/
theorem parityApprox_sum {ι : Type*} (s : Finset ι) {Λ : ι → ℝ} {u : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, ParityApprox δ J m (Λ i) (u i)) :
    ParityApprox δ J m (∑ i ∈ s, Λ i) fun N => ∑ i ∈ s, u i N := by
  classical
  choose! p hp hp' h1 using h
  refine ⟨fun j => ∑ i ∈ s, p i j, fun j hj => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => hp i hi j hj), fun j hj =>
      Finset.sum_eq_zero fun i hi => hp' i hi j hj, fun N hN => ?_⟩
  have h2 : ∑ i ∈ s, u i N - ∑ j ∈ range (J + 1), (∑ i ∈ s, p i j) * mesh N ^ j =
      ∑ i ∈ s, (u i N - ∑ j ∈ range (J + 1), p i j * mesh N ^ j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := s)]
    simp only [Finset.sum_mul]
  rw [h2, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h1 i hi N hN)

/-- Sums of two functions. -/
theorem ParityApprox.add (h : ParityApprox δ J m Λ u) (h' : ParityApprox δ J m Λ' v) :
    ParityApprox δ J m (Λ + Λ') fun N => u N + v N := by
  have h1 := parityApprox_sum (Finset.univ : Finset (Fin 2)) (Λ := ![Λ, Λ']) (u := ![u, v])
    (δ := δ) (J := J) (m := m) fun i _ => by
      refine Fin.cases h (fun i => ?_) i
      have : i = 0 := Subsingleton.elim _ _
      subst this
      exact h'
  simpa [Fin.sum_univ_two] using h1

/-- Products. -/
theorem ParityApprox.mul (h : ParityApprox δ J m Λ u) (h' : ParityApprox δ' J m Λ' v) :
    ParityApprox (δ + δ') J m ((J + 2) ^ 2 * (Λ * Λ')) fun N => u N * v N := by
  have h0 := h.blockApprox.nonneg
  have h0' := h'.blockApprox.nonneg
  have hu := fun N hN => h.blockApprox.abs_le (N := N) hN
  obtain ⟨p, hp, hp', h1⟩ := h
  obtain ⟨q, hq, hq', h2⟩ := h'
  have hterm : ∀ i ∈ range (J + 1), ∀ j ∈ range (J + 1),
      ParityApprox (δ + δ') J m (Λ * Λ') fun N => p i * q j * mesh N ^ (i + j) := by
    intro i hi j hj
    by_cases hodd : Odd (i + j + (δ + δ'))
    · have h3 : p i * q j = 0 := by
        rcases Nat.even_or_odd (i + δ) with h4 | h4
        · rw [hq' j (by rw [Nat.even_iff] at h4; rw [Nat.odd_iff] at hodd ⊢; omega), mul_zero]
        · rw [hp' i h4, zero_mul]
      refine (parityApprox_zero (δ + δ') J m (mul_nonneg h0 h0')).congr fun N _ => ?_
      rw [h3, zero_mul]
    · refine (((parityApprox_pow J m (i + j)).const_mul (p i * q j)).mono ?_).of_even
        (Nat.not_odd_iff_even.mp hodd)
      rw [mul_one, abs_mul]
      exact mul_le_mul (hp i hi) (hq j hj) (abs_nonneg _) h0
  have h3 : ParityApprox (δ + δ') J m ((J + 1) * ((J + 1) * (Λ * Λ'))) fun N =>
      ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1), p i * q j * mesh N ^ (i + j) := by
    refine (parityApprox_sum (range (J + 1)) (Λ := fun _ => (J + 1) * (Λ * Λ')) fun i hi =>
      (parityApprox_sum (range (J + 1)) (Λ := fun _ => Λ * Λ') fun j hj =>
        hterm i hi j hj).mono ?_).mono ?_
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
theorem parityApprox_prod {r : ℕ} {δ : Fin r → ℕ} {u : Fin r → ℕ → ℝ}
    (h : ∀ k, ParityApprox (δ k) J m Λ (u k)) :
    ParityApprox (∑ k, δ k) J m (((J + 2) ^ 2 * Λ) ^ r) fun N => ∏ k, u k N := by
  induction r with
  | zero => simpa using parityApprox_const J m 1
  | succ r ih =>
    have h1 := (h 0).mul (ih fun k => h k.succ)
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ]
    exact h1.mono (le_of_eq (by ring))

end HearingTetrahedra.InsertionGerm
