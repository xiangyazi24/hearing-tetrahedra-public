import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module

/-!
# Closed paths that meet three sides of a face

Four vectors with sum zero are the gradients of the barycentric coordinates of a tetrahedron. If
three points of one face lie on its three sides, the bounds for single gradients and for sums of
two gradients give a lower bound for the perimeter of the three points.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Three points whose squared distances are less than `N`, two of them with sum at most `N`, lie
in an open disc of squared radius `N / 4`. -/
theorem exists_close_point {P Q : V} {N : ℝ} (hP : ‖P‖ ^ 2 < N) (hQ : ‖Q‖ ^ 2 < N)
    (hPQ : ‖P - Q‖ ^ 2 < N)
    (h : ‖P‖ ^ 2 + ‖Q‖ ^ 2 ≤ N ∨ ‖P‖ ^ 2 + ‖P - Q‖ ^ 2 ≤ N) :
    ∃ z : V, ‖z‖ ^ 2 < N / 4 ∧ ‖z - P‖ ^ 2 < N / 4 ∧ ‖z - Q‖ ^ 2 < N / 4 := by
  have hC := norm_sub_sq_real P Q
  set A := ‖P‖ ^ 2 with hA
  set B := ‖Q‖ ^ 2 with hB
  set x := ⟪P, Q⟫ with hx
  have hhalf (w : V) : ‖(1 / 2 : ℝ) • w‖ ^ 2 = ‖w‖ ^ 2 / 4 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rcases le_or_gt x 0 with h0 | h0
  · refine ⟨(1 / 2 : ℝ) • (P + Q), ?_, ?_, ?_⟩
    · rw [hhalf, norm_add_sq_real]
      linarith
    · rw [show (1 / 2 : ℝ) • (P + Q) - P = (1 / 2 : ℝ) • (Q - P) by module, hhalf, norm_sub_rev]
      linarith
    · rw [show (1 / 2 : ℝ) • (P + Q) - Q = (1 / 2 : ℝ) • (P - Q) by module, hhalf]
      linarith
  rcases le_or_gt A x with h1 | h1
  · refine ⟨(1 / 2 : ℝ) • Q, ?_, ?_, ?_⟩
    · rw [hhalf]
      linarith
    · rw [norm_sub_rev, norm_sub_sq_real, hhalf, real_inner_smul_right]
      linarith
    · rw [show (1 / 2 : ℝ) • Q - Q = (1 / 2 : ℝ) • (-Q) by module, hhalf, norm_neg]
      linarith
  rcases le_or_gt B x with h2 | h2
  · refine ⟨(1 / 2 : ℝ) • P, ?_, ?_, ?_⟩
    · rw [hhalf]
      linarith
    · rw [show (1 / 2 : ℝ) • P - P = (1 / 2 : ℝ) • (-P) by module, hhalf, norm_neg]
      linarith
    · rw [norm_sub_sq_real, hhalf, real_inner_smul_left]
      linarith
  have hD : 0 < A * B - x ^ 2 := by nlinarith
  set D := A * B - x ^ 2 with hDe
  let z : V := (B * (A - x) / (2 * D)) • P + (A * (B - x) / (2 * D)) • Q
  have hzP : ⟪z, P⟫ = A / 2 := by
    simp only [z, inner_add_left, real_inner_smul_left]
    rw [real_inner_self_eq_norm_sq, real_inner_comm, ← hA, ← hx]
    field_simp
    rw [hDe]
    ring
  have hzQ : ⟪z, Q⟫ = B / 2 := by
    simp only [z, inner_add_left, real_inner_smul_left]
    rw [real_inner_self_eq_norm_sq, ← hB, ← hx]
    field_simp
    rw [hDe]
    ring
  have hzz : ‖z‖ ^ 2 = A * B * ‖P - Q‖ ^ 2 / (4 * D) := by
    have h3 : ⟪z, z⟫ = B * (A - x) / (2 * D) * ⟪z, P⟫ + A * (B - x) / (2 * D) * ⟪z, Q⟫ := by
      conv_lhs => rw [show z = (B * (A - x) / (2 * D)) • P + (A * (B - x) / (2 * D)) • Q from rfl]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm z P,
        real_inner_comm z Q]
    rw [← real_inner_self_eq_norm_sq, h3, hzP, hzQ, hC]
    field_simp
    ring
  have hx1 : 0 < x * (A * (B - x) + B * (A - x)) := by
    have := mul_pos (h0.trans h1) (sub_pos.mpr h2)
    have := mul_pos (h0.trans h2) (sub_pos.mpr h1)
    positivity
  have hx2 : 0 < (A - x) * (A * (B - x) + ‖P - Q‖ ^ 2 * x) := by
    have h3 := mul_pos (h0.trans h1) (sub_pos.mpr h2)
    have h4 : 0 < ‖P - Q‖ ^ 2 * x := mul_pos (by rw [hC]; linarith) h0
    exact mul_pos (sub_pos.mpr h1) (add_pos h3 h4)
  have hkey : A * B * ‖P - Q‖ ^ 2 < N * D := by
    rcases h with h | h
    · have h3 := mul_le_mul_of_nonneg_right h hD.le
      rw [hC]
      rw [hDe] at h3 ⊢
      nlinarith
    · have h3 := mul_le_mul_of_nonneg_right h hD.le
      rw [hC] at h3 hx2 ⊢
      rw [hDe] at h3 ⊢
      nlinarith
  have hz : ‖z‖ ^ 2 < N / 4 := by
    rw [hzz, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨z, hz, ?_, ?_⟩
  · rw [norm_sub_sq_real, hzP]
    linarith
  · rw [norm_sub_sq_real, hzQ]
    linarith

private theorem pair_bound {a s a' s' m N : ℝ} (hm : 0 < m) (h : a * m ≤ 2 * s ^ 2) (hs : s ≤ 0)
    (hs' : 0 ≤ s + s' + m) (hN : a' + 2 * s' + m ≤ N) :
    (a - s ^ 2 / m) + (a' - s' ^ 2 / m) ≤ N := by
  have h1 : a ≤ 2 * s ^ 2 / m := (le_div_iff₀ hm).mpr h
  have h2 : s ^ 2 ≤ (s' + m) ^ 2 := by nlinarith
  have h3 : s ^ 2 / m ≤ s' ^ 2 / m + 2 * s' + m := by
    rw [div_le_iff₀ hm, add_mul, add_mul, div_mul_cancel₀ _ hm.ne']
    linarith
  have h4 : 2 * s ^ 2 / m = s ^ 2 / m + s ^ 2 / m := by ring
  linarith

private theorem single_bound {a s m N : ℝ} (hm : 0 < m) (h : a ≤ N) (hN : a + 2 * s + m ≤ N) :
    a - s ^ 2 / m < N := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    linarith
  · have : 0 < s ^ 2 / m := by positivity
    linarith

/-- **Three sides of a face.** The vectors `n, g₁, g₂, g₃` have sum zero, single vectors and sums of
two vectors have norm at most `2 / L`, the angle between the faces `n` and `gᵢ` is at most a right
angle for all `i` and at most half a right angle for one `i`. Then three points on the three sides
of the face `n` have perimeter greater than `L`. -/
theorem not_perimeter_le {n g₁ g₂ g₃ X₁ X₂ X₃ : V} {L : ℝ} (hL : 0 < L)
    (hsum : n + g₁ + g₂ + g₃ = 0) (hn : n ≠ 0)
    (h₁ : ‖g₁‖ ^ 2 ≤ 4 / L ^ 2) (h₂ : ‖g₂‖ ^ 2 ≤ 4 / L ^ 2) (h₃ : ‖g₃‖ ^ 2 ≤ 4 / L ^ 2)
    (k₁ : ‖n + g₁‖ ^ 2 ≤ 4 / L ^ 2) (k₂ : ‖n + g₂‖ ^ 2 ≤ 4 / L ^ 2)
    (k₃ : ‖n + g₃‖ ^ 2 ≤ 4 / L ^ 2)
    (i₁ : ⟪g₁, n⟫ ≤ 0) (i₂ : ⟪g₂, n⟫ ≤ 0) (i₃ : ⟪g₃, n⟫ ≤ 0)
    (hbig : ‖g₁‖ ^ 2 * ‖n‖ ^ 2 ≤ 2 * ⟪g₁, n⟫ ^ 2 ∨ ‖g₂‖ ^ 2 * ‖n‖ ^ 2 ≤ 2 * ⟪g₂, n⟫ ^ 2 ∨
      ‖g₃‖ ^ 2 * ‖n‖ ^ 2 ≤ 2 * ⟪g₃, n⟫ ^ 2)
    (e₁ : ⟪n, X₂ - X₁⟫ = 0) (e₂ : ⟪n, X₂ - X₃⟫ = 0)
    (hone : ⟪g₁, X₂ - X₁⟫ + ⟪g₃, X₂ - X₃⟫ = 1) :
    ¬ dist X₁ X₂ + dist X₂ X₃ + dist X₃ X₁ ≤ L := by
  intro hper
  set N : ℝ := 4 / L ^ 2 with hN
  set m : ℝ := ‖n‖ ^ 2 with hm
  have hm0 : 0 < m := by
    have := norm_pos_iff.mpr hn
    positivity
  let p : V → V := fun g => g - (⟪g, n⟫ / m) • n
  have hp (g : V) : ‖p g‖ ^ 2 = ‖g‖ ^ 2 - ⟪g, n⟫ ^ 2 / m := by
    simp only [p]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hm]
    field_simp
    ring
  have hpw (g w : V) (hw : ⟪n, w⟫ = 0) : ⟪p g, w⟫ = ⟪g, w⟫ := by
    simp only [p]
    rw [inner_sub_left, real_inner_smul_left, hw, mul_zero, sub_zero]
  have hk (g : V) : ‖n + g‖ ^ 2 = ‖g‖ ^ 2 + 2 * ⟪g, n⟫ + m := by
    rw [norm_add_sq_real, real_inner_comm]
    ring
  have hs : m + ⟪g₁, n⟫ + ⟪g₂, n⟫ + ⟪g₃, n⟫ = 0 := by
    have h := congrArg (fun w => ⟪w, n⟫) hsum
    simp only [inner_add_left, inner_zero_left] at h
    rwa [real_inner_self_eq_norm_sq] at h
  have hp2 : -p g₁ - p g₃ = p g₂ := by
    have h : g₁ = -n - g₂ - g₃ := by
      linear_combination (norm := module) hsum
    have h' : ⟪g₁, n⟫ / m = -1 - ⟪g₂, n⟫ / m - ⟪g₃, n⟫ / m := by
      field_simp
      linarith
    simp only [p]
    rw [h', h]
    module
  rw [hk] at k₁ k₂ k₃
  obtain ⟨z, hz₀, hz₁, hz₃⟩ : ∃ z : V, ‖z‖ ^ 2 < N / 4 ∧ ‖z - -p g₁‖ ^ 2 < N / 4 ∧
      ‖z - p g₃‖ ^ 2 < N / 4 := by
    refine exists_close_point ?_ ?_ ?_ ?_
    · rw [norm_neg, hp]
      exact single_bound hm0 h₁ k₁
    · rw [hp]
      exact single_bound hm0 h₃ k₃
    · rw [hp2, hp]
      exact single_bound hm0 h₂ k₂
    · rw [hp2, norm_neg, hp, hp, hp]
      rcases hbig with h | h | h
      · exact Or.inl (pair_bound hm0 h i₁ (by linarith) k₃)
      · right
        rw [add_comm]
        exact pair_bound hm0 h i₂ (by linarith) k₁
      · left
        rw [add_comm]
        exact pair_bound hm0 h i₃ (by linarith) k₁
  have hr {w : V} (hw : ‖w‖ ^ 2 < N / 4) : ‖w‖ * L < 1 := by
    have h1 : ‖w‖ ^ 2 * L ^ 2 < 1 := by
      have h2 := mul_lt_mul_of_pos_right hw (pow_pos hL 2)
      have h3 : N / 4 * L ^ 2 = 1 := by
        rw [hN]
        field_simp
      linarith
    nlinarith [mul_nonneg (norm_nonneg w) hL.le]
  have hid : ⟪z - -p g₁, X₂ - X₁⟫ + ⟪z - p g₃, X₃ - X₂⟫ + ⟪z, X₁ - X₃⟫ = 1 := by
    rw [← hone, ← hpw g₁ _ e₁, ← hpw g₃ _ e₂]
    simp only [inner_sub_left, inner_sub_right, inner_neg_left]
    ring
  let ρ : ℝ := max ‖z‖ (max ‖z - -p g₁‖ ‖z - p g₃‖)
  have hρ : ρ * L < 1 := by
    have h : ρ = ‖z‖ ∨ ρ = ‖z - -p g₁‖ ∨ ρ = ‖z - p g₃‖ := by
      rcases max_choice ‖z‖ (max ‖z - -p g₁‖ ‖z - p g₃‖) with h | h
      · exact Or.inl h
      · rcases max_choice ‖z - -p g₁‖ ‖z - p g₃‖ with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases h with h | h | h <;> rw [h]
    exacts [hr hz₀, hr hz₁, hr hz₃]
  have hρ0 : 0 ≤ ρ := (norm_nonneg z).trans (le_max_left _ _)
  have hb {w d : V} (hw : ‖w‖ ≤ ρ) : ⟪w, d⟫ ≤ ρ * ‖d‖ :=
    (real_inner_le_norm w d).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg d))
  have b₁ := hb (d := X₂ - X₁) ((le_max_left _ _).trans (le_max_right ‖z‖ _) : ‖z - -p g₁‖ ≤ ρ)
  have b₂ := hb (d := X₃ - X₂) ((le_max_right _ _).trans (le_max_right ‖z‖ _) : ‖z - p g₃‖ ≤ ρ)
  have b₃ := hb (d := X₁ - X₃) (le_max_left _ _ : ‖z‖ ≤ ρ)
  rw [← dist_eq_norm, dist_comm] at b₁ b₂ b₃
  have h5 := mul_le_mul_of_nonneg_left hper hρ0
  linarith

end HearingTetrahedra.Wave.ImageEvaluation
