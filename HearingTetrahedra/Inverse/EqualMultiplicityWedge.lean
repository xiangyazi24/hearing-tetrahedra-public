import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# The two-mirror wedge

The origin is the marked contact, `V` is the displacement to the common foot on
the mirror edge, and `n`, `m` are the outward unit normals of the mirror
planes, which pass through `V`.  A closed path from the origin to a point `P`
of the first plane, a point `R` of the second plane and back has length at
least `2‖V‖` when the wedge is not acute.  When its length is the unfolded
chord length two, its two legs have directions whose sum is a positive multiple
of `V`.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a right or obtuse wedge a closed path touching both planes has length
at least twice the distance to the wedge edge. -/
theorem two_mul_norm_le_of_wide_wedge {n m P R V : E} {a b : ℝ}
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : V = a • n + b • m) (hc : 0 ≤ ⟪n, m⟫)
    (hP : ⟪P, n⟫ = ⟪V, n⟫) (hR : ⟪R, m⟫ = ⟪V, m⟫) :
    2 * ‖V‖ ≤ ‖P‖ + ‖P - R‖ + ‖R‖ := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hmm : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm]; norm_num
  have hmn : ⟪m, n⟫ = ⟪n, m⟫ := real_inner_comm _ _
  rcases (norm_nonneg V).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  let W : E := a • n - b • m
  have hVV : ‖V‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * ⟪n, m⟫ := by
    rw [← real_inner_self_eq_norm_sq, hV]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hnn, hmm, hmn]
    ring
  have hWW : ‖W‖ ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * ⟪n, m⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [W, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hnn, hmm, hmn]
    ring
  have hWV : ‖W‖ ≤ ‖V‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hWW, hVV]
    have := mul_nonneg (mul_nonneg ha hb) hc
    linarith
  have h1 : ⟪P, V⟫ ≤ ‖P‖ * ‖V‖ := real_inner_le_norm _ _
  have h2 : ⟪R, V⟫ ≤ ‖R‖ * ‖V‖ := real_inner_le_norm _ _
  have h3 : ⟪P - R, W⟫ ≤ ‖P - R‖ * ‖V‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hWV (norm_nonneg _))
  have hsum : ⟪P, V⟫ + ⟪R, V⟫ + ⟪P - R, W⟫ = 2 * ‖V‖ ^ 2 := by
    have e1 : ⟪V, V⟫ = a * ⟪V, n⟫ + b * ⟪V, m⟫ := by
      conv_lhs => enter [3]; rw [hV]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [← real_inner_self_eq_norm_sq, e1, ← hP, ← hR, hV]
    simp only [W, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_right]
    ring
  have : (2 * ‖V‖) * ‖V‖ ≤ (‖P‖ + ‖P - R‖ + ‖R‖) * ‖V‖ := by nlinarith
  exact le_of_mul_le_mul_right this h0

/-- A vector whose inner product with a unit vector reaches its norm is
parallel to that unit vector. -/
theorem eq_norm_smul_of_inner_ge {P e : E} (he : ‖e‖ = 1) (h : ‖P‖ ≤ ⟪P, e⟫) :
    P = ‖P‖ • e := by
  have hs : ‖P - ‖P‖ • e‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he, norm_norm]
    nlinarith [norm_nonneg P]
  have hz : ‖P - ‖P‖ • e‖ = 0 := by
    have := sq_nonneg ‖P - ‖P‖ • e‖
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hs this)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- A closed path of length at most the chord length two has its legs along
the reflected chord directions. -/
theorem legs_of_chord {n m P R V u : E}
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hu : u = ⟪V, m⟫ • m - ⟪V, n⟫ • n) (hunit : ‖u‖ = 1)
    (hP : ⟪P, n⟫ = ⟪V, n⟫) (hR : ⟪R, m⟫ = ⟪V, m⟫)
    (hlen : ‖P‖ + ‖P - R‖ + ‖R‖ ≤ 2) :
    P = ‖P‖ • (u - (2 * ⟪u, n⟫) • n) ∧ R = ‖R‖ • ((2 * ⟪u, m⟫) • m - u) := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hmm : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm]; norm_num
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hunit]; norm_num
  have he1 : ‖u - (2 * ⟪u, n⟫) • n‖ = 1 := by
    have : ‖u - (2 * ⟪u, n⟫) • n‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hnn, huu, real_inner_comm u n]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have he2 : ‖(2 * ⟪u, m⟫) • m - u‖ = 1 := by
    have : ‖(2 * ⟪u, m⟫) • m - u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hmm, huu, real_inner_comm u m]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have h1 : ⟪P, u - (2 * ⟪u, n⟫) • n⟫ ≤ ‖P‖ := by
    simpa only [he1, mul_one] using real_inner_le_norm P (u - (2 * ⟪u, n⟫) • n)
  have h2 : ⟪R, (2 * ⟪u, m⟫) • m - u⟫ ≤ ‖R‖ := by
    simpa only [he2, mul_one] using real_inner_le_norm R ((2 * ⟪u, m⟫) • m - u)
  have h3 : -⟪P - R, u⟫ ≤ ‖P - R‖ := by
    have := real_inner_le_norm (P - R) (-u)
    rwa [inner_neg_right, norm_neg, hunit, mul_one] at this
  have hsum : ⟪P, u - (2 * ⟪u, n⟫) • n⟫ + ⟪R, (2 * ⟪u, m⟫) • m - u⟫ - ⟪P - R, u⟫ = 2 := by
    have e : ⟪u, u⟫ = ⟪V, m⟫ * ⟪u, m⟫ - ⟪V, n⟫ * ⟪u, n⟫ := by
      conv_lhs => enter [3]; rw [hu]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, hP, hR]
    linear_combination 2 * huu - 2 * e
  exact ⟨eq_norm_smul_of_inner_ge he1 (by linarith), eq_norm_smul_of_inner_ge he2 (by linarith)⟩

/-- At the chord length, a plane through the origin that keeps both contacts
on its inner side also keeps the wedge foot there.  If the origin lies on a
mirror plane, that plane must be perpendicular to the given one. -/
theorem foot_side_of_chord {n m P R V q : E} {a b : ℝ}
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : V = a • n + b • m)
    (hunit : ‖⟪V, m⟫ • m - ⟪V, n⟫ • n‖ = 1)
    (hVn : 0 ≤ ⟪V, n⟫) (hVm : 0 ≤ ⟪V, m⟫)
    (hP : ⟪P, n⟫ = ⟪V, n⟫) (hR : ⟪R, m⟫ = ⟪V, m⟫)
    (hlen : ‖P‖ + ‖P - R‖ + ‖R‖ ≤ 2)
    (hPq : ⟪P, q⟫ ≤ 0) (hRq : ⟪R, q⟫ ≤ 0)
    (hqn : ⟪V, n⟫ = 0 → ⟪n, q⟫ = 0) (hqm : ⟪V, m⟫ = 0 → ⟪m, q⟫ = 0) :
    ⟪V, q⟫ ≤ 0 := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hmm : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm]; norm_num
  have hmn : ⟪m, n⟫ = ⟪n, m⟫ := real_inner_comm _ _
  let u : E := ⟪V, m⟫ • m - ⟪V, n⟫ • n
  obtain ⟨hPe, hRe⟩ := legs_of_chord hn hm (u := u) rfl hunit hP hR hlen
  have hVq : ⟪V, q⟫ = a * ⟪n, q⟫ + b * ⟪m, q⟫ := by
    rw [hV, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  by_cases hP0 : P = 0
  · have hz : ⟪V, n⟫ = 0 := by rw [← hP, hP0, inner_zero_left]
    have hmpos : 0 < ⟪V, m⟫ := by
      refine lt_of_le_of_ne hVm fun h => ?_
      rw [hz, ← h] at hunit
      simp at hunit
    have hRpos : 0 < ‖R‖ := by
      apply norm_pos_iff.mpr
      intro h
      rw [h, inner_zero_left] at hR
      linarith
    have hue : u = ⟪V, m⟫ • m := by simp only [u, hz, zero_smul, sub_zero]
    rw [hRe, hue] at hRq
    simp only [inner_sub_left, real_inner_smul_left, hmm] at hRq
    have hmq : ⟪m, q⟫ ≤ 0 := by
      by_contra h
      have h' := lt_of_not_ge h
      have := mul_pos hRpos (mul_pos hmpos h')
      nlinarith
    rw [hVq, hqn hz]
    nlinarith
  by_cases hR0 : R = 0
  · have hz : ⟪V, m⟫ = 0 := by rw [← hR, hR0, inner_zero_left]
    have hnpos : 0 < ⟪V, n⟫ := by
      refine lt_of_le_of_ne hVn fun h => ?_
      rw [hz, ← h] at hunit
      simp at hunit
    have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
    have hue : u = -(⟪V, n⟫ • n) := by simp only [u, hz, zero_smul, zero_sub]
    rw [hPe, hue] at hPq
    simp only [inner_sub_left, inner_neg_left, real_inner_smul_left, hnn] at hPq
    have hnq : ⟪n, q⟫ ≤ 0 := by
      by_contra h
      have h' := lt_of_not_ge h
      have := mul_pos hPpos (mul_pos hnpos h')
      nlinarith
    rw [hVq, hqm hz]
    nlinarith
  have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  have hRpos : 0 < ‖R‖ := norm_pos_iff.mpr hR0
  rw [hPe, real_inner_smul_left] at hPq
  rw [hRe, real_inner_smul_left] at hRq
  have h1 : ⟪u - (2 * ⟪u, n⟫) • n, q⟫ ≤ 0 := by
    by_contra h
    linarith [mul_pos hPpos (lt_of_not_ge h)]
  have h2 : ⟪(2 * ⟪u, m⟫) • m - u, q⟫ ≤ 0 := by
    by_contra h
    linarith [mul_pos hRpos (lt_of_not_ge h)]
  have hVn' : ⟪V, n⟫ = a + b * ⟪n, m⟫ := by
    rw [hV, inner_add_left, real_inner_smul_left, real_inner_smul_left, hnn, hmn, mul_one]
  have hVm' : ⟪V, m⟫ = a * ⟪n, m⟫ + b := by
    rw [hV, inner_add_left, real_inner_smul_left, real_inner_smul_left, hmm, mul_one]
  have hun : ⟪u, n⟫ = -(a * (1 - ⟪n, m⟫ ^ 2)) := by
    simp only [u, inner_sub_left, real_inner_smul_left, hnn, hmn]
    rw [hVn', hVm']
    ring
  have hum : ⟪u, m⟫ = b * (1 - ⟪n, m⟫ ^ 2) := by
    simp only [u, inner_sub_left, real_inner_smul_left, hmm]
    rw [hVn', hVm']
    ring
  simp only [inner_sub_left, real_inner_smul_left, hun, hum] at h1 h2
  have h3 : (1 - ⟪n, m⟫ ^ 2) * ⟪V, q⟫ ≤ 0 := by
    rw [hVq]
    nlinarith
  have hc1 : |⟪n, m⟫| ≤ 1 := by
    simpa only [hn, hm, mul_one] using abs_real_inner_le_norm n m
  have hc2 : ⟪n, m⟫ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ⟪n, m⟫]
  have hc3 : ⟪n, m⟫ ^ 2 ≠ 1 := by
    intro h
    have hu0 : ⟪u, u⟫ = 0 := by
      have e : ⟪u, u⟫ = ⟪V, m⟫ * ⟪u, m⟫ - ⟪V, n⟫ * ⟪u, n⟫ := by
        conv_lhs => enter [3]; change ⟪V, m⟫ • m - ⟪V, n⟫ • n
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      rw [e, hun, hum, h]
      ring
    rw [real_inner_self_eq_norm_sq] at hu0
    have : ‖u‖ = 1 := hunit
    rw [this] at hu0
    norm_num at hu0
  have hc4 : 0 < 1 - ⟪n, m⟫ ^ 2 := by
    have := lt_of_le_of_ne hc2 hc3
    linarith
  by_contra h
  linarith [mul_pos hc4 (lt_of_not_ge h)]

end HearingTetrahedra.Inverse
