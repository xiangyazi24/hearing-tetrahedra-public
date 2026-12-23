import HearingTetrahedra.HeatPairs.ProfileIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The strict heat inequality in the area coordinates

The four cross cosines of a zero-defect partition and the three cosines of an all-zero singleton
with the same diameter, area sum and volume satisfy the identities of the two product
polynomials, and their parameters lie in the box of the Bernstein comparison.  The complete
scaled edge sums are therefore strictly ordered.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open Real
open scoped BigOperators

/-- The arithmetic-geometric mean inequality for three nonnegative numbers. -/
private theorem amgm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  nlinarith [mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hx (sq_nonneg (x - y)),
    mul_nonneg hx (sq_nonneg (x - z)), mul_nonneg hy (sq_nonneg (y - z)),
    mul_nonneg hy (sq_nonneg (x - y)), mul_nonneg hy (sq_nonneg (x - z)),
    mul_nonneg hz (sq_nonneg (y - z)), mul_nonneg hz (sq_nonneg (x - y)),
    mul_nonneg hz (sq_nonneg (x - z))]

/-- Three positive numbers on the unit sphere have sum in `(1, 7/4)` and product
below `1/5`. -/
private theorem singleton_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    1 < a + b + c ∧ a + b + c < 7 / 4 ∧ a * b * c < 1 / 5 := by
  have hab := mul_pos ha hb
  have hac := mul_pos ha hc
  have hbc := mul_pos hb hc
  have hk2 : (a + b + c) ^ 2 = 1 + 2 * (a * b + a * c + b * c) := by
    rw [← h]
    ring
  have hk3 : (a + b + c) ^ 2 ≤ 3 := by
    have h' : (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 =
        2 - 2 * (a * b + a * c + b * c) := by linear_combination 2 * h
    have hs : 0 ≤ (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 := by positivity
    linarith
  have hv : (a * b * c) ^ 2 ≤ 1 / 27 := by
    have h' := amgm_three (sq_nonneg a) (sq_nonneg b) (sq_nonneg c)
    rw [h] at h'
    have he : (a * b * c) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [hk2, one_pow]
    linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    norm_num
    linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    norm_num
    linarith

/-- At unit diameter the partition's shape sum strictly exceeds the singleton's. -/
theorem unit_shape_sum_lt {A B C D a b c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : A ^ 2 + B ^ 2 = 1) (h₂ : C ^ 2 + D ^ 2 = 1) (h₃ : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hprod : A * B * C * D = a * b * c) (hsum : A + B + C + D = 1 + a + b + c) :
    pairShape a + pairShape b + pairShape c <
      pairShape (A * C) + pairShape (A * D) + pairShape (B * C) +
        pairShape (B * D) := by
  obtain ⟨k, hk⟩ : ∃ k, a + b + c = k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, a * b * c = v := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, (A + B) * (C + D) - k = d := ⟨_, rfl⟩
  obtain ⟨hk₀, hk₁, hv5⟩ := singleton_bounds ha hb hc h₃
  rw [hk] at hk₀ hk₁
  rw [hv] at hv5
  have hv0 : 0 < v := by rw [← hv]; positivity
  have hkey : 4 * v = d * (2 + 2 * k + d) := by
    have hP : 2 * (A * B) = (A + B) ^ 2 - 1 := by linear_combination -h₁
    have hQ : 2 * (C * D) = (C + D) ^ 2 - 1 := by linear_combination -h₂
    have hkPQ : k = (A + B) + (C + D) - 1 := by linarith
    calc
      4 * v = (2 * (A * B)) * (2 * (C * D)) := by rw [← hv, ← hprod]; ring
      _ = ((A + B) ^ 2 - 1) * ((C + D) ^ 2 - 1) := by rw [hP, hQ]
      _ = d * (2 + 2 * k + d) := by rw [← hd, hkPQ]; ring
  have hfac : 0 < 2 + 2 * k + d := by
    have hPQ : 0 < (A + B) * (C + D) := by positivity
    linarith
  have hd₀ : 0 < d := by
    apply (mul_pos_iff_of_pos_right hfac).mp
    rw [← hkey]
    positivity
  have hdv : d < v := by
    have h := mul_pos hd₀ (by linarith : 0 < 2 * k - 2 + d)
    linarith
  have hd₁ : d < 1 / 5 := hdv.trans hv5
  have hvd : v = d * (2 + 2 * k + d) / 4 := by linarith
  have hAC := mul_pos hA hC
  have hAD := mul_pos hA hD
  have hBC := mul_pos hB hC
  have hBD := mul_pos hB hD
  have hsqz : (A * C) ^ 2 + (A * D) ^ 2 + (B * C) ^ 2 + (B * D) ^ 2 = 1 := by
    calc
      _ = (A ^ 2 + B ^ 2) * (C ^ 2 + D ^ 2) := by ring
      _ = 1 := by rw [h₁, h₂, one_mul]
  have e₁ : A * C + A * D + B * C + B * D = k + d := by rw [← hd]; ring
  have e₂ : (A * C) * (A * D) + (A * C) * (B * C) + (A * C) * (B * D) +
      (A * D) * (B * C) + (A * D) * (B * D) + (B * C) * (B * D) =
      (k ^ 2 - 1) / 2 + k * d + d ^ 2 / 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) e₁
    linear_combination (1 / 2) * h - (1 / 2) * hsqz
  have e₃ : (A * C) * (A * D) * (B * C) + (A * C) * (A * D) * (B * D) +
      (A * C) * (B * C) * (B * D) + (A * D) * (B * C) * (B * D) = (k + d) * v := by
    rw [← e₁, ← hv, ← hprod]
    ring
  have e₄ : (A * C) * (A * D) * (B * C) * (B * D) = v ^ 2 := by
    rw [← hv, ← hprod]
    ring
  have hlt {x : ℝ} (hx : x ^ 2 < 1) : x < 1 :=
    lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])
  have hmain := sum_pairShape_lt (z := ![A * C, A * D, B * C, B * D]) (u := ![a, b, c, 0])
    (by
      intro i
      fin_cases i
      exacts [hAC.le, hAD.le, hBC.le, hBD.le])
    (by
      have q1 := pow_pos hAC 2
      have q2 := pow_pos hAD 2
      have q3 := pow_pos hBC 2
      have q4 := pow_pos hBD 2
      have z1 : A * C < 1 := hlt (by linarith)
      have z2 : A * D < 1 := hlt (by linarith)
      have z3 : B * C < 1 := hlt (by linarith)
      have z4 : B * D < 1 := hlt (by linarith)
      intro i
      fin_cases i
      exacts [z1, z2, z3, z4])
    (by
      intro i
      fin_cases i
      exacts [ha.le, hb.le, hc.le, le_refl (0 : ℝ)])
    (by
      have q1 := pow_pos ha 2
      have q2 := pow_pos hb 2
      have q3 := pow_pos hc 2
      have u1 : a < 1 := hlt (by linarith)
      have u2 : b < 1 := hlt (by linarith)
      have u3 : c < 1 := hlt (by linarith)
      intro i
      fin_cases i
      exacts [u1, u2, u3, (zero_lt_one : (0 : ℝ) < 1)])
    (by
      simp only [Fin.sum_univ_four]
      change (A * C) ^ 2 + (A * D) ^ 2 + (B * C) ^ 2 + (B * D) ^ 2 =
        a ^ 2 + b ^ 2 + c ^ 2 + (0 : ℝ) ^ 2
      rw [hsqz, h₃]
      ring)
    (fun t ht => transformSum_sub_pos hk₀ hk₁ hd₀ hd₁ hvd ht ha.le hb.le hc.le
      (by
        intro i
        fin_cases i
        exacts [hAC.le, hAD.le, hBC.le, hBD.le])
      hk hv h₃ e₁ e₂ e₃ e₄)
  simp only [Fin.sum_univ_four] at hmain
  change pairShape a + pairShape b + pairShape c + pairShape 0 <
    pairShape (A * C) + pairShape (A * D) + pairShape (B * C) +
      pairShape (B * D) at hmain
  have h0 : pairShape 0 = 0 := by rw [pairShape, zero_mul]
  rwa [h0, add_zero] at hmain

/-- The complete scaled edge sums of the two sectors are strictly ordered at
common diameter, area sum, and volume. -/
theorem scaled_edge_sum_lt {t A B C D a b c : ℝ} (ht : 0 < t)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : t ^ 2 = A ^ 2 + B ^ 2) (h₂ : t ^ 2 = C ^ 2 + D ^ 2)
    (h₃ : t ^ 2 = a ^ 2 + b ^ 2 + c ^ 2)
    (hprod : A * B * C * D = t * (a * b * c)) (hsum : A + B + C + D = t + a + b + c) :
    t * a * PairedAreas.edgeProfile (a / t) + t * b * PairedAreas.edgeProfile (b / t) +
        t * c * PairedAreas.edgeProfile (c / t) +
        (a * b + a * c + b * c) * PairedAreas.edgeProfile 0 <
      A * C * PairedAreas.edgeProfile (A * C / t ^ 2) + A * D * PairedAreas.edgeProfile (A * D / t ^ 2) +
        B * C * PairedAreas.edgeProfile (B * C / t ^ 2) + B * D * PairedAreas.edgeProfile (B * D / t ^ 2) +
        (A * B + C * D) * PairedAreas.edgeProfile 0 := by
  have hsq (x : ℝ) : (x / t) ^ 2 = x ^ 2 / t ^ 2 := div_pow x t 2
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  have hu := unit_shape_sum_lt (div_pos hA ht) (div_pos hB ht) (div_pos hC ht) (div_pos hD ht)
    (div_pos ha ht) (div_pos hb ht) (div_pos hc ht)
    (by rw [hsq, hsq, ← add_div, ← h₁, div_self ht2])
    (by rw [hsq, hsq, ← add_div, ← h₂, div_self ht2])
    (by rw [hsq, hsq, hsq, ← add_div, ← add_div, ← h₃, div_self ht2])
    (by
      field_simp
      linear_combination hprod)
    (by
      field_simp
      linear_combination hsum)
  have h0 : PairedAreas.edgeProfile 0 = 3 * π / 2 := by
    rw [← pairFunction_eq_edgeProfile, pairFunction_zero]
  have hq (x y : ℝ) : x / t * (y / t) = x * y / t ^ 2 := by
    rw [div_mul_div_comm, ← pow_two]
  simp only [pairShape, pairFunction_eq_edgeProfile, hq, ← h0] at hu
  have hpairs : A * B + C * D + (A * C + A * D + B * C + B * D) =
      a * b + a * c + b * c + (t * a + t * b + t * c) := by
    have h := congrArg (fun x : ℝ => x ^ 2) hsum
    linear_combination (1 / 2) * h + (1 / 2) * h₁ + (1 / 2) * h₂ - (1 / 2) * h₃
  have hm := mul_lt_mul_of_pos_left hu (pow_pos ht 2)
  have hone (x y : ℝ) : t ^ 2 * (x / t * y) = t * x * y := by
    field_simp
  have htwo (x y : ℝ) : t ^ 2 * (x / t ^ 2 * y) = x * y := by
    field_simp
  simp only [mul_add, hone, htwo] at hm
  linear_combination hm - (PairedAreas.edgeProfile 0) * hpairs

end HearingTetrahedra.HeatPairs
