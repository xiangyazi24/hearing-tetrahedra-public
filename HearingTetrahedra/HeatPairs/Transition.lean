import HearingTetrahedra.HeatTrace.Readings
import HearingTetrahedra.ContactTypes.Certificates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first integer coefficient at a triangle transition

The angular calculation proves strict positivity of the coefficient of `T²`.  Positive-against-zero comparison then excludes equality of
the heat traces for all thirteen applicable pairs of geometric types.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open Filter TetraGram ContactTypes
open scoped Topology

/-- Cotangent is strictly decreasing on the open interval from zero to pi. -/
theorem cot_lt_cot_of_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < Real.pi) :
    Real.cot y < Real.cot x := by
  have hsx := Real.sin_pos_of_pos_of_lt_pi hx (hxy.trans hy)
  have hsy := Real.sin_pos_of_pos_of_lt_pi (hx.trans hxy) hy
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    div_lt_div_iff₀ hsy hsx]
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) (by linarith)
  rw [Real.sin_sub] at hs
  linarith

/-- The half-angle cotangent formula away from the zero of sine. -/
theorem cot_half_angle (x : ℝ) (hs : Real.sin x ≠ 0) :
    Real.cot x = Real.sin (2 * x) / (1 - Real.cos (2 * x)) := by
  rw [Real.cot_eq_cos_div_sin, Real.sin_two_mul, Real.cos_two_mul_eq_one_sub]
  field_simp [hs]
  ring

/-- The double-angle cotangent formula away from the zeros of sine and cosine. -/
theorem cot_two_mul (x : ℝ) (hs : Real.sin x ≠ 0) (hc : Real.cos x ≠ 0) :
    Real.cot (2 * x) = (Real.cot x ^ 2 - 1) / (2 * Real.cot x) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.sin_two_mul, Real.cos_two_mul']
  field_simp [hs, hc]

/-- The angular bracket in the first integer coefficient is strictly positive. The optical
inequality is the strict bisector inequality. -/
theorem angular_bracket_pos {ν β φ p C : ℝ}
    (hν : 1 < ν) (hν₂ : ν < 2) (hβ : β = Real.pi * (ν - 1))
    (hp : p = Real.cot (β / ν))
    (hC : C = ν * Real.sin β / (-Real.cos β - Real.cos (2 * ν * φ)))
    (hopt : Real.cos (2 * ν * φ) < Real.cos (Real.pi * ν)) :
    0 < C - (ν * Real.cot β + p) / 2 := by
  have hν₀ : 0 < ν := zero_lt_one.trans hν
  have hβ₀ : 0 < β := by rw [hβ]; positivity
  have hβπ : β < Real.pi := by rw [hβ]; nlinarith [Real.pi_pos]
  have hsβ := Real.sin_pos_of_pos_of_lt_pi hβ₀ hβπ
  have hx₀ : 0 < β / 2 := by positivity
  have hxπ : β / 2 < Real.pi / 2 := by linarith
  have hsx := Real.sin_pos_of_pos_of_lt_pi hx₀ (by linarith [Real.pi_pos])
  have hcx := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxπ⟩
  have hxy : β / 2 < β / ν := by
    apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hν₀).mpr
    nlinarith [mul_pos hβ₀ (sub_pos.mpr hν₂)]
  have hyβ : β / ν < β := by
    apply (div_lt_iff₀ hν₀).mpr
    nlinarith [mul_pos hβ₀ (sub_pos.mpr hν)]
  have hcot : Real.cot (β / ν) < Real.cot (β / 2) :=
    cot_lt_cot_of_lt hx₀ hxy (hyβ.trans hβπ)
  have htwo : 2 * (β / 2) = β := by ring
  have hhalf : Real.cot (β / 2) = Real.sin β / (1 - Real.cos β) := by
    have h := cot_half_angle (β / 2) hsx.ne'
    rwa [htwo] at h
  have hcos : Real.cos β < 1 := by
    apply lt_of_le_of_ne (Real.cos_le_one β)
    intro he
    have hz : Real.sin β = 0 := by nlinarith [Real.sin_sq_add_cos_sq β]
    exact hsβ.ne' hz
  have hden : 0 < 1 - Real.cos β := sub_pos.mpr hcos
  have hphase : Real.cos (Real.pi * ν) = -Real.cos β := by
    calc
      Real.cos (Real.pi * ν) = Real.cos (Real.pi + β) := by
        congr 1
        rw [hβ]
        ring
      _ = -Real.cos β := by simp [Real.cos_add]
  rw [hphase] at hopt
  have hd : 0 < -Real.cos β - Real.cos (2 * ν * φ) := by linarith
  have hCle : Real.cot (β / 2) * ν ≤ C := by
    rw [hC, hhalf]
    have hnum : 0 ≤ Real.sin β * ν := mul_nonneg hsβ.le hν₀.le
    have hle : -Real.cos β - Real.cos (2 * ν * φ) ≤ 1 - Real.cos β := by
      linarith [Real.neg_one_le_cos (2 * ν * φ)]
    have hdiv := div_le_div_of_nonneg_left hnum hd hle
    calc
      Real.sin β / (1 - Real.cos β) * ν = Real.sin β * ν / (1 - Real.cos β) := by ring
      _ ≤ Real.sin β * ν / (-Real.cos β - Real.cos (2 * ν * φ)) := hdiv
      _ = ν * Real.sin β / (-Real.cos β - Real.cos (2 * ν * φ)) := by ring
  have hc : 0 < Real.cot (β / 2) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos hcx hsx
  have hdouble : Real.cot β =
      (Real.cot (β / 2) ^ 2 - 1) / (2 * Real.cot (β / 2)) := by
    have h := cot_two_mul (β / 2) hsx.ne' hcx.ne'
    rwa [htwo] at h
  have hdiff : Real.cot (β / 2) * ν -
      (ν * Real.cot β + Real.cot (β / 2)) / 2 =
      ((3 * ν - 2) * Real.cot (β / 2) ^ 2 + ν) / (4 * Real.cot (β / 2)) := by
    rw [hdouble]
    field_simp [hc.ne']
    ring
  have hmain : (ν * Real.cot β + Real.cot (β / 2)) / 2 <
      Real.cot (β / 2) * ν := by
    have hν32 : 0 < 3 * ν - 2 := by linarith
    have hp : 0 < ((3 * ν - 2) * Real.cot (β / 2) ^ 2 + ν) /
        (4 * Real.cot (β / 2)) := by positivity
    rw [← hdiff] at hp
    linarith
  rw [hp]
  linarith

end HearingTetrahedra.HeatPairs
