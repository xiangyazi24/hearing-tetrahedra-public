import HearingTetrahedra.Wave.FirstArrival.OrdinaryFeet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! # Frozen-angle guards for an ordinary right-mirror retrace -/

noncomputable section

open Real HearingTetrahedra.ActiveRow

namespace HearingTetrahedra.Wave.FirstArrival

/-- The smaller frozen angle is strictly inside the tangent chart whenever
its positive sine ratio has the half-angle bound. -/
theorem frozenAngle_half_chart {β u : ℝ} (hβ : 0 < β) (hβπ : β < π)
    (hu : 0 < u) (hbound : u^2 ≤ (1-cos β)/2) :
    arcsin u ≤ β/2 ∧ |arcsin u| < π/2 := by
  have hb0 : 0 < β/2 := by positivity
  have hbπ : β/2 < π/2 := by linarith
  have hs : 0 ≤ sin (β/2) := sin_nonneg_of_nonneg_of_le_pi hb0.le (by linarith [pi_pos])
  have hsq : sin (β/2)^2 = (1-cos β)/2 := by
    have hh := cos_two_mul (β/2)
    rw [show 2*(β/2)=β by ring] at hh
    linarith only [hh,sin_sq_add_cos_sq (β/2)]
  have hle : u ≤ sin (β/2) := (sq_le_sq₀ hu.le hs).mp (hsq.symm ▸ hbound)
  have hphi := (arcsin_le_arcsin hle).trans_eq
    (arcsin_sin (by linarith [pi_pos]) hbπ.le)
  exact ⟨hphi, by rw [abs_of_nonneg (arcsin_nonneg.mpr hu.le)]; exact hphi.trans_lt hbπ⟩

/-- Strict clearance puts the smaller frozen angle beyond the only pole.
The proof compares cosines on their monotonicity interval after
subtracting one period; it does not use division by a totalized denominator. -/
theorem ordinaryHA_denom_ne (K : Key) {φ : ℝ}
    (h₁ : π/3 < K.angle) (h₂ : K.angle < π/2)
    (h₃ : π/2-K.angle < φ) (h₄ : φ ≤ K.angle/2) :
    K.den (tan φ) ≠ 0 := by
  have hnu : 0 < K.nu := div_pos pi_pos K.anglePos
  have htn₁ : 2 < K.nu := by
    unfold Key.nu
    exact (lt_div_iff₀ K.anglePos).2 (by linarith)
  have htn₂ : K.nu < 3 := by
    unfold Key.nu
    exact (div_lt_iff₀ K.anglePos).2 (by linarith)
  have hx : 0 < π*K.nu-2*π := by nlinarith [mul_pos pi_pos (sub_pos.mpr htn₁)]
  have he : K.nu*K.angle = π := div_mul_cancel₀ _ K.anglePos.ne'
  have hy : 2*K.nu*φ ≤ π := by
    nlinarith only [he,mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*K.nu by positivity)]
  have hxy : π*K.nu-2*π < 2*K.nu*φ := by
    nlinarith only [he,mul_lt_mul_of_pos_left h₃ (show 0 < 2*K.nu by positivity)]
  have hh := cos_lt_cos_of_nonneg_of_le_pi hx.le hy hxy
  rw [show π*K.nu-2*π = π*K.nu + -(2*π) by ring, cos_add,
    cos_neg, sin_neg, cos_two_pi, sin_two_pi] at hh
  simp only [mul_one,mul_zero,neg_zero,sub_zero] at hh
  have hφ₁ : -(π/2) < φ := by linarith [pi_pos]
  have hφ₂ : φ < π/2 := by linarith [pi_pos]
  unfold Key.den
  rw [arctan_tan hφ₁ hφ₂]
  exact sub_ne_zero.mpr hh.ne

end HearingTetrahedra.Wave.FirstArrival
