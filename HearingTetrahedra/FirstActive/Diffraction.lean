import HearingTetrahedra.FirstActive.Length
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Angular exclusions for the first variation

In the angular test at the second corner, `s > 0` is the transverse speed, `0 < θ ≤ π/2` is the
image opening, and `0 ≤ φ ≤ θ` is the azimuth. Nonnegativity of the transverse perimeter
derivative bounds `cos θ + cos (θ - φ)` from above, forcing a right opening and zero azimuth.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open TetraGram

/-- A nonnegative transverse push derivative forces `θ = π/2` and `φ = 0`. -/
theorem transverse_push_right_and_zero {s θ φ : ℝ}
    (hs : 0 < s) (hθ : 0 < θ) (hθhalf : θ ≤ Real.pi / 2)
    (hφ : 0 ≤ φ) (hφθ : φ ≤ θ)
    (hderiv : 0 ≤ -s * (Real.cos θ + Real.cos (θ - φ))) :
    θ = Real.pi / 2 ∧ φ = 0 := by
  have hsum : Real.cos θ + Real.cos (θ - φ) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right (a := s) ?_ hs
    nlinarith only [hderiv]
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hθ, Real.pi_pos], hθhalf⟩
  have hcos' : 0 ≤ Real.cos (θ - φ) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hφθ, Real.pi_pos], by linarith only [hφ, hθhalf]⟩
  have hright : θ = Real.pi / 2 := by
    by_contra hne
    have hlt : θ < Real.pi / 2 := lt_of_le_of_ne hθhalf hne
    have hp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith only [hθ, Real.pi_pos], hlt⟩
    have hpos : 0 < s * (Real.cos θ + Real.cos (θ - φ)) :=
      mul_pos hs (add_pos_of_pos_of_nonneg hp hcos')
    have hnon : s * (Real.cos θ + Real.cos (θ - φ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs.le hsum
    exact (not_lt_of_ge hnon) hpos
  refine ⟨hright, ?_⟩
  rw [hright, Real.cos_pi_div_two, zero_add, Real.cos_pi_div_two_sub] at hsum
  have hsin : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc
    ⟨hφ, by linarith only [hφθ, hright, Real.pi_pos]⟩
  have hzero : Real.sin φ = 0 := le_antisymm hsum hsin
  by_contra hne
  have hp : 0 < φ := hφ.lt_of_ne' hne
  have hsp : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo
    ⟨hp, by linarith only [hφθ, hright, Real.pi_pos]⟩
  exact hsp.ne' hzero

end HearingTetrahedra.FirstActive
