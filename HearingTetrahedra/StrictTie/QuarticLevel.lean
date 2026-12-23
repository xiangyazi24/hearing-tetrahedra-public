import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The inverse for the type `interior 2`: the quartic `F_t` and the level function `R₀`

The roots in (0,1) of `F_t(x) = x⁴ - x³ + t x² - (t + U - B) x + U` are the solutions of
`R₀(x) = -x² + U/x + B/(1-x) = t`. Identity: `F_t(x) = x (1 - x) (R₀(x) - t)` for `x ≠ 0, 1`.
-/

namespace HearingTetrahedra.StrictTie

/-- `F_t(x) = x (1 - x) (R₀(x) - t)` away from `0` and `1`. -/
theorem quartic_level (U B t x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    x ^ 4 - x ^ 3 + t * x ^ 2 - (t + U - B) * x + U =
      x * (1 - x) * ((-x ^ 2 + U / x + B / (1 - x)) - t) := by
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  field_simp
  ring

/-- On (0,1) the roots of `F_t` are exactly the points where `R₀ = t`. -/
theorem quartic_root_iff (U B t x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x ^ 4 - x ^ 3 + t * x ^ 2 - (t + U - B) * x + U = 0 ↔ -x ^ 2 + U / x + B / (1 - x) = t := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : x ≠ 1 := ne_of_lt hx.2
  rw [quartic_level U B t x hx0 hx1]
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  constructor
  · intro h
    have h' := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx0 hx1')
    exact sub_eq_zero.mp h'
  · intro h
    rw [h]
    ring

end HearingTetrahedra.StrictTie
