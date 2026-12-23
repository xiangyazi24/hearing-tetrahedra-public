import HearingTetrahedra.CumulativeOrders.Balls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weight of an alternating order is less than one half

The lemma is used for the comparison of the least enclosing balls of the three orders of four
points.
-/

namespace HearingTetrahedra.CumulativeOrders.AlternatingRows

/-- If the weights `a`, `b`, `c` have sum one, `a` and `c` are positive, and `b² r² = (a + c)² r² -
a c D` with `D = ‖Z‖² > 0`, then `b < 1/2`. -/
theorem middle_lt_half (a b c r2 D : ℝ) (ha : 0<a) (hc : 0<c)
    (hr : 0≤r2) (hz : 0<D) (hs : a+b+c=1)
    (hi : b^2*r2=(a+c)^2*r2-a*c*D) : b<1/2 := by
  have hac : 0<a*c*D := mul_pos (mul_pos ha hc) hz
  by_contra! h
  have hdiff : 0≤b-(a+c) := by linarith
  have hsum : 0≤b+(a+c) := by linarith
  have hsq := mul_nonneg (mul_nonneg hdiff hsum) hr
  nlinarith only [hsq,hi,hac]

end HearingTetrahedra.CumulativeOrders.AlternatingRows
