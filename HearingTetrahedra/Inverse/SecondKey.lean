import HearingTetrahedra.Inverse.Feet
import HearingTetrahedra.ActiveRow.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exclusion of a second physical key

Exchanged acute openings on one partition are equal. Two distinct exchanged assignments satisfy
the Hadamard polynomial identities, which contradict the strict triangle bounds.  At zero second
contrast the exchange is only the within-pair relabeling `(12)(34)`.  Repeated copies with both
assignments also force congruence by the one-assignment theorem.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open ActiveRow AreaNormals.PairedGram

/-- A physical key is determined by its resultant, skew, and opening. -/
theorem key_eq_of_components {k l : Key}
    (hQ : k.Q = l.Q) (hskew : k.skew = l.skew) (hangle : k.angle = l.angle) : k = l := by
  cases k with
  | mk kQ kskew kangle kQpos kQle kskewPos kskewLe kanglePos kangleLt kactive =>
      cases l with
      | mk lQ lskew langle lQpos lQle lskewPos lskewLe langlePos langleLt lactive =>
          dsimp at hQ hskew hangle
          subst lQ
          subst lskew
          subst langle
          rfl

/-- Positive second contrast: the two exchange identities and the common area
product contradict the two strict triangle inequalities. -/
theorem exclude_second_key {s p q a b : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) (hne : a ≠ b)
    (hdp : 0 < denom (s + p)) (hdm : 0 < denom (s - p))
    (h₁ : xprod s p q a * denom (s - p) = yprod s p q b * denom (s + p))
    (h₂ : xprod s p q b * denom (s - p) = yprod s p q a * denom (s + p))
    (hP : xprod s p q a * yprod s p q a = xprod s p q b * yprod s p q b)
    (ha : |a| < 2) (hb : |b| < 2) : False := by
  exact exchange_abs_contradiction q a b ha hb
    (exchange_identities s p q a b hs hp hq hne hdp hdm h₁ h₂ hP).2

end HearingTetrahedra.Inverse
