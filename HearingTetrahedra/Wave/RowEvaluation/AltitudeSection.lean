import HearingTetrahedra.Wave.RowEvaluation.PlanarSection

/-!
# Matched sections of the product apex and the tied perpendicular

The product apex retains the cap-reflected front and the base reflection.
The tied perpendicular retains the proper two-reflection exterior after
subtracting the adjoining glide. Neither section uses a half normal weight.
-/

noncomputable section

open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The matched product-apex section. The early direct term of the product
kernel has already been excluded by the buffered arrival test. The retained
cap reflection and the base reflection each contribute a negative sign.
The frozen constant comes from the regular or sewn angular density, not
from evaluating an unsewn pole. -/
def productAltitudeSection (r : Row) (L : ℝ) (χ : ℝ → ℝ) (k : ℝ) : ℂ :=
  matchedAngularSection r.key r.key.Q (1/r.key.Q) r.fixed.value
    ((-1) * (-1)) L χ k

/-- Exact matched product-apex section read. The proper chart has unit skew,
axial parameter Q, and signed weight one. -/
theorem productAltitudeSection_eq_rowCircle {r : Row} (ho : r.owner = .apex)
    (L : ℝ) (χ : ℝ → ℝ) (k : ℝ) :
    productAltitudeSection r L χ k = rowCircle χ L r k := by
  have hshape : r.key.Q < 1 ∧ r.key.skew = 1 ∧
      Real.pi/3 < r.key.angle ∧ r.key.angle < Real.pi/2 := by
    have h := r.shape
    simpa only [ho] using h
  have hsk := hshape.2.1
  have h₀ : r.key.c₀ = 0 := by simp [Key.c₀,hsk]
  have h₁ : r.key.c₁ = 1 / r.key.Q := by simp [Key.c₁,hsk]
  have hc : r.coeff = ((-1)*(-1)) / r.key.Q := by
    norm_num [Row.coeff,ho,Slot.amplitude,hsk]
  have hterm (t : ℝ) := term_sq_of_zero_offset h₀ t
  simp only [h₁,hc] at hterm
  exact (rowCircle_eq_matchedAngularSection hterm χ L k).symm

end HearingTetrahedra.Wave.RowEvaluation
