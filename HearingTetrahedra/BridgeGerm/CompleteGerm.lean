import HearingTetrahedra.BridgeGerm.FourContactLeading
import HearingTetrahedra.BridgeGerm.MomentExpansion

/-!
# The complete germ of a tetrahedron

For every nondegenerate tetrahedron the moments read from the heat trace, normalized by the exponential of
the squared cumulative radius and by the leading power, have a complete expansion in half-powers.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw TetraGram

/-- The normalized moment of the face steps is the scaled sequence of the moments of the bridge
maximum. -/
theorem normalizedMoment_faceStep (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (k : ℕ) :
    normalizedMoment (HeatReadings.step v) (Rigidity.cumulativeRadius v) (k + 1) =
      BridgeCoefficient.scaledBridge (Rigidity.cumulativeRadius v)
        (fun N => ∫ ω, Real.exp (√(N : ℝ) * tetraMax v ω) ∂bridgeProb Point) k := by
  have h2 : 0 ≤ ∫ ω, Real.exp (√((k + 1 : ℕ) : ℝ) * tetraMax v ω) ∂bridgeProb Point :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have h0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  rw [normalizedMoment, lintegral_faceStep_eq v hv, ENNReal.toReal_ofReal h2,
    BridgeCoefficient.scaledBridge]
  have h3 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  simp only [h3]
  have h4 : ((k : ℝ) + 1) * √((k : ℝ) + 1) ^ 3 = √((k : ℝ) + 1) ^ 5 := by
    nth_rw 1 [← Real.sq_sqrt h0]
    ring
  rw [h4]
  congr 3
  ring

/-- **The complete germ.**  Every nondegenerate tetrahedron has a complete sequence of coefficients
read from its heat trace. -/
theorem exists_completeGermReading (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    ∃ c : ℕ → ℝ, Rigidity.CompleteGermReading v c := by
  obtain ⟨c, hc⟩ := exists_moment_readings (sum_faceStep v hv) (faceStep_ne_zero v hv)
    (linearIndependent_faceStep v hv) (orderBall v hv) (radius_orderBall_le v hv)
  refine ⟨c, fun j => ?_⟩
  have h := hc j
  rw [funext (normalizedMoment_faceStep v hv), ← funext (HeatTrace.heat_readings hv).2.2] at h
  exact h

end HearingTetrahedra.BridgeGerm
