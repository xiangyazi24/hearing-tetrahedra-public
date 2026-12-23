import HearingTetrahedra.BridgeReading.LineLaw

/-!
# The arbitrary-endpoint mirror kernel of a scalar walk

The start and the end may differ. By reversal of the symmetric
Gaussian step kernel, the walk from `x` to zero has the same killed weight
as the walk from zero to `x`. The endpoint is constrained separately by
`x ≤ b`. The normalization below removes the common free kernel prefactor.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Filter MeasureTheory BridgeLaw
open scoped ENNReal Topology

/-- Dropping all intermediate constraints bounds each finite-mesh density
by the free heat kernel, an integrable majorant after the endpoint tilt. -/
theorem halfLine_le_free (b : ℝ) {h : ℝ} (hh : 0 < h) (m : ℕ) (x : ℝ) :
    halfLine b h m x ≤ gaussDensity (((m+1:ℕ):ℝ)*h) x := by
  induction m generalizing x with
  | zero => simp [halfLine]
  | succ m ih =>
    have hs : 0 < ((m+1:ℕ):ℝ)*h := by positivity
    calc
      _ = ∫⁻ y in Set.Iic b, gaussDensity h (y-x)*halfLine b h m y := rfl
      _ ≤ ∫⁻ y in Set.Iic b, gaussDensity h (y-x)*gaussDensity (((m+1:ℕ):ℝ)*h) y :=
        MeasureTheory.lintegral_mono fun y => mul_le_mul_right (ih y) _
      _ ≤ ∫⁻ y, gaussDensity h (y-x)*gaussDensity (((m+1:ℕ):ℝ)*h) y :=
        MeasureTheory.setLIntegral_le_lintegral _ _
      _ = _ := by
        rw [lintegral_density_mul hh hs]
        congr 2
        push_cast
        ring

end HearingTetrahedra.GermFormula.BlockAmplitude

