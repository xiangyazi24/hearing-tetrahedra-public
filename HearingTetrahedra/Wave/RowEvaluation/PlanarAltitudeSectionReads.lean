import HearingTetrahedra.Wave.RowEvaluation.AltitudeObliqueDirections
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.Jacobian
import HearingTetrahedra.Wave.RowEvaluation.PlanarSectionMatching
import HearingTetrahedra.Wave.RowEvaluation.AltitudeSection

/-! # Physical weights for the oblique local section reads -/

noncomputable section

open Filter Function Set
open scoped ContDiff Topology
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- One planar orientation contributes half of the single physical row. -/
theorem planarDirectedSection_eq_half_rowCircle {r : Row} (hp : PlanarRow r)
    (L : ℝ) (χ : ℝ → ℝ) (k : ℝ) :
    planarDirectedSection r L χ k = (1/2:ℂ) * rowCircle χ L r k := by
  rw [← planarSection_eq_rowCircle hp L χ k]
  unfold planarSection
  ring

end HearingTetrahedra.Wave.RowEvaluation
