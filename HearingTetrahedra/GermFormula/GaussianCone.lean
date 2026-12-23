import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Fourier rows and coefficients on a product cone -/
noncomputable section
namespace HearingTetrahedra.GermFormula
open MeasureTheory Set
open scoped InnerProductSpace
abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

end HearingTetrahedra.GermFormula
