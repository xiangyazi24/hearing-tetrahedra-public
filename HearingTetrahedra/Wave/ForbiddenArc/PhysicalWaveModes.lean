import HearingTetrahedra.Wave.ForbiddenArc.DiagMultiplier
import HearingTetrahedra.Wave.ForbiddenArc.PositiveSheet
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The two signed waves in Dirichlet energy coordinates

The position coordinate below is the balanced coordinate `h ω u`, not
the unweighted displacement. Positive Dirichlet frequencies allow this
coordinate change even though multiplication by ω is not bounded on all
of physical L². The convention for time testing is exp(+i k t).
The characteristic coordinate position + i momentum travels on the
negative sheet. The final trace has no marks:
neither a restriction to a cone nor an interchange with a marked
operator product is used here. -/

noncomputable section
open HearingTetrahedra.TetraGram TopologicalSpace MeasureTheory
open scoped InnerProductSpace SchwartzMap BigOperators ContDiff Topology
namespace HearingTetrahedra.Wave.ForbiddenArc
namespace PhysicalWaveModes

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unit complex character at signed angular frequency. -/
def oscillation (s t : ℝ) : ℂ := Complex.exp (Complex.I * ((s*t : ℝ) : ℂ))

open Dirichlet OpenProblems.QEDM009

end PhysicalWaveModes
end HearingTetrahedra.Wave.ForbiddenArc
