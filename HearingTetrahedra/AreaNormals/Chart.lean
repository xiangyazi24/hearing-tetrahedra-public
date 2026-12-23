import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two circle paths along a shared diagonal

The first axis follows the mirror vector, the second follows the chord, and the third is normal
to the horizontal circle. We supply principal representatives before characterizing the open
arcs.
-/

noncomputable section

namespace HearingTetrahedra.AreaNormals

open Matrix Real

/-- Cartesian coordinates for the unit sphere and its chord vectors. -/
abbrev Vec := Fin 3 → ℝ

end HearingTetrahedra.AreaNormals
