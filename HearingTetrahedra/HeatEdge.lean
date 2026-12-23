import HearingTetrahedra.TetraGram
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The heat edge coefficient and its simple poles

Isospectral tetrahedra have equal edge coefficients in the heat expansion. The geometric sum
below omits the common factor 1/(24π). The rational expressions describe the difference divided
by π, with positive signed lengths on the first member and negative ones on the second.

Take one inverse-angle variable at a time, adjoining independent variables to the
coefficient field. A residue is computed by clearing the pole and evaluating a
fraction with nonvanishing denominator. This works over an arbitrary field.
Order is needed only to infer noncancellation or rigidity from positive data.
-/

noncomputable section

namespace HearingTetrahedra

namespace TetraGram

/-- The Dirichlet heat edge coefficient, up to its universal constant, summed
over the six distinct face pairs with the length of their common edge. -/
def heatEdge (v : Face → Point) : ℝ :=
  (edges fun i j => edgeLength v i j *
    ((Real.pi ^ 2 - dihedral v i j ^ 2) / dihedral v i j)).sum

end TetraGram

namespace HeatEdge

open Polynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {U f g : F} {t r r' : K}

variable {ι : Type*} {s : Finset ι}

variable {L M α p q EA EB DA DB : K}

end HeatEdge

end HearingTetrahedra
