import HearingTetrahedra.HeatPairs.GermDataKernel
import HearingTetrahedra.Rigidity.Statements

/-!
# The explicit germs of the two insertion types

A complete germ reading of `v` only says that a sequence is the coefficient sequence of the
bridge moments.  The inverse theorems need the value of these coefficients as explicit
functions of the tetrahedron.  This file defines these functions. The two statements that the bridge moments have these values are the propositions `SingleInsertionGermFormula` and `AcuteSingletonGermFormula`, which are proved in `HearingTetrahedra.InsertionGerm.InsertionFormulas`.

In a labelling `σ` the faces `σ 2` and `σ 3` are visited together at their
common edge, and the faces `σ 0` and `σ 1` are visited separately.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes Real InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-- The insertion summand of a labelled tetrahedron with external weight `weight`.
Here `θ` is the dihedral angle at the common edge of the merged faces, `θ'` the
dihedral angle at the opposite edge, `χ` the angle of the two edge lines, and
`φ` the azimuth of the bisector in the merged wedge. -/
def insertionTerm (v : Face → Point) (weight : ℝ) (σ : Equiv.Perm Face) : InsertionTerm where
  scale := weight * (4 * π * Rigidity.cumulativeRadius v / (3 * volume v *
    (sin (angle (v (σ 0) - v (σ 1)) (v (σ 2) - v (σ 3))) * sin (dihedral v (σ 0) (σ 1)))))
  offset := -cot (dihedral v (σ 2) (σ 3))
  slope := sin (angle (v (σ 0) - v (σ 1)) (v (σ 2) - v (σ 3))) /
    sin (dihedral v (σ 0) (σ 1))
  opening := π / dihedral v (σ 2) (σ 3)
  value := π / dihedral v (σ 2) (σ 3) * sin (π * (π / dihedral v (σ 2) (σ 3))) /
    (cos (2 * (π / dihedral v (σ 2) (σ 3)) *
        (π / 2 - angle (steps v (σ 2)) (steps v (σ 2) + steps v (σ 3)))) -
      cos (π * (π / dihedral v (σ 2) (σ 3))))

/-- The labelling condition for the type `triangle false`: the partial sums `0`, `a`, `a + b` form a
strictly acute triangle, and exactly one insertion of the merged pair is on its sphere. -/
def SingleInsertionLabelling (v : Face → Point) (σ : Equiv.Perm Face) : Prop :=
  ∃ (O : Point) (r : ℝ),
    let a := steps v (σ 0)
    let Z := a + steps v (σ 1)
    let Y := -steps v (σ 2)
    PositiveBall (![0, a, Z] : Fin 3 → Point) O r ∧ ‖Y - O‖ ≤ r ∧ ‖(Z - Y) - O‖ ≤ r ∧
      (‖Y - O‖ = r ∨ ‖(Z - Y) - O‖ = r) ∧ ¬ (‖Y - O‖ = r ∧ ‖(Z - Y) - O‖ = r)

/-- The labelling condition for the type `single false`: the area vector of the face `σ 0` is a
diameter, the neighbours `σ 1` and `σ 2` are on the sphere, and `σ 3` is strictly inside. -/
def AcuteSingletonLabelling (v : Face → Point) (σ : Equiv.Perm Face) : Prop :=
  ‖steps v (σ 1)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ 1)⟫ = 0 ∧
    ‖steps v (σ 2)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ 2)⟫ = 0 ∧
    ‖steps v (σ 3)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ 3)⟫ < 0

/-- Every tetrahedron of type `triangle false` has such a labelling. -/
theorem singleInsertionLabelling_of_triangle {v : Face → Point} (h : Triangle v false) :
    ∃ σ, SingleInsertionLabelling v σ := by
  obtain ⟨σ, O, r, hB, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨σ, O, r, hB, h₁, h₂, h₃, fun h => Bool.false_ne_true (h₄.mp h)⟩

/-- Every tetrahedron of type `single false` has such a labelling. -/
theorem acuteSingletonLabelling_of_singleton {v : Face → Point} (h : Single v false) :
    ∃ σ, AcuteSingletonLabelling v σ := by
  obtain ⟨σ, hn, h₀, h₁, h₂⟩ := h
  refine ⟨σ, h₀, h₁, lt_of_le_of_ne (hn 2) fun h => Bool.false_ne_true (h₂.mp h)⟩

/-- The sequence `c` is the sequence of integer-power coefficients of one insertion summand of the
tetrahedron. -/
def SingleInsertionGerm (v : Face → Point) (c : ℕ → ℝ) : Prop :=
  ∃ σ, SingleInsertionLabelling v σ ∧
    IntegerPowerGerm (Rigidity.cumulativeRadius v) c (insertionTerm v 1 σ).profile

/-- The sequence `c` is the sequence of integer-power coefficients of the sum of two insertion
summands of weight one half, one for each neighbour on the sphere. -/
def AcuteSingletonGerm (v : Face → Point) (c : ℕ → ℝ) : Prop :=
  ∃ σ, AcuteSingletonLabelling v σ ∧
    IntegerPowerGerm (Rigidity.cumulativeRadius v) c (fun w =>
      (insertionTerm v (1 / 2) σ).profile w +
        (insertionTerm v (1 / 2) ((Equiv.swap 1 2).trans σ)).profile w)

/-- For every tetrahedron of type `triangle false` the coefficient sequence of the bridge moments is
given by one insertion summand. -/
def SingleInsertionGermFormula : Prop :=
  ∀ (v : Face → Point) (c : ℕ → ℝ), AffineIndependent ℝ v → Triangle v false →
    Rigidity.CompleteGermReading v c → SingleInsertionGerm v c

/-- For every tetrahedron of type `single false` the coefficient sequence of the bridge moments is
given by two insertion summands of weight one half. -/
def AcuteSingletonGermFormula : Prop :=
  ∀ (v : Face → Point) (c : ℕ → ℝ), AffineIndependent ℝ v → Single v false →
    Rigidity.CompleteGermReading v c → AcuteSingletonGerm v c

end HearingTetrahedra.HeatPairs
