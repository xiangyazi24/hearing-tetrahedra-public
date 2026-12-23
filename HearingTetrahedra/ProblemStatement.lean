/-
The definitions and `Claim` in this file are the statement of problem QED-M009 by floration,
https://github.com/floration/QED, file problems/QED-M009/Statement.lean.
It is published on Prove2Me, https://prove2.me, as the definition QED_M009, under the
Apache License, Version 2.0; see the files LICENSE and NOTICE.
Changes: comments and imports.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Algebra.Support

/-!
# The problem: does the Dirichlet spectrum determine a tetrahedron?

A tetrahedron is the convex hull of four affinely independent points of Euclidean three-space. Its
Dirichlet eigenvalues are given by the Courant–Fischer formula over smooth compactly supported test
functions. `Claim` states that two tetrahedra with the same eigenvalues are congruent.
-/

namespace OpenProblems.QEDM009

open MeasureTheory

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The closed tetrahedron spanned by four points. -/
def tetra (v : Fin 4 → E3) : Set E3 := convexHull ℝ (Set.range v)

/-- Test functions on `U`: smooth, compactly supported, with support inside `U`. -/
def IsTestFn (U : Set E3) (u : E3 → ℝ) : Prop :=
  (∀ k : ℕ, ContDiff ℝ k u) ∧ HasCompactSupport u ∧ tsupport u ⊆ U

/-- Dirichlet energy `∫ |∇u|²`. -/
noncomputable def energy (u : E3 → ℝ) : ℝ := ∫ x, ‖fderiv ℝ u x‖ ^ 2

/-- `∫ u²`. -/
noncomputable def massSq (u : E3 → ℝ) : ℝ := ∫ x, (u x) ^ 2

/-- Rayleigh quotient. -/
noncomputable def rayleigh (u : E3 → ℝ) : ℝ := energy u / massSq u

/-- Maximum of the Rayleigh quotient over nonzero elements of the span of `φ`. -/
noncomputable def maxRayleigh {k : ℕ} (φ : Fin k → E3 → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ c : Fin k → ℝ, c ≠ 0 ∧ r = rayleigh (∑ i, c i • φ i)}

/-- The `k`-th Dirichlet eigenvalue (k ≥ 1, counted with multiplicity) of the open set `U`,
via Courant–Fischer min-max over test functions. -/
noncomputable def dirichletEigenvalue (U : Set E3) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ φ : Fin k → E3 → ℝ, (∀ i, IsTestFn U (φ i)) ∧ LinearIndependent ℝ φ ∧
    r = maxRayleigh φ}

/-- Nondegenerate tetrahedra with the same Dirichlet spectrum, counted with
multiplicity, are congruent by an ambient Euclidean isometry. -/
def Claim : Prop :=
  ∀ v w : Fin 4 → E3, AffineIndependent ℝ v → AffineIndependent ℝ w →
    (∀ k : ℕ, 1 ≤ k →
      dirichletEigenvalue (interior (tetra v)) k = dirichletEigenvalue (interior (tetra w)) k) →
    ∃ e : E3 ≃ᵢ E3, e '' tetra v = tetra w

end OpenProblems.QEDM009
