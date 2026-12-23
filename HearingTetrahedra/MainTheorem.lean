import HearingTetrahedra.FourContactZero.DiameterMultiplicity
import HearingTetrahedra.GermFormula.PlanarKernelTheorem
import HearingTetrahedra.GermFormula.BlockPlanarRecordLimit
import HearingTetrahedra.InsertionGerm.InsertionFormulas
import HearingTetrahedra.LowContactFormula.LowContactInverse
import HearingTetrahedra.Rigidity.TypePairs
import HearingTetrahedra.FourContactData.FromGermFormulas
import HearingTetrahedra.Wave.PeriodicTrace.Presentations
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarried
import HearingTetrahedra.Wave.ForbiddenTrace.ForbiddenTraceTheorem
import HearingTetrahedra.Wave.ImageEvaluation.ImageEvaluationTheorem
import HearingTetrahedra.Wave.RowEvaluation.AltitudeRowEvaluation
import HearingTetrahedra.Wave.RowEvaluation.OpticalRowEvaluation
import HearingTetrahedra.Wave.RowEvaluation.PlanarRowEvaluation
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorRowEvaluation

/-!
# Isospectral tetrahedra are congruent

**Statement.** Let `v` and `w` be two quadruples of affinely independent points of Euclidean
three-space, and let `T` and `T'` be the tetrahedra that they span. If the Laplace operator with
Dirichlet boundary conditions has the same `k`-th eigenvalue on the interiors of `T` and `T'` for
every `k ≥ 1`, counted with multiplicity, then an isometry of the space maps `T` onto `T'`. The
isometry may reverse orientation.

The statement is `OpenProblems.QEDM009.Claim`. All its definitions are in
`HearingTetrahedra.ProblemStatement`, which imports only Mathlib: the tetrahedron `tetra`, the test
functions `IsTestFn`, the Rayleigh quotient `rayleigh`, and the eigenvalue `dirichletEigenvalue`, given
by the Courant–Fischer formula. No other module is needed to read the theorem. It has no hypothesis
beyond those in `Claim`, and it uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

**Proof.** The spectrum determines the heat trace. Its expansion at small times gives the volume, the
surface area and the edge coefficient. The next, exponentially small, part is governed by cyclic
Brownian bridges and gives the radius `cumulativeRadius` and whether four contacts occur.

* With at most three contacts these data determine the tetrahedron: `lowContactInverse`.
* With four contacts the tetrahedron has exactly one of nine types, listed at
  `ContactTypes.SupportLabel`. Of the 45 unordered pairs of types, 34 are settled by the heat trace:
  `Rigidity.congruent_of_not_wavePair`.
* The other eleven pairs are settled by the wave trace at the first active length
  `FirstActive.firstActive`: `Rigidity.congruent_of_wavePair`. This is the least perimeter of a triangle
  in the tetrahedron that has a corner on an edge whose dihedral angle is not `π / n` for any integer
  `n`, and whose corners together meet all four faces.

The theorems below give the inputs of these three steps in the order of the proof.
-/

namespace HearingTetrahedra

open Rigidity ContactTypes GermFormula.BlockAmplitude Wave.PeriodicTrace OpenProblems.QEDM009

/-- Two tetrahedra with the same Dirichlet eigenvalues have the same volume, the same surface area,
the same edge coefficient `Σ ℓ (π² - θ²) / θ` (the sum over the six edges with length `ℓ` and
dihedral angle `θ`), and the same cumulative radius, and either both have four contacts or neither
has. -/
theorem commonHeatData : SpectralHeatData :=
  ContactRate.spectralHeatData_of_crossMoment BridgeLaw.bridgeCrossMoment

/-- Two tetrahedra with the same heat trace, volume, surface area, edge coefficient and cumulative
radius are congruent if neither has four contacts. -/
theorem lowContactInverse : LowContactInverse :=
  LowContactFormula.lowContactInverse_of_planarKernelLimit planarKernelLimit

/-- For a tetrahedron of type `triangle false` the coefficients of the expansion of the bridge
moments are the explicit coefficients of one insertion summand. -/
theorem singleInsertionGermFormula : HeatPairs.SingleInsertionGermFormula :=
  InsertionGerm.singleInsertionGermFormula planarRecordLimit planarKernelLimit

/-- For a tetrahedron of type `single false` the coefficients of the expansion of the bridge moments
are the sums of the explicit coefficients of two insertion summands of weight one half. -/
theorem acuteSingletonGermFormula : HeatPairs.AcuteSingletonGermFormula :=
  InsertionGerm.acuteSingletonGermFormula planarRecordLimit planarKernelLimit

/-- For a tetrahedron with four contacts of any of the nine types the heat trace determines the
Gaussian multiplicity times the squared product of the face areas and the coefficients of the
exponentially small part, and these have the values that belong to the type. -/
theorem fourContactHeatData : FourContactHeat :=
  fourContactHeat_of_germs singleInsertionGermFormula acuteSingletonGermFormula

/-- For every tetrahedron of the types `interior _`, `triangle true` and `pair false`, in the last
case under the condition `NonzeroPairComparisonDomain`, the first active length is finite and
positive. The windowed wave trace has no half-integer powers at smaller lengths, and at the first
active length its half-integer powers are given by a finite sum over the closed paths of this length
that meet an active edge. -/
theorem waveTracePresentations : WaveTracePresentations :=
  waveTracePresentations_of_carriers periodIsolation finiteCarriers minimizersCarried
    Wave.ForbiddenTrace.forbiddenTrace Wave.ImageEvaluation.imageEvaluation
    Wave.RowEvaluation.evaluationOf_regularTwoMirror
    Wave.RowEvaluation.evaluationOf_opticalTwoMirror
    Wave.ForbiddenTrace.evaluationOf_retracedPerpendicular
    Wave.RowEvaluation.evaluationOf_planarRow
    Wave.RowEvaluation.evaluationOf_altitudeRow

/-- **Main theorem.** Let `v` and `w` be two quadruples of affinely independent points of Euclidean
three-space. If the Dirichlet Laplacians on the interiors of the two tetrahedra have the same `k`-th
eigenvalue for every `k ≥ 1`, counted with multiplicity, then an isometry of the space maps the
first tetrahedron onto the second. The isometry may reverse orientation. The definitions are in
`HearingTetrahedra.ProblemStatement`. -/
theorem congruent_of_isospectral : Claim := by
  intro v w hv hw hs
  have heatEq : HeatReadings.heat v = HeatReadings.heat w := HeatReadings.heat_eq_of_eigenvalues hs
  have H : CommonHeatData v w := commonHeatData v w hv hw hs
  by_cases h4 : FourOn v
  · have h4w : FourOn w := H.fourContact.mp h4
    obtain ⟨a, ha, _⟩ := (four_on_iff_unique_geometric_label v hv).mp h4
    obtain ⟨b, hb, _⟩ := (four_on_iff_unique_geometric_label w hw).mp h4w
    obtain ⟨Gv⟩ := fourContactHeatData v a hv ha
    obtain ⟨Gw⟩ := fourContactHeatData w b hw hb
    by_cases hab : WavePair a b
    · exact congruent_of_wavePair waveTracePresentations hab hv hw ha hb hs H heatEq Gv Gw
    · exact congruent_of_not_wavePair singleInsertionGermFormula acuteSingletonGermFormula hab hv hw ha hb
        H heatEq Gv Gw
  · have h4w : ¬ FourOn w := fun hw4 => h4 (H.fourContact.mpr hw4)
    exact lowContactInverse v w hv hw heatEq H.volume H.surfaceArea H.heatEdge H.radius h4 h4w

end HearingTetrahedra
