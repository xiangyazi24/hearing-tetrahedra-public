import HearingTetrahedra.Wave.HalfSeries
import HearingTetrahedra.HeatTrace.Readings
import HearingTetrahedra.HeatTrace.MomentCoefficient
import HearingTetrahedra.ContactTypes.UniqueType
import HearingTetrahedra.ActiveRow.Comparison
import HearingTetrahedra.StrictTie.OutwardGram
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The statements that the rigidity theorem combines

This file defines the invariants of a tetrahedron that are read from the spectrum, and states the
results on which the main theorem rests: the heat invariants common to two isospectral tetrahedra,
the inverse theorem for at most three contacts, the inverse theorems for each type with four
contacts, the expansion of the wave trace at the first active length, and the inverse theorem for
equal multiplicities. Each statement is a definition of type `Prop`; the theorems are proved in
other files and collected in `HearingTetrahedra.MainTheorem`.

For each order of the four faces, the partial sums of the outward area vectors are the vertices of a
tetrahedron. The *certificate radius* of the order is the radius of the least ball that contains
them. The greatest of these radii governs the exponential rate of the heat trace, and the *contacts*
are the partial sums on the sphere of this ball.

The nine types of tetrahedra with four contacts are listed at `ContactTypes.SupportLabel`.
-/

noncomputable section

open Filter MeasureTheory
open OpenProblems.QEDM009
open HearingTetrahedra
open TetraGram
open CumulativeOrders
open ContactTypes
open StrictTie
open WithLp
open ActiveRow
open GermReading
open Comparison
open scoped BigOperators Topology
open Classical

namespace HearingTetrahedra.Rigidity

/-- Equality of all positive-index Dirichlet eigenvalues, counted with multiplicity. -/
def SpectrumEqual (v w : Fin 4 → E3) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    dirichletEigenvalue (interior (tetra v)) k =
      dirichletEigenvalue (interior (tetra w)) k

/-- Congruence of the two closed tetrahedra by an ambient Euclidean isometry. -/
def Congruent (v w : Fin 4 → E3) : Prop :=
  ∃ e : E3 ≃ᵢ E3, e '' tetra v = tetra w

/-- The cumulative radius: the greatest radius of the least balls that contain the partial sums of
the outward area vectors, over the three cyclic orders of the faces, divided by three times the
volume. -/
def cumulativeRadius (v : Fin 4 → E3) : ℝ :=
  max (certificate v 0).radius (max (certificate v 1).radius (certificate v 2).radius) /
    (3 * volume v)

/-- The invariants that two tetrahedra with the same heat trace share. -/
structure CommonHeatData (v w : Fin 4 → E3) : Prop where
  /-- The volumes agree. -/
  volume : volume v = volume w
  /-- The total face areas agree. -/
  surfaceArea : surfaceArea v = surfaceArea w
  /-- The edge heat coefficients agree. -/
  heatEdge : heatEdge v = heatEdge w
  /-- The largest cumulative-order radii agree. -/
  radius : cumulativeRadius v = cumulativeRadius w
  /-- One tetrahedron has four contacts exactly when the other has. -/
  fourContact : FourOn v ↔ FourOn w

/-- The Gaussian multiplicity `q` of a tetrahedron with four contacts of the given type. It is the
total Gaussian mass of the cones at the contacts: `k + 1` for `interior k`, `1/2` for `triangle
false`, `pair _` and `single true`, `1` for `triangle true`, and a number strictly between `0` and
`1/4` for `single false`. -/
def MultiplicitySpec (l : SupportLabel) (q : ℝ) : Prop :=
  match l with
  | .interior k => q = (k.val : ℝ) + 1
  | .triangle false => q = 1 / 2
  | .triangle true => q = 1
  | .pair _ => q = 1 / 2
  | .single true => q = 1 / 2
  | .single false => 0 < q ∧ q < 1 / 4

/-- Which types have a zero Crelle numerator. It is nonzero for `triangle false` and `pair false`,
zero for `triangle true`, `pair true` and `single true`, and there is no condition for the other
types. -/
def DefectSpec (l : SupportLabel) (Z : ℝ) : Prop :=
  match l with
  | .triangle false | .pair false => Z ≠ 0
  | .triangle true | .pair true | .single true => Z = 0
  | .interior _ | .single false => True

/-- The sign of the first integer coefficient after the leading one: positive for `triangle false`
and `single false`, and zero for the other seven types. -/
def IntegerCoefficientSpec (l : SupportLabel) (c : ℝ) : Prop :=
  match l with
  | .triangle false | .single false => 0 < c
  | .interior _ | .triangle true | .pair _ | .single true => c = 0

/-- The two types, `triangle false` and `single false`, for which the inverse theorem uses the whole
coefficient sequence. For the other types the first two coefficients are enough. -/
def NeedsCompleteGerm (l : SupportLabel) : Prop :=
  l = .triangle false ∨ l = .single false

/-- The heat invariants of a tetrahedron with four contacts of the type `l`. -/
structure FourContactHeatData (v : Fin 4 → E3) (l : SupportLabel) : Type where
  /-- The Gaussian cone multiplicity. -/
  q : ℝ
  /-- The multiplicity is positive. -/
  q_pos : 0 < q
  /-- The multiplicity has the value or bounds assigned to the type. -/
  q_spec : MultiplicitySpec l q
  /-- The signed Crelle numerator of a maximizing order. -/
  defect : ℝ
  /-- Crelle's identity between the product of the face areas, the volume and the cumulative radius.
  -/
  crelle : HearingTetrahedra.StrictTie.CrelleEquation (faceAreaProduct v) ((9 * volume v ^ 2 / 2) ^ 2)
    (3 * volume v * cumulativeRadius v) defect
  /-- The defect vanishes or does not vanish according to the type. -/
  defect_spec : DefectSpec l defect
  /-- The common four-contact radius is positive. -/
  radius_pos : 0 < cumulativeRadius v
  /-- The leading coefficient that is read from the heat trace is a function of the volume and of
  `q` times the squared product of the face areas. -/
  leading : HeatReadings.readFourCoeff (HeatReadings.readMoment (HeatReadings.heat v)) =
    HeatReadings.fourCoeff (volume v) q (faceAreaProduct v)
  /-- The coefficients of the expansion of the scaled bridge moments. -/
  germ : ℕ → ℝ
  /-- The bridge moments have this expansion up to the first integer power after the leading one. -/
  germ_one : BridgeCoefficient.Through
    (BridgeCoefficient.scaledBridge (cumulativeRadius v)
      (HeatReadings.readMoment (HeatReadings.heat v))) germ 1
  /-- For the types `triangle false` and `single false` the bridge moments have this expansion up to
  every integer power. -/
  germ_complete : NeedsCompleteGerm l → ∀ j : ℕ,
    Tendsto (BridgeCoefficient.residual
      (BridgeCoefficient.scaledBridge (cumulativeRadius v)
        (HeatReadings.readMoment (HeatReadings.heat v))) germ j)
      atTop (𝓝 (germ j))
  /-- The first coefficient after the leading one has the sign that belongs to the type. -/
  integer_spec : IntegerCoefficientSpec l (germ 1)

/-- The sequence `c` is the full coefficient sequence of the expansion of the scaled bridge moments
of `v`, which are read from its heat trace. -/
def CompleteGermReading (v : Fin 4 → E3) (c : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, Tendsto (BridgeCoefficient.residual
    (BridgeCoefficient.scaledBridge (cumulativeRadius v)
      (HeatReadings.readMoment (HeatReadings.heat v))) c j)
    atTop (𝓝 (c j))

/-- The outward area vectors of `v` and `w` have the same Gram matrix after a permutation of the
faces. -/
def OutwardGramMatch (v w : Fin 4 → E3) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 4), ∀ i j,
    inner ℝ (toLp 2 (AreaNormals.outwardAreaVector v i))
        (toLp 2 (AreaNormals.outwardAreaVector v j)) =
      inner ℝ (toLp 2 (AreaNormals.outwardAreaVector w (ρ i)))
        (toLp 2 (AreaNormals.outwardAreaVector w (ρ j)))

/-- Two tetrahedra with the same Dirichlet eigenvalues have the same volume, surface area, edge
coefficient and cumulative radius, and either both have four contacts or neither has. -/
def SpectralHeatData : Prop :=
  ∀ (v w : Fin 4 → E3), AffineIndependent ℝ v → AffineIndependent ℝ w →
    SpectrumEqual v w → CommonHeatData v w

/-- Two tetrahedra without four contacts are congruent if they have the same heat trace, volume,
surface area, edge coefficient and cumulative radius. -/
def LowContactInverse : Prop :=
  ∀ (v w : Fin 4 → E3), AffineIndependent ℝ v → AffineIndependent ℝ w →
    HeatReadings.heat v = HeatReadings.heat w →
    volume v = volume w → surfaceArea v = surfaceArea w → heatEdge v = heatEdge w →
    cumulativeRadius v = cumulativeRadius w → ¬ FourOn v → ¬ FourOn w → Congruent v w

/-- Every nondegenerate tetrahedron of one of the nine types has the heat invariants described by
`FourContactHeatData`. -/
def FourContactHeat : Prop :=
  ∀ (v : Fin 4 → E3) (l : SupportLabel), AffineIndependent ℝ v → l.Holds v →
    Nonempty (FourContactHeatData v l)

/-- If all three cyclic orders of a tetrahedron are maximizing with four interior contacts (type
`interior 2`), then its outward area vectors are given by the three weights of a strict tie. The
squared volume and the cumulative radius are then the stated functions of the weights. -/
def ThreeOrdersPresentation : Prop :=
  ∀ (v : Fin 4 → E3), AffineIndependent ℝ v → Interior v 3 →
    ∃ S : StrictTieShape (E := Point),
      (∀ i, S.areaVector i = toLp 2 (AreaNormals.outwardAreaVector v i)) ∧
      (9 * volume v ^ 2 / 2) ^ 2 = S.weightSum ^ 2 * S.weightProduct ∧
      HearingTetrahedra.StrictTie.CrelleEquation (faceAreaProduct v) ((9 * volume v ^ 2 / 2) ^ 2)
        (3 * volume v * cumulativeRadius v) (-2 * S.weightProduct)

/-- Two tetrahedra of type `triangle false` with the same coefficient sequence of the bridge moments
and the same volume, surface area, cumulative radius and edge coefficient have the same Gram matrix
of outward area vectors, up to a permutation of the faces. -/
def SingleInsertionGramInverse : Prop :=
  ∀ (v w : Fin 4 → E3) (c : ℕ → ℝ), AffineIndependent ℝ v → AffineIndependent ℝ w →
    Triangle v false → Triangle w false → CompleteGermReading v c → CompleteGermReading w c →
    volume v = volume w → surfaceArea v = surfaceArea w →
    cumulativeRadius v = cumulativeRadius w → heatEdge v = heatEdge w → OutwardGramMatch v w

/-- Two tetrahedra of type `pair true` with the same volume, surface area and cumulative radius have
the same Gram matrix of outward area vectors, up to a permutation of the faces. -/
def ZeroPairGramInverse : Prop :=
  ∀ (v w : Fin 4 → E3), AffineIndependent ℝ v → AffineIndependent ℝ w →
    Pair v true → Pair w true → volume v = volume w →
    surfaceArea v = surfaceArea w → cumulativeRadius v = cumulativeRadius w → OutwardGramMatch v w

/-- Two tetrahedra of type `pair false` with the same normalized area product, volume, surface area,
cumulative radius and edge coefficient have the same Gram matrix of outward area vectors, up to a
permutation of the faces. -/
def NonzeroPairGramInverse : Prop :=
  ∀ (v w : Fin 4 → E3), AffineIndependent ℝ v → AffineIndependent ℝ w →
    Pair v false → Pair w false → normalizedAreaProduct v = normalizedAreaProduct w →
    volume v = volume w → surfaceArea v = surfaceArea w →
    cumulativeRadius v = cumulativeRadius w → heatEdge v = heatEdge w → OutwardGramMatch v w

/-- Two tetrahedra of type `single true` with the same volume, surface area and cumulative radius
have the same Gram matrix of outward area vectors, up to a permutation of the faces. -/
def OrthogonalSingletonGramInverse : Prop :=
  ∀ (v w : Fin 4 → E3), AffineIndependent ℝ v → AffineIndependent ℝ w →
    Single v true → Single w true → volume v = volume w →
    surfaceArea v = surfaceArea w → cumulativeRadius v = cumulativeRadius w → OutwardGramMatch v w

/-- Two tetrahedra of type `single false` with the same coefficient sequence of the bridge moments
and the same volume, surface area and cumulative radius have the same Gram matrix of outward area
vectors, up to a permutation of the faces. -/
def AcuteSingletonGramInverse : Prop :=
  ∀ (v w : Fin 4 → E3) (c : ℕ → ℝ), AffineIndependent ℝ v → AffineIndependent ℝ w →
    Single v false → Single w false → CompleteGermReading v c → CompleteGermReading w c →
    volume v = volume w → surfaceArea v = surfaceArea w →
    cumulativeRadius v = cumulativeRadius w → OutwardGramMatch v w

/-- If a tetrahedron of type `triangle false` and one of type `single false` have the same
coefficient sequence of the bridge moments and the same volume and cumulative radius, then their
normalized area products are equal. -/
def SingleInsertionAcuteProduct : Prop :=
  ∀ (v w : Fin 4 → E3) (c : ℕ → ℝ), AffineIndependent ℝ v → AffineIndependent ℝ w →
    Triangle v false → Single w false → CompleteGermReading v c → CompleteGermReading w c →
    volume v = volume w → cumulativeRadius v = cumulativeRadius w →
    normalizedAreaProduct v = normalizedAreaProduct w

/-- A tetrahedron of type `pair true` and one of type `single true` cannot have the same normalized
area product, volume, surface area, cumulative radius and edge coefficient. -/
def PairSingletonEdgeSeparation : Prop :=
  ∀ (v w : Fin 4 → E3), AffineIndependent ℝ v → AffineIndependent ℝ w →
    Pair v true → Single w true → normalizedAreaProduct v = normalizedAreaProduct w →
    volume v = volume w → surfaceArea v = surfaceArea w →
    cumulativeRadius v = cumulativeRadius w → heatEdge v = heatEdge w → False

/-- The six pairs of equal types for which the heat trace determines the tetrahedron. -/
def SameHeatPair (a b : SupportLabel) : Prop :=
  (a = .interior 2 ∧ b = .interior 2) ∨ (a = .triangle false ∧ b = .triangle false) ∨
    (a = .pair true ∧ b = .pair true) ∨ (a = .pair false ∧ b = .pair false) ∨
    (a = .single true ∧ b = .single true) ∨ (a = .single false ∧ b = .single false)

/-- The seven types whose first integer coefficient after the leading one is zero. -/
def ZeroIntegerType (l : SupportLabel) : Prop :=
  match l with
  | .interior _ | .triangle true | .pair _ | .single true => True
  | .triangle false | .single false => False

/-- The two types whose first integer coefficient after the leading one is positive. -/
def PositiveIntegerType (l : SupportLabel) : Prop :=
  match l with
  | .triangle false | .single false => True
  | .interior _ | .triangle true | .pair _ | .single true => False

/-- The fourteen pairs of a type with zero and a type with positive first integer coefficient, in
either order. -/
def IntegerGermPair (a b : SupportLabel) : Prop :=
  (ZeroIntegerType a ∧ PositiveIntegerType b) ∨ (PositiveIntegerType a ∧ ZeroIntegerType b)

/-- The thirteen pairs of types that are excluded by Crelle's identity and the multiplicities, in
one order. -/
def CrelleBasePair (a b : SupportLabel) : Prop :=
  match a, b with
  | .interior 0, .pair true | .interior 0, .single true
  | .interior 1, .triangle true | .interior 1, .pair true | .interior 1, .single true
  | .interior 2, .triangle true | .interior 2, .pair true | .interior 2, .single true
  | .triangle false, .single true | .triangle true, .pair true | .triangle true, .single true
  | .pair false, .pair true | .pair false, .single true => True
  | _, _ => False

/-- The thirteen pairs of types that are excluded by Crelle's identity and the multiplicities, in
either order. -/
def CrellePair (a b : SupportLabel) : Prop := CrelleBasePair a b ∨ CrelleBasePair b a

/-- The pair of the types `triangle false` and `single false`, in either order. -/
def SingleInsertionAcutePair (a b : SupportLabel) : Prop :=
  (a = .triangle false ∧ b = .single false) ∨ (a = .single false ∧ b = .triangle false)

/-- The pair of the types `pair true` and `single true`, in either order. -/
def PairAgainstSingleton (a b : SupportLabel) : Prop :=
  (a = .pair true ∧ b = .single true) ∨ (a = .single true ∧ b = .pair true)

/-- The eleven pairs of types that are compared by their wave traces, in one order. -/
def WaveBasePair (a b : SupportLabel) : Prop :=
  match a, b with
  | .interior 0, .interior 0 | .interior 0, .interior 1 | .interior 0, .interior 2
  | .interior 0, .triangle true | .interior 0, .pair false
  | .interior 1, .interior 1 | .interior 1, .interior 2 | .interior 1, .pair false
  | .interior 2, .pair false | .triangle true, .triangle true | .triangle true, .pair false => True
  | _, _ => False

/-- The eleven pairs of types that are compared by their wave traces, in either order. -/
def WavePair (a b : SupportLabel) : Prop := WaveBasePair a b ∨ WaveBasePair b a

/-- The four pairs of types among the eleven that can have equal Gaussian multiplicities, in one
order. -/
def EqualMultiplicityBasePair (a b : SupportLabel) : Prop :=
  match a, b with
  | .interior 0, .interior 0 | .interior 0, .triangle true
  | .interior 1, .interior 1 | .triangle true, .triangle true => True
  | _, _ => False

/-- The four pairs of types among the eleven that can have equal Gaussian multiplicities, in either
order. -/
def EqualMultiplicityWavePair (a b : SupportLabel) : Prop :=
  EqualMultiplicityBasePair a b ∨ EqualMultiplicityBasePair b a

/-- The five types that occur in the eleven wave pairs. -/
def WaveCensusType (l : SupportLabel) : Prop :=
  match l with
  | .interior _ | .triangle true | .pair false => True
  | .triangle false | .pair true | .single _ => False

/-- The condition on a tetrahedron of type `pair false` under which its wave trace is evaluated:
twice the cumulative radius times the scale of the keys is at most `1/√2`. It holds for every such
tetrahedron that occurs in a comparison of two isospectral tetrahedra. -/
def NonzeroPairComparisonDomain (v : Fin 4 → E3) : Prop :=
  (2 * cumulativeRadius v * normalizedKeyScale v) ^ 2 ≤ 1 / 2

/-- The wave trace of a tetrahedron up to its first active length: the length, the list of the
closed paths of this length that meet an active edge, and the half-integer powers of the windowed
trace. -/
structure FirstActivePresentation (v : Fin 4 → E3) (hv : AffineIndependent ℝ v) : Type where
  /-- The first active length. -/
  clock : ℝ
  /-- The first active length is positive. -/
  clock_pos : 0 < clock
  /-- It is the least perimeter of a triangle that marks an active edge and whose corners together
  meet all four faces. -/
  clock_spec : HearingTetrahedra.FirstActive.firstActive v = (clock : WithTop ℝ)
  /-- The number of rows. Rows with the same key are counted separately. -/
  rowCount : ℕ
  /-- The rows: one for each contact set of least perimeter. -/
  rows : Fin rowCount → PhysicalRow v hv clock clock_pos
  /-- There is at least one row. -/
  rowCount_pos : 0 < rowCount
  /-- Every contact set of least perimeter is listed exactly once. -/
  census : CompleteFirstActiveCensus v hv clock clock_pos rows
  /-- At every length below the first active one the half-integer powers of the windowed trace
  vanish after the subtraction of a multiple of the glide profile. -/
  silent : ∀ t : ℝ, 0 < t → t < clock → ∃ a : ℂ, HalfSeries (eigenvalueSequence v) t a 0
  /-- At the first active length the coefficients of the half-integer powers are those of the Borel
  transform of the finite sum over the rows. -/
  atFirst : ∃ (a : ℂ) (c : ℕ → ℂ), HalfSeries (eigenvalueSequence v) clock a c ∧
    BorelRowExpansion clock (fun i => (rows i).row) c

/-- The wave traces of two tetrahedra up to their first active lengths. -/
structure WavePairData (v w : Fin 4 → E3) (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) : Type where
  /-- The wave trace of the first tetrahedron. -/
  first : FirstActivePresentation v hv
  /-- The wave trace of the second tetrahedron. -/
  second : FirstActivePresentation w hw

/-- Every nondegenerate tetrahedron of the types `interior _`, `triangle true` and `pair false`, in
the last case under the condition `NonzeroPairComparisonDomain`, has a finite positive first active
length at which its wave trace has the expansion described by `FirstActivePresentation`. -/
def WaveTracePresentations : Prop :=
  ∀ (v : Fin 4 → E3) (l : SupportLabel) (hv : AffineIndependent ℝ v),
    WaveCensusType l → l.Holds v → (l = .pair false → NonzeroPairComparisonDomain v) →
    Nonempty (FirstActivePresentation v hv)

/-- Two tetrahedra with the same volume, surface area and edge coefficient are congruent if they
have the same first active length and if their rows have the same total multiplicity of every key
and the same sum of the constant terms. The types form one of the four pairs with equal Gaussian
multiplicities. -/
def EqualMultiplicityInverse : Prop :=
  ∀ (v w : Fin 4 → E3) (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (a b : SupportLabel), a.Holds v → b.Holds w → EqualMultiplicityWavePair a b →
    volume v = volume w → surfaceArea v = surfaceArea w → heatEdge v = heatEdge w →
    (D : WavePairData v w hv hw) → D.first.clock = D.second.clock →
    (∀ k, mult Finset.univ (fun i => (D.first.rows i).row) k =
      mult Finset.univ (fun j => (D.second.rows j).row) k) →
    (∑ i : Fin D.first.rowCount, frozen (D.first.rows i).row) =
      ∑ j : Fin D.second.rowCount, frozen (D.second.rows j).row → Congruent v w

end HearingTetrahedra.Rigidity
