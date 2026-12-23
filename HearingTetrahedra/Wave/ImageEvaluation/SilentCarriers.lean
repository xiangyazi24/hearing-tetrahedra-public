import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements
import HearingTetrahedra.Wave.ImageEvaluation.OrbitItinerary

/-!
# Carriers that trace no least contact set

A silent carrier has period at most the first active time and traces no least contact set. The file
states four geometric properties of the rays of silent carriers.
-/

noncomputable section

open Filter Set
open scoped Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

/-- The ray runs along no edge: every interval of times contains a time at which the position lies
on at most one face. -/
def OffEdges (v : Fin 4 → Point) (y : Path) : Prop :=
  ∀ a b : ℝ, a < b → ∃ s ∈ Ioo a b, (contactFaces v (y s)).card ≤ 1

/-- The carrier `K` has period at most the first active time and traces no least contact set. -/
structure SilentCarrier (v : Fin 4 → Point) (L : ℝ) (K : Set Path) : Prop where
  /-- The vertices are affinely independent. -/
  independent : AffineIndependent ℝ v
  /-- The shape satisfies the standing conditions. -/
  shape : WaveShape v
  /-- The period is positive. -/
  pos : 0 < L
  /-- The period is at most the first active time. -/
  le : (L : WithTop ℝ) ≤ firstActive v
  /-- The set is a carrier. -/
  carrier : K ∈ carriers v L
  /-- The carrier traces no least contact set. -/
  silent : ∀ S, MinimizingContactSet v L S → ¬ Carries v L K S

/-- The rays of silent carriers that follow the image law are off all faces at a dense set of
times. -/
def ImageRaysTransversal : Prop :=
  ∀ v L K, SilentCarrier v L K → ∀ y ∈ K, FollowsImageLaw v y → Transversal v y

/-- The rays of silent carriers run along no edge. -/
def SilentRaysOffEdges : Prop :=
  ∀ v L K, SilentCarrier v L K → ∀ y ∈ K, OffEdges v y

/-- Silent carriers contain no bands: every orbit with the image law is an isolated axis of the
product of mirrors that unfolds it. -/
def SilentCarriersWithoutBands : Prop :=
  ∀ v L K, SilentCarrier v L K → ∀ O : DirectedOrbit v L, O.path ∈ K →
    FollowsImageLaw v O.path → ∀ (q : ℕ) (a : Fin q → ℝ) (τ : ℕ → ℝ), PlaceData v O.path L a τ →
      ∀ I : ImageItinerary O a, I.Adapted → I.Isolated

/-- In silent carriers all rays near a ray with the image law follow the image law. -/
def ImageLawOpen : Prop :=
  ∀ v L K, SilentCarrier v L K → ∀ y ∈ K, FollowsImageLaw v y →
    ∀ᶠ y' in 𝓝 y, y' ∈ K → FollowsImageLaw v y'

end HearingTetrahedra.Wave.ImageEvaluation
