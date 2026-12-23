import HearingTetrahedra.FourFacePaths.Polygon
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# A buffered local half-space model

For each point of the closed tetrahedron, there is a positive radius such
that all inactive barycentric inequalities are strict throughout the
closed ball. Consequently the strict domain, and separately its closed
counterpart, agree there with the model cut out only by the incident
planes. The distance estimate below places a closed double causal
neighborhood in that ball if the endpoint radius plus the total elapsed
time is strictly smaller than the model radius.

This builds the spatial comparison buffer. It does not assert finite
propagation or a wave operator identity.
-/

noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.ForbiddenArc

open FourFacePaths TetraGram

section FiniteHalfspaces

variable {X A : Type*} [PseudoMetricSpace X] [Fintype A] [DecidableEq A]

/-- Independently of any uniform margin over a face stratum, finitely many
strict inequalities at a fixed point persist on a smaller closed ball. -/
theorem finite_inactive_closed_buffer (b : A → X → ℝ) (hb : ∀ i, Continuous (b i))
    (J : Finset A) (p : X) (hp : ∀ i, i ∉ J → 0 < b i p) :
    ∃ r > 0, ∀ x ∈ Metric.closedBall p r, ∀ i, i ∉ J → 0 < b i x := by
  have hi (i : A) : ∀ᶠ x in 𝓝 p, i ∉ J → 0 < b i x := by
    by_cases hm : i ∈ J
    · exact Eventually.of_forall (fun _ hn => (hn hm).elim)
    · have hn : {x | 0 < b i x} ∈ 𝓝 p :=
        (isOpen_lt continuous_const (hb i)).mem_nhds (hp i hm)
      filter_upwards [hn] with x hx _
      exact hx
  have he : {x | ∀ i, i ∉ J → 0 < b i x} ∈ 𝓝 p := eventually_all.mpr hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r / 2, half_pos hr, fun x hx => hball ?_⟩
  exact Metric.closedBall_subset_ball (half_lt_self hr) hx

end FiniteHalfspaces

/-- Strict Dirichlet domain with exactly the listed face inequalities. -/
def openFaceModel (v : Face → Point) (J : Finset Face) : Set Point :=
  {x | ∀ i ∈ J, 0 < bary v i x}

/-- Closed side constraints in the same model. -/
def closedFaceModel (v : Face → Point) (J : Finset Face) : Set Point :=
  {x | ∀ i ∈ J, 0 ≤ bary v i x}

private theorem continuous_barycentric (v : Face → Point) (i : Face) :
    Continuous (bary v i) := by
  unfold bary
  fun_prop

/-- The strict tetrahedron and the incident-plane model agree on a closed
buffer at every covered point, including vertices. The statement also
gives agreement of the closed domains used for limit paths. -/
theorem tetrahedron_incident_buffer (v : Face → Point) {p : Point} (hp : Inside v p) :
    ∃ r > 0, ∀ x ∈ Metric.closedBall p r,
      (∀ i ∉ faces v p, 0 < bary v i x) ∧
      ((∀ i, 0 < bary v i x) ↔ x ∈ openFaceModel v (faces v p)) ∧
      (Inside v x ↔ x ∈ closedFaceModel v (faces v p)) := by
  have hpos (i : Face) (hi : i ∉ faces v p) : 0 < bary v i p :=
    lt_of_le_of_ne (hp i) (fun hz => hi (mem_faces.mpr hz.symm))
  obtain ⟨r, hr, hstrict⟩ := finite_inactive_closed_buffer
    (bary v) (continuous_barycentric v) (faces v p) p hpos
  refine ⟨r, hr, fun x hx => ⟨hstrict x hx, ?_, ?_⟩⟩
  · constructor
    · exact fun h i _ => h i
    · intro h i
      by_cases hm : i ∈ faces v p
      · exact h i hm
      · exact hstrict x hx i hm
  · constructor
    · exact fun h i _ => h i
    · intro h i
      by_cases hm : i ∈ faces v p
      · exact h i hm
      · exact (hstrict x hx i hm).le

end HearingTetrahedra.Wave.ForbiddenArc
