import HearingTetrahedra.Wave.RowEvaluation.OrbitReads
import HearingTetrahedra.Wave.RowEvaluation.PlanarSection
import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPeriod
import HearingTetrahedra.Wave.OrbitCover.KindCensus
import HearingTetrahedra.Wave.ForbiddenTrace.ForbiddenTraceTheorem

/-!
# The evaluation of the carriers of planar rows from the reads of the two directions

A carrier with a planar row carries no other row and consists of the two directions of one
closed triangle. Each direction, run in the face, reads half of the circle integral of the row.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Dirichlet
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The reads of the two directions of a planar ray.** A carrier of a planar row is covered by
two directed closed rays, each determined by its places at the marks, and the Dirichlet trace near
each of them reads the directed planar section. -/
def PlanarOrbitReads : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (L : ℝ) (hL : 0 < L),
      firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        ∀ i, PlanarRow (rows i).row → ∀ K ∈ carriers v L, Carries v L K (rows i).contact →
          (∀ y ∈ K, K = range (timeShift y) ∪ range (timeShift (reversePath y))) →
            ∃ (O : Bool → DirectedOrbit v L) (q : Bool → ℕ) (a : ∀ b, Fin (q b + 1) → ℝ),
              OrbitCover K O ∧ (∀ b l, 0 < a b l) ∧ (∀ b, ∑ l, a b l < L) ∧
                (∀ b, ∀ y ∈ rays v L, y 0 = (O b).path 0 →
                  (∀ l, y (lateTime L (a b) l) = (O b).path (lateTime L (a b) l)) →
                    y = (O b).path) ∧
                ∀ b, OrbitRead B (O b) (a b) (planarDirectedSection (rows i).row L)

/-- **Evaluation of the carriers of planar rows**, from the reads of the two directions. -/
theorem evaluationOf_planarRow_of_orbitReads (reads : PlanarOrbitReads) : EvaluationOf PlanarRow := by
  classical
  intro v hv hshape B L hL hfa n rows census _ K hK carried hcarried hex
  obtain ⟨i, rfl, hrow, hrange⟩ :=
    planarCensus hv hshape hL hfa rows census hK carried hcarried hex
  have hcar := (hcarried i).mp (Finset.mem_singleton_self i)
  obtain ⟨O, q, a, cover, hpos, hsum, hplace, hread⟩ :=
    reads v hv hshape B L hL hfa n rows census i hrow K hK hcar hrange
  obtain ⟨δ, ε, η, hδ, hε, hη, heval⟩ := carrier_of_reads cover
    ForbiddenTrace.forbiddenTrace hv B hL (periodIsolation v hv hshape L hL hfa.ge) hpos hsum
      hplace (target := fun _ => planarDirectedSection (rows i).row L) hread
  refine ⟨0, δ, ε, η, hδ, hε, hη, fun χ hχ ρ hρ m θ hθ A hA => ⟨0, ?_⟩⟩
  refine (congrArg RapidDecay (funext fun k => ?_)).mp (heval χ hχ ρ hρ m θ hθ A hA)
  have h := planarSection_eq_rowCircle hrow L χ k
  unfold planarSection at h
  rw [Fintype.sum_bool, h, Finset.sum_singleton]
  simp

end HearingTetrahedra.Wave.RowEvaluation
