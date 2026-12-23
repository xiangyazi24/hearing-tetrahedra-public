import HearingTetrahedra.Wave.RowEvaluation.OrbitCoverStatements

/-!
# The carrier of an optical two-mirror row

A two-mirror row whose frozen angle is a pole is the end of a glide band. The statement below
describes the whole carrier: one compact interval of orbits and their reverses, the row at one
end, and at most one further row, also optical, at the other end.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The carrier of an optical two-mirror row consists of the time shifts of a continuous family
of rays over a compact interval, and of the reversed rays. Different parameters give different
orbits, and every ray of the component of the first ray is a time shift of a member of the family.
The row is traced at the start of the family; every other row traced by the carrier is optical and
is traced at the end of the family. -/
def OpticalBandCover : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ i, OpticalTwoMirror (rows i).row →
          ∀ K ∈ carriers v L, Carries v L K (rows i).contact →
            ∃ (w : ℝ) (x : ℝ → Path), 0 < w ∧ ContinuousOn x (Icc 0 w) ∧
              K = (⋃ s ∈ Icc 0 w,
                range (timeShift (x s)) ∪ range (timeShift (reversePath (x s)))) ∧
              (∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, x t ∈ range (timeShift (x s)) → s = t) ∧
              (∀ z ∈ connectedComponentIn (rays v L) (x 0), ∃ s ∈ Icc 0 w,
                z ∈ range (timeShift (x s))) ∧
              Carries v L (range (timeShift (x 0))) (rows i).contact ∧
              (∀ j, Carries v L K (rows j).contact → j = i ∨
                (OpticalTwoMirror (rows j).row ∧
                  Carries v L (range (timeShift (x w))) (rows j).contact)) ∧
              ∃ j, OpticalTwoMirror (rows j).row ∧
                Carries v L (range (timeShift (x w))) (rows j).contact

end HearingTetrahedra.Wave.RowEvaluation
