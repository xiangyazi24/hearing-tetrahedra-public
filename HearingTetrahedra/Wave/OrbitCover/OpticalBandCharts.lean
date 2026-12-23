import HearingTetrahedra.Wave.OrbitCover.OpticalBandMember
import HearingTetrahedra.Wave.OrbitCover.OpticalEndRow

/-! # The optical local charts from three facts on the component

The two sided chart of `OpticalBandMember` and the one sided chart of `OpticalEndRow` give
`OpticalLocalCharts` from the three facts stated as `OpticalMemberFacts`. -/

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

/-- Three facts on the members of an optical component: a traced row is
optical, and at a member which traces no row the holonomy reverses orientation and the period is
primitive. -/
def OpticalMemberFacts : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ i, OpticalTwoMirror (rows i).row →
          ∀ y₀ ∈ rays v L, Carries v L (range (timeShift y₀)) (rows i).contact →
            ∀ y ∈ connectedComponentIn (rays v L) y₀,
              (∀ j, Carries v L (range (timeShift y)) (rows j).contact →
                OpticalTwoMirror (rows j).row) ∧
              ((∀ j, ¬ Carries v L (range (timeShift y)) (rows j).contact) →
                (∀ (s : ℝ) (m : ℕ) (τ : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point)
                  (c : ℕ → Point), Unfolding v (timeShift y s) L m τ d M c →
                  LinearMap.det ((holonomy M m).linearIsometryEquiv.toLinearEquiv :
                    Point →ₗ[ℝ] Point) = -1) ∧
                ∀ θ : ℝ, (∀ u, y (u + θ) = y u) → ∃ k : ℤ, θ = k * L)

theorem opticalLocalCharts_of_memberFacts (facts : OpticalMemberFacts) : OpticalLocalCharts := by
  intro v hv hs L hL clock n rows census proper i hi y₀ hy₀ hcar y hy
  obtain ⟨hopt, hrest⟩ := facts v hv hs L hL clock n rows census proper i hi y₀ hy₀ hcar y hy
  by_cases h : ∃ j, Carries v L (range (timeShift y)) (rows j).contact
  · obtain ⟨j, hj⟩ := h
    exact localOpticalChart_of_carried census (hopt j hj)
      (connectedComponentIn_subset (rays v L) y₀ hy) hj
  · have hno : ∀ j, ¬ Carries v L (range (timeShift y)) (rows j).contact :=
      fun j hj => h ⟨j, hj⟩
    obtain ⟨hdet, hprim⟩ := hrest hno
    exact localOpticalChart_of_member hs clock census proper hi hy₀ hcar hy hno hdet hprim

end HearingTetrahedra.Wave.OrbitCover
