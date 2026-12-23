import HearingTetrahedra.Wave.PoleEnd.MirrorEndChart
import HearingTetrahedra.Wave.RowEvaluation.MirrorEndBase
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndSum

/-!
# The integral at the base point and the ends of the optical band

The chart of the directions at an end with a frame of two mirrors gives the integral at the base
point, and with it the ends of the optical band are read.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The chart at an end with a frame of two mirrors exists.** -/
theorem mirrorEndChart : MirrorEndChart := by
  intro e G ψ φ a b c d X Y o p₀ hc hf hL s T hs hT haT
  obtain ⟨ξ, m, shift, ρ, hρ, chart⟩ := PoleEnd.exists_poleEndChart hf hc hL haT hT hs
  refine ⟨ρ, hρ, fun n q hn hq hns hqs hev => ?_⟩
  obtain ⟨S, S', χ, H, K, Ψ, ζ, ε', h, value⟩ := chart (endFrame o)
    (by simp [endFrame, Equiv.swap_apply_def]) (by simp [endFrame])
    (by simp [endFrame]) n q hn
    (hns.trans Metric.ball_subset_closedBall) hq (hqs.trans Metric.ball_subset_closedBall) hev
  exact ⟨ξ, m, S, S', χ, H, K, Ψ, ζ, ε', h, shift, value⟩

/-- **The integral at the base point for every end with a frame of two mirrors.** -/
theorem mirror_baseValue : MirrorBaseValue := mirrorBaseValue mirrorEndChart

/-- **The integral at the base point of an optical end section.** -/
theorem optical_baseValue : OpticalBaseValue := opticalBaseValue mirror_baseValue

/-- **The end sections of an optical band are read.** -/
theorem optical_endReading (local_comparison : LocalComparison) (regular : ModelsRegular)
    (forbidden : ForbiddenTrace) (front : WedgeFrontPole) : OpticalEndReading :=
  opticalEndReading optical_baseValue local_comparison regular forbidden front

end HearingTetrahedra.Wave.RowEvaluation
