import HearingTetrahedra.CrossMoment.PanelTailMoments
import HearingTetrahedra.CrossMoment.OUCartesianAction
import HearingTetrahedra.CrossMoment.OUDiagonalReading
import HearingTetrahedra.CrossMoment.CanonicalBrownian

/-! # The bridge cross moment
The continuous Brownian process is constructed on the repository's own
isonormal probability space. The action of the killed kernel on the eigenmodes and its diagonal are proved in the imported files. The countable panel carries the joint
maxima, including their supplementary angle.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace

namespace HearingTetrahedra.BridgeLaw
open CrossMoment
open BridgeReadingTransport BridgeDurationMaxima PanelTailMoments

/-- Take the planar Brownian bridge with covariance `2 (min s s' - s s')` in each coordinate, and its
maxima in two unit directions that make the angle `π - θ`, with `θ` strictly between `0` and `π`.
The mean of their product is `(π² - θ²) sin θ / (6 θ) - cos θ`. -/
theorem bridgeCrossMoment : BridgeCrossMoment := by
  intro θ hθ hπ
  obtain ⟨B,hB,hBm,_,_⟩ := CanonicalBrownian.wiener
  let a := direction 0
  let c := direction (Real.pi-θ)
  have ha : ‖a‖ = 1 := norm_direction 0
  have hc : ‖c‖ = 1 := norm_direction _
  have hact (τ : ℝ) (hτ : 0 < τ) :=
    OUCartesianAction.polar hB hBm hθ hπ (show 0 < τ/2 by positivity)
  have hdiag (τ : ℝ) (hτ : 0 < τ) :=
    OUDiagonalReading.diagonal hθ hπ hτ
  have H := OUBridgeMoment.crossMoment_of_return
    (μ:=panelLaw) (A:=high a) (B:=high c)
    (high_meas a) (high_meas c) (high_nonneg_ae a) (high_nonneg_ae c)
    (high_fourth ha) (high_fourth hc) (high_tail_ge ha) (high_tail_ge hc)
    hθ hπ hact hdiag
  rw [← product_reading θ]
  exact H

end HearingTetrahedra.BridgeLaw
