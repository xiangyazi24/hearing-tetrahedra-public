import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndCircle
import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndLink
import HearingTetrahedra.Wave.RowEvaluation.AltitudeRowAssembly
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndCore

/-!
# The reading of the end section of an altitude band at a tied row

The tight end sections at a tied perpendicular are read as minus the transverse mass over `4π`
times the glide profile plus the whole circle of the row. The one input is the integral at the
base point, `TiedBaseValue`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The integral at the base point of a tied end section.** For a chain whose frame at the base
point is that of two mirrors with the constants `(0, σ, c, 1)`, and for a numerator and a density
on the hyperplane of the pole that belong to a cutoff with small support, there are apertures in
arbitrarily small balls about the base point, equal to one near it, such that every profile with
small support, transverse to the band, reads the value `endSum`. -/
def TiedBaseValue : Prop :=
  ∀ (v : Fin 4 → Point) (L σ c x : ℝ) (r : ℕ) (W : WedgeEnd r) (e : Point ≃ᵃⁱ[ℝ] Point),
    AffineIndependent ℝ v → MirrorConstants 0 σ c 1 → W.Fits L → W.edge = e → W.sign = -1 →
      W.slope = 0 → pathSign W.model W.image = 1 → 0 < x → x < L →
      (∃ o : OrthonormalBasis (Fin 3) ℝ Point,
        MirrorFrame e W.outAzimuth W.inAzimuth 0 σ c 1 x (L - x) o W.base W.turn ∧
          W.frame 0 = o 0 ∧ W.frame 1 = o 2 ∧ W.frame 2 = o 1) →
      ∀ (s : ℝ → ℝ) (T : ℝ), SmoothCosineBelow s T → 0 < T → T < 1 →
        ∃ ε : ℝ, 0 < ε ∧ ∀ (bc : Dir → ℝ) (n : Dir → ℂ), ContDiff ℝ ∞ bc →
          tsupport bc ⊆ Metric.ball W.central ε → bc =ᶠ[𝓝 W.central] 1 →
          (∀ u, poleCoord W.sign u ≠ 0 → n u =
            twoDensity (Real.pi / W.opening) W.outAzimuth W.inAzimuth bc u *
              (poleCoord W.sign u : ℂ)) →
          (W.endLink s n (poleHalf W.sign bc)).Fits L → ∀ R₀ : ℝ, 0 < R₀ →
            ∃ (b₀ b₁ : Point → ℝ) (r₁ size : ℝ), IsAperture b₀ W.base R₀ ∧
              IsAperture b₁ W.base R₀ ∧ 0 < r₁ ∧ 0 < size ∧
              (∀ z ∈ Metric.ball W.base r₁, b₀ z = 1 ∧ b₁ z = 1) ∧
              ∀ (P : SectionProfile) (inner outer : ℝ), ContDiff ℝ ∞ P.step →
                ContDiff ℝ ∞ P.profile → HasCompactSupport P.profile →
                EndProfile P inner outer → outer < size → P.origin = W.base →
                P.frame 0 = W.frame 0 → (P.frame 1 = W.frame 1 ∨ P.frame 1 = -W.frame 1) →
                (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < size ∧ (∀ t ≤ -ℓ, P.step t = 0) ∧
                  ∀ t, ℓ ≤ t → P.step t = 1) →
                ∃ η₁ : ℝ, 0 < η₁ ∧ (W.endLink s n (poleHalf W.sign bc)).BaseValue b₀
                  (fun z => P.profile (P.across z) * b₁ z) P.step η₁
                    (endSum L 0 σ c 1 n (poleHalf W.sign bc) (∫ t, P.profile t))

end HearingTetrahedra.Wave.RowEvaluation
