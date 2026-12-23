import HearingTetrahedra.Wave.RowEvaluation.LinkAperture
import HearingTetrahedra.Wave.RowEvaluation.PoleNumerator
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkEvaluation

/-!
# The value of the marks at the base point of an isolated ray with a pole

Two-mirror rows with an optical centre. The front of the first gap has a simple pole whose
hyperplane passes through the direction of the closed ray. The two marks at the base point read
a function of the frequency from this front. Under the law of the total delay this function
gives half of the circle integral of the row and a multiple of the oscillation at the length.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.ActiveRow
open HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

/-- **The marks at the base point have the value `target`.** There are apertures of the two marks
in arbitrarily small balls about the base point such that, for every narrow step function, the
marks read a function `Φ` of the frequency from the arrived front, and the reading of `Φ` under
every law of the total delay is `target`, up to rapid decay. -/
def CircleValue {m : ℕ} (D : EndLink m) (L : ℝ) (target : (ℝ → ℝ) → ℝ → ℂ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ R : ℝ, 0 < R → ∃ c₀ c₁ : Point → ℝ,
    IsAperture c₀ D.base R ∧ IsAperture c₁ D.base R ∧ IsAxial c₀ D.base (D.frame 0) ∧
      (∀ w, IsAxial c₁ D.base w) ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r₁, 0 < r₁ → r₁ < r₀ → ∀ f,
        StepFunction r₁ f → ∃ (η : ℝ) (Φ : ℝ → ℂ), 0 < η ∧ Measurable Φ ∧
          (∃ (B : ℝ) (j : ℕ), ∀ l, ‖Φ l‖ ≤ B * (1 + l ^ 2) ^ j) ∧ D.BaseValue c₀ c₁ f η Φ ∧
            ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → ρ =ᶠ[𝓝 L] 1 →
              ∀ χ : ℝ → ℝ, CircleCutoff χ δ₀ → RapidDecay fun k =>
                delayReading (fun T => ((T * ρ T : ℝ) : ℂ)) Φ k - target χ k

/-- **The value of a directed two-mirror orbit with an optical centre.** The numerator `n` is the
density of the front, with a cutoff `bc` near the central direction, times the coordinate across
the hyperplane of the pole. One half of the optical wave lies on the hyperplane. -/
def MirrorCircleValue : Prop :=
  ∀ r : Row, r.owner = .c3 → r.key.den r.key.c₀ = 0 → ∀ δ : ℝ, |δ| < Real.pi / 2 →
    r.fixed.value = r.key.wedge (Real.tan δ) → r.key.den (Real.tan δ) ≠ 0 →
    ∀ L : ℝ, 0 < L → ∀ a b c d : ℝ, MirrorConstants a b c d → b = r.key.Q * r.key.skew →
    ∀ η : ℝ, η = 1 ∨ η = -1 → a * c / b = η * r.key.c₀ → (1 - c ^ 2) / b = r.key.c₁ →
    ∀ (e G : Point ≃ᵃⁱ[ℝ] Point) (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) (x : ℝ),
      0 < x → MirrorFrame e (δ + Real.arctan (η * r.key.c₀)) (δ - Real.arctan (η * r.key.c₀))
        a b c d x (L - x) o p₀ G →
    ∀ (T : ℝ) (s : ℝ → ℝ), a ^ 2 < T → T < 1 → SmoothCosineBelow s T →
    ∃ ε : ℝ, 0 < ε ∧ ∃ κ : ℂ, ∀ (bc : Dir → ℝ) (n : Dir → ℂ), ContDiff ℝ ∞ bc →
      tsupport bc ⊆ Metric.ball ![a, 0, 0] ε → bc =ᶠ[𝓝 ![a, 0, 0]] 1 → ContDiff ℝ ∞ n →
      (∀ v, poleCoord 1 v ≠ 0 → n v = twoDensity r.key.nu (δ + Real.arctan (η * r.key.c₀))
        (δ - Real.arctan (η * r.key.c₀)) bc v * (poleCoord 1 v : ℂ)) →
      ∀ (m : ℕ) (D : EndLink m), D.base = p₀ → D.frame = o → D.sign = 1 →
        D.dir = edgeDir e s (δ + Real.arctan (η * r.key.c₀)) →
        D.shift = twoShift e s (δ + Real.arctan (η * r.key.c₀))
          (δ - Real.arctan (η * r.key.c₀)) →
        D.numer = n → D.plane = poleHalf 1 bc → D.turn = G → pathSign D.model D.image = 1 →
          CircleValue D L fun χ k =>
            rowCircle χ L r k / 2 + κ * Complex.exp (Complex.I * ((k * L : ℝ) : ℂ))

end HearingTetrahedra.Wave.PoleMoment
