import HearingTetrahedra.Wave.RowEvaluation.FrontKernel

/-!
# The wedge front at an optical azimuth

If the ray through the edge is also the limit of a direct or a reflected ray, the angular
density has a simple pole in the directions. The front is then the principal value of the
superposition of plane waves and one half of the direct or reflected wave. The principal value
is written as an absolutely convergent integral: the integrand is averaged with its value at the
reflection in the hyperplane of the pole.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The reflection of the directions in the hyperplane `g = τ g'`, for a sign `τ`. -/
def poleReflection (τ : ℝ) (d : Fin 3 → ℝ) : Fin 3 → ℝ := ![d 0, τ * d 2, τ * d 1]

/-- The integrand of the front kernel. -/
def frontIntegrand (ν ψ φ : ℝ) (b : (Fin 3 → ℝ) → ℝ) (k : ℝ) (x y : Point)
    (d : Fin 3 → ℝ) : ℂ :=
  wave k (frontPhase ψ φ x y d) *
    (Complex.I * ((b d * frontDensity ν ψ φ d /
      (radialCosine (d 0) (d 1) * radialCosine (d 0) (d 2)) : ℝ) : ℂ))

/-- The principal value of the front kernel at a pole on the hyperplane `g = τ g'`. -/
def principalFront (τ ν ψ φ : ℝ) (b : (Fin 3 → ℝ) → ℝ) (k : ℝ) (x y : Point) : ℂ :=
  ((k ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ d : Fin 3 → ℝ,
    (frontIntegrand ν ψ φ b k x y d + frontIntegrand ν ψ φ b k x y (poleReflection τ d)) / 2

/-- One half of the direct wave for `τ = 1`, or of the reflected wave with its sign for
`τ = -1`, as a superposition of plane waves. -/
def halfOptical (τ ψ φ : ℝ) (b : (Fin 3 → ℝ) → ℝ) (k : ℝ) (x y : Point) : ℂ :=
  ((τ * k ^ 2 / (8 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ p : ℝ × ℝ,
    wave k (frontPhase ψ φ x y ![p.1, p.2, τ * p.2]) *
      ((b ![p.1, p.2, τ * p.2] / radialCosine p.1 p.2 : ℝ) : ℂ)

/-- The wedge front at an optical azimuth. The hypotheses are those of the strict front,
except that the azimuths satisfy the optical condition for the difference (`τ = 1`) or for
the sum (`τ = -1`). The opening is not the quotient of `π` by an integer, so the other
condition is not optical. -/
def WedgeFrontPole : Prop :=
  ∀ β ∈ Ioo 0 Real.pi, Real.sin (Real.pi * (Real.pi / β)) ≠ 0 →
    ∀ ψ ∈ Ioo 0 β, ∀ φ ∈ Ioo 0 β, ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
    Real.cos (Real.pi / β * (ψ - τ * φ)) = Real.cos (Real.pi * (Real.pi / β)) →
    ∀ r r' : ℝ, 0 < r → 0 < r' → ∀ x₀ y₀ : Point,
      planePart x₀ = (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) →
      planePart y₀ = (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) →
      ∀ ℓ : ℝ, ℓ = Real.sqrt ((r + r') ^ 2 + (x₀ 2 - y₀ 2) ^ 2) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, WindowCutoff ρ ℓ ε →
        ∀ b : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ b →
          tsupport b ⊆ Metric.ball ![(x₀ 2 - y₀ 2) / ℓ, 0, 0] ε →
          b =ᶠ[𝓝 ![(x₀ 2 - y₀ 2) / ℓ, 0, 0]] 1 →
          ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ᶠ k : ℝ in atTop,
            ∀ W : Point × Point → ℂ, ContDiff ℝ ∞ W →
              tsupport W ⊆ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ →
              ‖testedWave ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) ρ W k -
                ∫ z, (principalFront τ (Real.pi / β) ψ φ b k z.1 z.2 +
                  halfOptical τ ψ φ b k z.1 z.2) * W z‖ ≤ C / k ^ N * ∫ z, ‖W z‖

/-- The two optical conditions exclude each other. -/
theorem not_both_optical {β ψ φ : ℝ} (hβ : 0 < β) (hψ : ψ ∈ Ioo 0 β) (hφ : φ ∈ Ioo 0 β)
    (h1 : Real.cos (Real.pi / β * (ψ - φ)) = Real.cos (Real.pi * (Real.pi / β)))
    (h2 : Real.cos (Real.pi / β * (ψ + φ)) = Real.cos (Real.pi * (Real.pi / β))) : False := by
  have hp := Real.pi_pos
  have hpos : ∀ s ∈ Ioo 0 β, 0 < Real.sin (Real.pi / β * s) := by
    intro s hs
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos (div_pos hp hβ) hs.1)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hβ]
    exact mul_lt_mul_of_pos_left hs.2 hp
  have h3 := h1.trans h2.symm
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add] at h3
  nlinarith [mul_pos (hpos ψ hψ) (hpos φ hφ)]

end HearingTetrahedra.Wave.RowEvaluation
