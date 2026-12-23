import HearingTetrahedra.Wave.PeriodicTrace.WaveModels
import HearingTetrahedra.Wave.RowEvaluation.UniformNonstationary

/-!
# The kernel of the wedge wave group near a strict diffracted front

Near a pair of points whose geodesic through the edge arrives strictly after every direct and
reflected ray, the half-wave kernel of a wedge, tested in time with the phase `exp (i k t)`, is
a superposition of products of an outgoing and an incoming plane wave with the same component
along the edge. The angular density is the signed difference of the regular wedge function at
the difference and at the sum of the two azimuths.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The regular angular function of a wedge with parameter `ν = π / β`. -/
def angularKernel (ν s : ℝ) : ℝ :=
  -ν * Real.sin (Real.pi * ν) / (2 * Real.pi) / (Real.cos (ν * s) - Real.cos (Real.pi * ν))

/-- The radial component of a unit vector with component `η` along the edge and component
`g` in the third direction. -/
def radialCosine (η g : ℝ) : ℝ := Real.sqrt (1 - η ^ 2 - g ^ 2)

/-- The azimuth of a unit vector near the azimuth `ψ`. -/
def rayAzimuth (ψ η g : ℝ) : ℝ := ψ + Real.arctan (g / radialCosine η g)

/-- The component of a point in the direction of azimuth `ψ`. -/
def radialPart (ψ : ℝ) (x : Point) : ℝ := x 0 * Real.cos ψ + x 1 * Real.sin ψ

/-- The component of a point in the direction of azimuth `ψ + π / 2`. -/
def angularPart (ψ : ℝ) (x : Point) : ℝ := -x 0 * Real.sin ψ + x 1 * Real.cos ψ

/-- The phase of the product of an outgoing plane wave at `x` and an incoming plane wave at
`y`. The coordinates of `d` are the common component along the edge and the components of
the two rays in the angular directions at the azimuths `ψ` and `φ`. -/
def frontPhase (ψ φ : ℝ) (x y : Point) (d : Fin 3 → ℝ) : ℝ :=
  radialCosine (d 0) (d 1) * radialPart ψ x + d 1 * angularPart ψ x + d 0 * x 2 +
    (radialCosine (d 0) (d 2) * radialPart φ y + d 2 * angularPart φ y - d 0 * y 2)

/-- The signed Dirichlet density of the two azimuths. -/
def frontDensity (ν ψ φ : ℝ) (d : Fin 3 → ℝ) : ℝ :=
  angularKernel ν (rayAzimuth ψ (d 0) (d 1) - rayAzimuth φ (d 0) (d 2)) -
    angularKernel ν (rayAzimuth ψ (d 0) (d 1) + rayAzimuth φ (d 0) (d 2))

/-- The front kernel with a cutoff `b` in the directions. -/
def frontKernel (ν ψ φ : ℝ) (b : (Fin 3 → ℝ) → ℝ) (k : ℝ) (x y : Point) : ℂ :=
  ((k ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ d : Fin 3 → ℝ, wave k (frontPhase ψ φ x y d) *
    (Complex.I * ((b d * frontDensity ν ψ φ d /
      (radialCosine (d 0) (d 1) * radialCosine (d 0) (d 2)) : ℝ) : ℂ))

/-- The half-wave kernel of a mode family, tested in time with `ρ t * exp (i k t)` and in
the two positions with a joint weight. The first position is the later one. -/
def testedWave (F : GapModes) (ρ : ℝ → ℝ) (W : Point × Point → ℂ) (k : ℝ) : ℂ :=
  ∫ a, (∫ t : ℝ, (ρ t : ℂ) * Complex.exp (Complex.I * (((k - F.frequency a) * t : ℝ) : ℂ))) *
    (∫ z : Point × Point, F.mode a z.1 * conj (F.mode a z.2) * W z) ∂F.measure

/-- The strict wedge front. Let `x₀` and `y₀` have interior azimuths `ψ` and `φ` that are
not optical, and let `ℓ` be their distance through the edge. For time cutoffs near `ℓ` and
direction cutoffs near the ray through the edge, the tested half-wave kernel of the wedge
modes equals the front kernel up to every power of the frequency, uniformly for joint
weights supported near `(x₀, y₀)`. -/
def WedgeFrontKernel : Prop :=
  ∀ β ∈ Ioo 0 Real.pi, ∀ ψ ∈ Ioo 0 β, ∀ φ ∈ Ioo 0 β,
    Real.cos (Real.pi / β * (ψ - φ)) ≠ Real.cos (Real.pi * (Real.pi / β)) →
    Real.cos (Real.pi / β * (ψ + φ)) ≠ Real.cos (Real.pi * (Real.pi / β)) →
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
                ∫ z, frontKernel (Real.pi / β) ψ φ b k z.1 z.2 * W z‖ ≤
                  C / k ^ N * ∫ z, ‖W z‖

end HearingTetrahedra.Wave.RowEvaluation
