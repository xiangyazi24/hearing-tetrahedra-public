import HearingTetrahedra.Wave.PoleMoment.PoleSuperposition
import HearingTetrahedra.Wave.RowEvaluation.PoleFlux

/-!
# A chart of the directions at the end of a glide band

At the end of a band of parallel closed rays the hyperplane of the pole contains all closed
directions. The coordinate of the transverse frequency across the band vanishes exactly on this
hyperplane. In the chart the first part of the front is a principal value in this coordinate,
and the second part is an integral over the hyperplane.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The unit vector of the transverse plane across the band. -/
def crossUnit : Plane := EuclideanSpace.single 0 1

/-- The vector is a unit vector. -/
theorem norm_crossUnit : ‖crossUnit‖ = 1 := by simp [crossUnit]

/-- The component across the band is the first coordinate. -/
theorem inner_crossUnit (w : Plane) : ⟪w, crossUnit⟫ = w 0 := by
  simp [crossUnit, EuclideanSpace.inner_single_right]

/-- The points of the chart on the hyperplane of the pole. The first number is the transverse
frequency along the normal of the band, and the second one is the circle coordinate. -/
def planeSlice : ℝ × ℝ →L[ℝ] Plane × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1 : Plane)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The coordinates of a point of the slice. -/
theorem planeSlice_apply (y : ℝ × ℝ) :
    planeSlice y = (y.1 • (EuclideanSpace.single 1 1 : Plane), y.2) := rfl

/-- The closed directions lie in the slice. -/
theorem planeSlice_zero (u : ℝ) : planeSlice (0, u) = (0, u) := by simp [planeSlice_apply]

/-- The reflection of the chart across the hyperplane of the pole. -/
def crossFlip (x : Plane × ℝ) : Plane × ℝ := (stretch crossUnit (-1) x.1, x.2)

/-- The odd part of a function divided by the coordinate across the hyperplane of the pole. -/
def crossQuotient (F : Plane × ℝ → ℂ) (x : Plane × ℝ) : ℂ :=
  (F x - F (crossFlip x)) / (2 * ((x.1 0 : ℝ) : ℂ))

/-- **A chart at the end of a glide band.** The front has the outgoing directions `ν`, and the rest
of its phase is `⟪ξ d, z⟫ + m d`. The numerator `n` and the density `q` on the hyperplane become the
densities `H` and `K` in the chart `χ`. At equal positions in the frame `o` at `p₀` the phase is
`⟪y, w⟫ + t ζ + Ψ`. The number `Ψ` is the length of the closed path. The isometries `S` and `S'` fix
the direction `o 0` of the rays: `S` reverses the direction across the band and `S'` the normal. -/
structure PoleEndChart (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) (ν ξ : Dir → Point)
    (m : Dir → ℝ) (τ : ℝ) (n : Dir → ℂ) (q : ℝ × ℝ → ℂ) (S S' : Point ≃ₗᵢ[ℝ] Point)
    (χ : Plane × ℝ → Dir) (H : Plane × ℝ → ℂ) (K : ℝ × ℝ → ℂ) (Ψ ζ : Plane × ℝ → ℝ) (ε : ℝ) :
    Prop where
  /-- The outgoing directions are smooth. -/
  outgoing : ContDiff ℝ ∞ ν
  /-- The opposite incoming directions are smooth. -/
  incoming : ContDiff ℝ ∞ ξ
  /-- The part of the phase without a position is smooth. -/
  shift : ContDiff ℝ ∞ m
  /-- The chart is smooth. -/
  chart : ContDiff ℝ ∞ χ
  /-- The first isometry fixes the direction of the rays. -/
  first_fix : S (o 0) = o 0
  /-- The second isometry fixes the direction of the rays. -/
  second_fix : S' (o 0) = o 0
  /-- The section with the simple pole. -/
  pole : PoleSection crossUnit S S' Ψ ζ (fun x => ξ (χ x)) H ε
  /-- The section on the hyperplane of the pole. -/
  plane : SectionPhase (fun y => Ψ (planeSlice y)) (fun y => ζ (planeSlice y))
    (fun y => ξ (χ (planeSlice y))) K
  /-- The directions are unit vectors near the centre of the hyperplane. -/
  unit_near : ∀ y, ‖y‖ < ε → ‖ξ (χ (planeSlice y))‖ = 1
  /-- The longitudinal difference vanishes at the closed directions near the centre. -/
  slope_near : ∀ u, |u| < ε → ζ (0, u) = 0
  /-- The phase at equal positions, where the numerator does not vanish. -/
  phase : ∀ x, H x ≠ 0 → ∀ y t, ⟪ν (χ x) + ξ (χ x), framePoint o p₀ (y, t)⟫ + m (χ x) =
    ⟪y, x.1⟫ + t * ζ x + Ψ x
  /-- The phase at equal positions on the hyperplane, where the density does not vanish. -/
  plane_phase : ∀ x, K x ≠ 0 → ∀ y t, ⟪ν (χ (planeSlice x)) + ξ (χ (planeSlice x)),
    framePoint o p₀ (y, t)⟫ + m (χ (planeSlice x)) =
      ⟪y, (planeSlice x).1⟫ + t * ζ (planeSlice x) + Ψ (planeSlice x)
  /-- Change of variables in the principal value. -/
  change : ∀ F : Dir → ℂ, Continuous F →
    ∫ d, (n d * F d - n (poleReflection τ d) * F (poleReflection τ d)) /
      (2 * (poleCoord τ d : ℂ)) = ∫ x, crossQuotient (fun x => H x * F (χ x)) x
  /-- Change of variables on the hyperplane. -/
  plane_change : ∀ F : Dir → ℂ, Continuous F →
    ∫ p, q p * F (polePlane τ p) = ∫ y, K y * F (χ (planeSlice y))

/-- **The value at the end of a glide band.** The derivative of the numerator across the hyperplane
of the pole gives the row without the glide term. The density on the hyperplane enters with the
integral `A` of the transverse profile. -/
def poleEndValue (o : OrthonormalBasis (Fin 3) ℝ Point) (ξ : Dir → Point) (χ : Plane × ℝ → Dir)
    (H : Plane × ℝ → ℂ) (K : ℝ × ℝ → ℂ) (Ψ : Plane × ℝ → ℝ) (A : ℝ) (k : ℝ) : ℂ :=
  -(((2 * Real.pi / k : ℝ) : ℂ) * (((2 * Real.pi / k : ℝ) : ℂ) *
      (∫ u : ℝ, wave k (Ψ (0, u)) * (crossDeriv crossUnit H (0, u) *
        ((⟪ξ (χ (0, u)), o 0⟫ : ℝ) : ℂ))) +
    (A : ℂ) * ∫ u : ℝ, wave k (Ψ (0, u)) * (K (0, u) * ((⟪ξ (χ (0, u)), o 0⟫ : ℝ) : ℂ))))

end HearingTetrahedra.Wave.RowEvaluation
