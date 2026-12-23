import HearingTetrahedra.LowContactGerm.WallGerm
import HearingTetrahedra.LowContact.Reduction

/-!
# Coefficient formulas with two contacts

The coefficient of the power `3 / 2 - k` of the duration is, up to one positive
factor, a Gaussian moment of the circle mean of the product of the two block
densities in the plane transverse to the diameter; the plane is measured in
units of the diameter of the largest ball.

For two complementary pairs the two densities are explicit, and the formula is
closed. For a singleton the density of the opposite triple of faces is used
only through its poles along the nearest walls, whose numerators are explicit.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open HearingTetrahedra.HeatPairs (wedgeKernel)
open TetraGram CumulativeOrders ContactTypes LowContact Filter
open scoped RealInnerProductSpace Topology Real

/-! ### Two complementary pairs -/

/-- The unsigned angle of the edge lines of the pairs `σ 0, σ 1` and `σ 2, σ 3`. -/
def skewAngle (v : Face → Point) (σ : Equiv.Perm Face) : ℝ :=
  Real.arccos √(skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3)))

/-- The circle mean of the product of the two pair densities, at the radius `w`. -/
def pairMean (v : Face → Point) (σ : Equiv.Perm Face) (w : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
    (bisectorConstant (steps v (σ 0)) (steps v (σ 1)) -
        wedgeKernel (reciprocalOpening (steps v (σ 0)) (steps v (σ 1))) (w * Real.cos θ)) *
      (bisectorConstant (steps v (σ 2)) (steps v (σ 3)) -
        wedgeKernel (reciprocalOpening (steps v (σ 2)) (steps v (σ 3)))
          (w * Real.cos (θ - skewAngle v σ)))

/-- **Coefficient formula for two complementary pairs.** The even coefficients are the Gaussian
moments of the circle mean of the two explicit pair profiles. -/
def PairMeanFormula : Prop :=
  ∀ (v : Face → Point) (c : ℕ → ℝ) (σ : Equiv.Perm Face), AffineIndependent ℝ v → ¬ FourOn v →
    Rigidity.CompleteGermReading v c → PairChart v σ →
      MeanGerm (Rigidity.cumulativeRadius v) c (pairMean v σ)

/-! ### A singleton diameter -/

/-- The relabelling which moves the face `σ (i + 1)` to the active position. -/
def wallChart (σ : Equiv.Perm Face) (i : Fin 3) : Equiv.Perm Face := (Equiv.swap 1 i.succ).trans σ

/-- The distance of the wall of the face `σ (i + 1)`, in units of the singleton `σ 0`. -/
def wallDistance (v : Face → Point) (σ : Equiv.Perm Face) (i : Fin 3) : ℝ :=
  singletonWall (steps v (σ 0)) (steps v (σ i.succ))

/-- The weight of the numerator along a wall: the squared length of the active face vector times
the area of the other two, divided by the transverse length of the active face vector. -/
def wallWeight (v : Face → Point) (τ : Equiv.Perm Face) : ℝ :=
  ‖steps v (τ 1)‖ ^ 2 * √(minor (steps v (τ 2)) (steps v (τ 3))) /
    √(minor (steps v (τ 0)) (steps v (τ 1)))

/-- The numerator along the wall of the face `τ 1`, in the coordinate `t` along the wall. It is
the density of the other two faces, with offset and slope from the wall key. -/
def wallNumerator (v : Face → Point) (τ : Equiv.Perm Face) (ε t : ℝ) : ℝ :=
  wallWeight v τ * (bisectorConstant (steps v (τ 2)) (steps v (τ 3)) -
    wedgeKernel (singletonWallKey v τ).nu
      (√(singletonWallKey v τ).offsetSq + ε * √(singletonWallKey v τ).slopeSq * t))

/-- The transverse density of three faces opposite a singleton diameter. The unit normals of the
three walls have the directions `α`. Inside the slab of all three walls the density is analytic.
At the point of tangency of a nearest wall it has the explicit simple pole. -/
structure SingletonDensity (v : Face → Point) (σ : Equiv.Perm Face) (H : ℂ × ℂ → ℂ)
    (α ε : Fin 3 → ℝ) : Prop where
  /-- The coordinate along each wall has one of the two orientations. -/
  sign : ∀ i, ε i = 1 ∨ ε i = -1
  /-- No two walls are parallel. -/
  transverse : ∀ i j, i ≠ j → Real.sin (α i - α j) ≠ 0
  /-- Time reversal makes the density even. -/
  even : ∀ x y : ℝ, H (-(x : ℂ), -(y : ℂ)) = H (x, y)
  /-- The density is analytic strictly between the walls. -/
  analytic : ∀ x y : ℝ, (∀ i, |x * Real.cos (α i) + y * Real.sin (α i)| < wallDistance v σ i) →
    AnalyticAt ℂ H (x, y)
  /-- The density has an explicit simple pole along a nearest wall. -/
  pole : ∀ i, (∀ j, wallDistance v σ i ≤ wallDistance v σ j) → ∃ g : ℂ × ℂ → ℂ,
    AnalyticAt ℂ g ((wallDistance v σ i * Real.cos (α i) : ℝ),
      (wallDistance v σ i * Real.sin (α i) : ℝ)) ∧
    ∀ᶠ z : ℝ × ℝ in 𝓝 (wallDistance v σ i * Real.cos (α i), wallDistance v σ i * Real.sin (α i)),
      z.1 * Real.cos (α i) + z.2 * Real.sin (α i) < wallDistance v σ i →
        H (z.1, z.2) =
          ((wallNumerator v (wallChart σ i) (ε i) (z.2 * Real.cos (α i) - z.1 * Real.sin (α i)) /
            (wallDistance v σ i - (z.1 * Real.cos (α i) + z.2 * Real.sin (α i))) : ℝ) : ℂ) +
          g (z.1, z.2)

/-- The circle mean of a transverse density at the radius `w`. -/
def densityMean (H : ℂ × ℂ → ℂ) (w : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (H (w * Real.cos θ, w * Real.sin θ)).re

/-- **Coefficient formula for a singleton diameter.** The even coefficients are the Gaussian
moments of the circle mean of the density of the opposite triple, which has explicit poles. -/
def SingletonPoleFormula : Prop :=
  ∀ (v : Face → Point) (c : ℕ → ℝ) (σ : Equiv.Perm Face), AffineIndependent ℝ v → ¬ FourOn v →
    Rigidity.CompleteGermReading v c → SingletonChart v σ →
      ∃ (H : ℂ × ℂ → ℂ) (α ε : Fin 3 → ℝ), SingletonDensity v σ H α ε ∧
        MeanGerm (Rigidity.cumulativeRadius v) c (densityMean H)

end HearingTetrahedra.LowContactGerm
