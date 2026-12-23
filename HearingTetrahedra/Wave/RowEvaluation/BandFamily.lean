import HearingTetrahedra.Wave.RowEvaluation.BandRow

/-!
# The directed families of a band

A band consists of finitely many directed families of closed rays. An optical band has two, which
are the reverses of each other. A band whose rays retrace themselves has one. The parameter of a
family is the transverse arclength.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The directed families of a band of the given width. -/
structure DirectedBand {ι : Type*} (v : Fin 4 → Point) (L width : ℝ) (z : ι → ℝ → Path) :
    Prop where
  /-- The width is positive. -/
  width_pos : 0 < width
  /-- The families are continuous. -/
  continuousOn : ∀ i, ContinuousOn (z i) (Icc 0 width)
  /-- The members are closed rays of length `L`. -/
  rays_mem : ∀ i, ∀ s ∈ Icc 0 width, z i s ∈ rays v L
  /-- The members between the ends follow the image law and are in the interior at times right
  after every time. -/
  member : ∀ i, ∀ s ∈ Ioo 0 width, BandRay v (z i s)
  /-- Around every interior point the time and the parameter are Cartesian coordinates. -/
  straight : ∀ i, ∀ s₀ ∈ Icc 0 width, ∀ t₀ : ℝ, z i s₀ t₀ ∈ tetrahedronInterior v →
    ∃ (n d : Point) (τ δ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
      ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
        z i s t = z i s₀ t₀ + (t - t₀) • d + (s - s₀) • n
  /-- Members that agree up to a time shift have the same direction and parameter, and the shift is
  a multiple of the length. -/
  injective : ∀ i j, ∀ s ∈ Icc 0 width, ∀ s' ∈ Icc 0 width, ∀ θ : ℝ,
    (∀ u, z i s (u + θ) = z j s' u) → i = j ∧ s = s' ∧ ∃ k : ℤ, θ = k * L
  /-- The composite of the motions over a period reverses the orientation. -/
  odd : ∀ i, ∀ s ∈ Ioo 0 width, ∀ (θ : ℝ) (n : ℕ) (τ : ℕ → ℝ) (d : ℕ → Point)
    (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point), Unfolding v (timeShift (z i s) θ) L n τ d M c →
      LinearMap.det ((holonomy M n).linearIsometryEquiv.toLinearEquiv : Point →ₗ[ℝ] Point) = -1

/-- **Close members have close parameters.** -/
def SeparatedParameters {ι : Type*} (L width : ℝ) (z : ι → ℝ → Path) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ i j, ∀ s ∈ Icc 0 width, ∀ s' ∈ Icc 0 width, ∀ φ φ' : ℝ,
    (∀ t ∈ Icc 0 L, dist (z i s (φ + t)) (z j s' (φ' + t)) ≤ δ) →
      i = j ∧ |s - s'| ≤ ρ ∧ ∃ k : ℤ, |φ - φ' - k * L| ≤ ρ

/-- **One size for the Cartesian coordinates.** At points of the band with a given distance from
the faces the Cartesian coordinates hold in windows of one size. -/
def UniformStraight {ι : Type*} (v : Fin 4 → Point) (width : ℝ) (z : ι → ℝ → Path) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ∀ s ∈ Icc 0 width, ∀ φ : ℝ,
    (∀ k, d ≤ bary v k (z i s φ)) → ∃ n c : Point, ‖n‖ = 1 ∧ ‖c‖ = 1 ∧ ⟪n, c⟫ = 0 ∧
      ∀ s' ∈ Icc 0 width, |s' - s| ≤ ρ → ∀ t : ℝ, |t| ≤ ρ →
        z i s' (φ + t) = z i s φ + t • c + (s' - s) • n

end HearingTetrahedra.Wave.RowEvaluation
