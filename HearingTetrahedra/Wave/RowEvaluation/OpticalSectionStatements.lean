import HearingTetrahedra.Wave.RowEvaluation.BandPieceStatement
import HearingTetrahedra.Wave.RowEvaluation.OpticalLinkStatements
import HearingTetrahedra.Wave.ImageEvaluation.SectionCover

/-!
# The sections of a glide band

A band of parallel closed rays is divided into end sections and a remainder. An end section is
one free flight with a longitudinal step and a transverse profile that is even about the end
member and equal to one near it. The selected weight minus the end sections is, up to rapid
decay, a finite family of chains of images whose unfolded weights have a constant average in
each direction. The same form serves a band that also has a section in its interior: each
section carries the transverse mass that it takes from the band.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The flat coordinates of a section and its two profiles. -/
structure SectionProfile where
  /-- The point of the member at transverse coordinate zero. -/
  origin : Point
  /-- The first vector is the direction of the rays, the second the transverse direction. -/
  frame : OrthonormalBasis (Fin 3) ℝ Point
  /-- The longitudinal step. -/
  step : ℝ → ℝ
  /-- The transverse profile. -/
  profile : ℝ → ℝ

/-- The longitudinal coordinate. -/
def SectionProfile.along (P : SectionProfile) (x : Point) : ℝ := ⟪x - P.origin, P.frame 0⟫

/-- The transverse coordinate. -/
def SectionProfile.across (P : SectionProfile) (x : Point) : ℝ := ⟪x - P.origin, P.frame 1⟫

/-- A section of one free flight: the rays that pass it run straight along the first vector of the
frame during the first gap, and near their first two marks the base weight is the transverse
profile times the increment of the longitudinal step. -/
structure FlatSection (v : Fin 4 → Point) (L η : ℝ) (X : RaySection v L) (P : SectionProfile) :
    Prop where
  /-- The longitudinal step is smooth. -/
  smooth_step : ContDiff ℝ ∞ P.step
  /-- The step goes from zero to one inside a bounded interval. -/
  step_ends : ∃ ℓ : ℝ, 0 < ℓ ∧ (∀ s ≤ -ℓ, P.step s = 0) ∧ ∀ s, ℓ ≤ s → P.step s = 1
  /-- The transverse profile is smooth. -/
  smooth_profile : ContDiff ℝ ∞ P.profile
  /-- The transverse profile has compact support. -/
  compact_profile : HasCompactSupport P.profile
  /-- The first gap of a passing ray is one straight flight in the interior. -/
  flight : ∀ y ∈ X.passing, ∀ s ∈ Icc 0 η,
    y s ∈ tetrahedronInterior v ∧ y s = y 0 + s • P.frame 0
  /-- The base weight near the first two marks of a passing ray. -/
  germ : ∀ y ∈ X.passing, ∀ s ∈ Icc 0 η, X.base =ᶠ[𝓝 (y 0, y s)] fun q =>
    P.profile (P.across q.1) * (P.step (P.along q.2) - P.step (P.along q.1))
  /-- Windows separate the passing rays from the others. -/
  separates : ∃ (r : ℕ) (V : Fin r → Set ℝ), (∀ i, IsOpen (V i) ∧ (V i).Nonempty) ∧
    X.Separates V η

/-- An end section at an active edge: the transverse profile is even about the end member and is
equal to one near it. The band lies on the side of positive transverse coordinate. -/
structure EndProfile (P : SectionProfile) (inner outer : ℝ) : Prop where
  /-- The inner plateau has positive length. -/
  inner_pos : 0 < inner
  /-- The plateau ends before the support. -/
  inner_lt : inner < outer
  /-- The profile is even. -/
  even : Function.Even P.profile
  /-- The profile is one near the end. -/
  one : ∀ t, |t| ≤ inner → P.profile t = 1
  /-- The profile vanishes away from the end. -/
  zero : ∀ t, outer ≤ |t| → P.profile t = 0

/-- The transverse mass that an end section takes from the band. -/
def endMass (P : SectionProfile) : ℝ := ∫ t in Ioi 0, P.profile t

/-- **The remainder of a band.** The sections are given, each with a directed family of the band,
indexed by the finite type `κ`, and a transverse mass. In each family there is one glide. The glide
reverses the orientation, so the chains of images enter with the sign `-1`. For every selected
weight, the weight minus the realizations of the sections at all marks has, up to rapid decay, the
trace of one family of chains of images for each directed family. The unfolded weights of one
family have the average `L (width - mass of the sections of this direction)`. An optical band has
two directed families, a retraced band has one. -/
def BandRemainder (v : Fin 4 → Point) (L : ℝ)
    (B : DirichletEigenbasis (tetrahedronInterior v)) (K : Set Path) (η ε : ℝ) {ι : Type*}
    [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ] (X : ι → RaySection v L) (direction : ι → κ)
    (mass : ι → ℝ) (width : ℝ) : Prop :=
  ∃ (G : κ → Point ≃ᵃⁱ[ℝ] Point) (E : κ → OrthonormalBasis (Fin 3) ℝ Point)
    (p : κ → Point), (∀ d, IsGlide (G d) (E d) (p d) L) ∧
    ∀ (m : ℕ) (θ : (Fin (m + 2) → ℝ) → ℝ) (ρ : ℝ → ℝ), Sampling θ ρ η →
      WindowCutoff ρ L ε →
      ∀ A : MarkedPoint (m + 1) → ℝ, Selects v L K θ A →
        ∀ w : ι → Fin (m + 2) → MarkedPoint (m + 1) → ℝ,
          (∀ α j, (X α).Realizes ε (rotatedLaw θ j) (w α j)) →
          ∃ (n : κ → ℕ) (N : κ → ℕ)
            (M : ∀ d, Fin (N d) → Fin (n d + 1) → Point ≃ᵃⁱ[ℝ] Point)
            (u : ∀ d, Fin (N d) → MarkedPoint (n d) → ℂ)
            (Θ : ∀ d, (Fin (n d + 1) → ℝ) → ℝ) (ρ' : κ → ℝ → ℝ),
            (∀ d, BandLaw (Θ d) (ρ' d) L) ∧
            (∀ d, BandWeights (M d) (u d) (G d) (E d) (p d) L (Θ d)
              ((L * (width - ∑ α ∈ Finset.univ.filter (fun α => direction α = d), mass α) : ℝ)
                : ℂ)) ∧
            RapidDecay fun k =>
              dirichletTrace B (fun z => A z * θ z.2 - ∑ α, ∑ j, w α j (rotate j z)) k +
                ∑ d, ∑ i, freeChain (M d i) (u d i) k

/-- **A straight band.** Near every parameter the rays of the family are parallel translates, in
some time window, in the interior: the parameter is the arclength across the rays. The window and
the transverse direction depend on the parameter, since different parts of the band may need
different flights. The number `width` is the total transverse arclength. -/
structure StraightBand (v : Fin 4 → Point) (x : ℝ → Path) (width : ℝ) : Prop where
  /-- The width is positive. -/
  width_pos : 0 < width
  /-- The local straight families. -/
  straight : ∀ s₀ ∈ Icc 0 width, ∃ (n : Point) (t₀ τ δ : ℝ), ‖n‖ = 1 ∧ 0 < τ ∧ 0 < δ ∧
    ⟪n, x s₀ (t₀ + τ) - x s₀ t₀⟫ = 0 ∧
    ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ → ∀ t ∈ Icc t₀ (t₀ + τ),
      x s t = x s₀ t + (s - s₀) • n ∧ x s t ∈ tetrahedronInterior v

end HearingTetrahedra.Wave.RowEvaluation
