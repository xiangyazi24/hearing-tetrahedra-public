import HearingTetrahedra.Wave.RowEvaluation.EndLink
import HearingTetrahedra.Wave.RowEvaluation.OpticalSectionStatements

/-!
# A flat section at the end of a band, near one closed ray

The section lies on one free flight of a closed ray `y` just before an edge, with the origin on
`y`. Every ray that meets the support of the weight of the section and passes it is close to
`y`, and a ray close to `y` that does not pass the section does not meet the support. These two
properties are all that the reading of the section uses from the family of rays, so they serve
optical ends and tied ends alike.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- The weight of the first two marks in the flat coordinates: the transverse profile times the
increment of the longitudinal step. -/
def SectionProfile.weight (P : SectionProfile) (q : Point × Point) : ℝ :=
  P.profile (P.across q.1) * (P.step (P.along q.2) - P.step (P.along q.1))

/-- **A flat section near a closed ray `y`.** The passing rays with first two marks in the support
of the weight stay within `r₁` of `y` for one period. A ray that does not pass the section and
stays within `r₀` of `y` has no first two marks in the support. The first gap is at most `η`. -/
structure TightSection (X : RaySection v L) (P : SectionProfile) (y : Path) (η r₀ r₁ : ℝ) :
    Prop where
  /-- The passing rays in the support are close to the ray `y`. -/
  near : ∀ y' ∈ X.passing, ∀ s ∈ Icc 0 η, (y' 0, y' s) ∈ tsupport P.weight →
    ∀ t ∈ Icc 0 L, dist (y' t) (y t) ≤ r₁
  /-- The section is passed by all rays close to `y` that meet the support. -/
  full : ∀ y' ∈ X.other, (∀ t ∈ Icc 0 L, dist (y' t) (y t) ≤ r₀) →
    ∀ s ∈ Icc 0 η, (y' 0, y' s) ∉ tsupport P.weight

/-- **The reading of an end section.** For every radius `r₀` there is a radius `t₁` such that the
following holds for all apertures `b` and `b₁` at the base point with support within `t₁`, for
every small radius `r₁` for which both are equal to one within `3 r₁`, and for every flat section
with origin at the base point that is tight about `y` with the radii `r₀` and `r₁`. If the two marks
at the base point, with the apertures `b` and `b₁` times the transverse profile, read the value
`Φ` from the arrived front, then the sum over all marks of the traces of the realizations is the
value `delayReading` of `Φ`, up to rapid decay. -/
def EndLink.ReadsSections {r : ℕ} (D : EndLink r) (v : Fin 4 → Point) (L : ℝ) (y : Path)
    (B : DirichletEigenbasis (tetrahedronInterior v)) : Prop :=
  ∀ r₀ : ℝ, 0 < r₀ → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ b b₁ : Point → ℝ, IsAperture b D.base t₁ →
    IsAperture b₁ D.base t₁ → ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ t₁ →
    (∀ x ∈ Metric.ball D.base (3 * r₁), b x = 1 ∧ b₁ x = 1) →
    ∀ (X : RaySection v L) (P : SectionProfile) (inner outer η₀ : ℝ), 0 < η₀ →
      FlatSection v L η₀ X P → EndProfile P inner outer → P.origin = D.base →
      P.frame 0 = D.frame 0 → TightSection X P y η₀ r₀ r₁ →
      ∀ (η₁ : ℝ) (Φ : ℝ → ℂ), 0 < η₁ → Measurable Φ →
        (∃ (A : ℝ) (m : ℕ), ∀ l, ‖Φ l‖ ≤ A * (1 + l ^ 2) ^ m) →
        D.BaseValue b (fun x => P.profile (P.across x) * b₁ x) P.step η₁ Φ →
        ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ ρ : ℝ → ℝ, WindowCutoff ρ L ε →
          ∀ (m : ℕ) (θ : (Fin (m + 2) → ℝ) → ℝ), Sampling θ ρ η →
            ∀ w : Fin (m + 2) → MarkedPoint (m + 1) → ℝ,
              (∀ j, X.Realizes ε (rotatedLaw θ j) (w j)) →
              RapidDecay fun k => ∑ j, dirichletTrace B (w j) k -
                delayReading (fun T => ((T * ρ T : ℝ) : ℂ)) Φ k

end HearingTetrahedra.Wave.RowEvaluation
