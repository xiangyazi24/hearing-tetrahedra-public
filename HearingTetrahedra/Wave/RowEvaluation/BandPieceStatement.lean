import HearingTetrahedra.Wave.PeriodicTrace.Carriers
import HearingTetrahedra.Wave.ImageEvaluation.FreeChain

/-!
# The data of a glide band

A band of parallel closed rays is unfolded by a glide: a translation along the rays composed with
the reflection in the plane that contains the band. The weights of the marks are arbitrary. Only the
average of their sum over the translations in the plane of the band and over the reflections of the
transverse and the normal coordinate enters.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ}

/-- The product of the motions of the gaps before the mark `j`. It takes the mark to its place on
the unfolded ray. -/
def unfoldMotion (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (j : Fin (m + 1)) :
    Point ≃ᵃⁱ[ℝ] Point :=
  Fin.induction (motive := fun _ => Point ≃ᵃⁱ[ℝ] Point) (AffineIsometryEquiv.refl ℝ Point)
    (fun i U => (M i.castSucc).trans U) j

/-- The product of the motions of all gaps. -/
def closingMotion (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) : Point ≃ᵃⁱ[ℝ] Point :=
  (M (Fin.last m)).trans (unfoldMotion M (Fin.last m))

/-- A weight of the marks as a function of the unfolded places of the marks. -/
def unfoldWeight (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (w : MarkedPoint m → ℂ)
    (z : MarkedPoint m) : ℂ := w (fun j => (unfoldMotion M j).symm (z.1 j), z.2)

/-- The motion `G` is a glide of length `L` along the first vector of the frame `E`. The plane of
the band contains `p` and the first two vectors of the frame. -/
structure IsGlide (G : Point ≃ᵃⁱ[ℝ] Point) (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point)
    (L : ℝ) : Prop where
  /-- The point `p` moves along the rays. -/
  base : G p = p + L • E 0
  /-- The direction of the rays is fixed. -/
  along : G.linearIsometryEquiv (E 0) = E 0
  /-- The transverse direction in the plane is fixed. -/
  across : G.linearIsometryEquiv (E 1) = E 1
  /-- The normal of the plane is reversed. -/
  normal : G.linearIsometryEquiv (E 2) = -E 2

/-- The translation in the plane of the band. -/
def bandShift (E : OrthonormalBasis (Fin 3) ℝ Point) (v : ℝ × ℝ) : Point :=
  v.1 • E 0 + v.2 • E 1

/-- The reflection of the coordinate `i` in the frame `E` with origin `p`. For `i = 1` this is the
reflection of the transverse coordinate, for `i = 2` the reflection in the plane of the band. -/
def bandMirror (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (i : Fin 3) (x : Point) : Point :=
  x - (2 * ⟪x - p, E i⟫) • E i

/-- The average of a weight with its reflection in the coordinate `i`. -/
def mirrorAverage (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (i : Fin 3)
    (W : MarkedPoint m → ℂ) (z : MarkedPoint m) : ℂ :=
  (1 / 2 : ℂ) * (W z + W (fun j => bandMirror E p i (z.1 j), z.2))

/-- The average of a weight over the reflections of the transverse and the normal coordinate and
over the translations in the plane of the band. These motions commute with the glide. -/
def bandAverage (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (W : MarkedPoint m → ℂ)
    (z : MarkedPoint m) : ℂ :=
  ∫ v : ℝ × ℝ, mirrorAverage E p 1 (mirrorAverage E p 2 W) (fun j => z.1 j + bandShift E v, z.2)

/-- The law of the delays and the window of the total delay. -/
structure BandLaw (Θ : (Fin (m + 1) → ℝ) → ℝ) (ρ : ℝ → ℝ) (L : ℝ) : Prop where
  /-- Smoothness of the law. -/
  smooth : ContDiff ℝ ∞ Θ
  /-- Compact support of the law. -/
  compact : HasCompactSupport Θ
  /-- The total delay is positive. -/
  positive : ∀ t ∈ tsupport Θ, 0 < ∑ j, t j
  /-- Smoothness of the window. -/
  window_smooth : ContDiff ℝ ∞ ρ
  /-- Compact support of the window. -/
  window_compact : HasCompactSupport ρ
  /-- The window lies in the positive total delays. -/
  window_positive : tsupport ρ ⊆ Ioi 0
  /-- The window is one near the length of the rays. -/
  window_one : ρ =ᶠ[𝓝 L] 1
  /-- The window is the law of the total delay. -/
  law : ∀ F : ℝ → ℂ, Continuous F → ∫ t, (Θ t : ℂ) * F (∑ j, t j) = ∫ T, (ρ T : ℂ) * F T

/-- **The weights of a band.** Finitely many chains of images with the same product of motions, one
glide. The sum of their weights in the unfolded places has the average `c Θ` near the straight
tuples that start at `p` and have total delay `L`. -/
structure BandWeights {ι : Type*} [Fintype ι] (M : ι → Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    (w : ι → MarkedPoint m → ℂ) (G : Point ≃ᵃⁱ[ℝ] Point) (E : OrthonormalBasis (Fin 3) ℝ Point)
    (p : Point) (L : ℝ) (Θ : (Fin (m + 1) → ℝ) → ℝ) (c : ℂ) : Prop where
  /-- The weights are smooth with compact support. -/
  test : ∀ i, JointTest (w i)
  /-- The total delay is positive. -/
  positive : ∀ i, ∀ z ∈ tsupport (w i), 0 < ∑ j, z.2 j
  /-- The chains close with the same motion. -/
  closing : ∀ i, closingMotion (M i) = G
  /-- This motion is a glide. -/
  glide : IsGlide G E p L
  /-- The average of the unfolded weights near the straight tuples. -/
  average : ∀ z : MarkedPoint m, (∀ j, z.1 j = p + markTime z.2 j • E 0) → ∑ j, z.2 j = L →
    bandAverage E p (fun z => ∑ i, unfoldWeight (M i) (w i) z) =ᶠ[𝓝 z] fun z => c * Θ z.2

end HearingTetrahedra.Wave.RowEvaluation
