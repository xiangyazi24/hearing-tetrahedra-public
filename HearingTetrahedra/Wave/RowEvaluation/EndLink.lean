import HearingTetrahedra.Wave.RowEvaluation.SectionLink
import HearingTetrahedra.Wave.RowEvaluation.FrontPole

/-!
# A chain whose first front has a pole

At the end of a band of closed rays the front of the active edge has a simple pole on the
hyperplane `d 1 = τ * d 2` of the directions. The front is a principal value together with a
wave over the hyperplane. The later gaps are treated by images. The first of the two marks at
the base point carries the transverse profile of the section, so the closed rays near the chain
are not isolated.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The coordinate across the hyperplane of the pole. The reflection `poleReflection τ` changes
its sign. -/
def poleCoord (τ : ℝ) (d : Dir) : ℝ := d 1 - τ * d 2

/-- The point of the hyperplane of the pole with the coordinates `p`. -/
def polePlane (τ : ℝ) (p : ℝ × ℝ) : Dir := ![p.1, p.2, τ * p.2]

/-- A plane wave with a density that has a simple pole. The numerator `n` is smooth. -/
def poleTerm (τ : ℝ) (ν : Dir → Point) (M : Point × Dir → ℝ) (n : Dir → ℂ) (k : ℝ) (z y : Point)
    (d : Dir) : ℂ := wave k (dirPhase ν M y z d) * (n d / (poleCoord τ d : ℂ))

/-- The principal value of a superposition of plane waves with a simple pole, and a superposition
over the hyperplane of the pole with the density `q`. -/
def poleWave (τ : ℝ) (ν : Dir → Point) (M : Point × Dir → ℝ) (n : Dir → ℂ) (q : ℝ × ℝ → ℂ)
    (k : ℝ) (z y : Point) : ℂ :=
  (∫ d, (poleTerm τ ν M n k z y d + poleTerm τ ν M n k z y (poleReflection τ d)) / 2) +
    ∫ p : ℝ × ℝ, wave k (dirPhase ν M y z (polePlane τ p)) * q p

/-- The kernel of a front with a pole. The first position is the later one. -/
def poleKernel (τ : ℝ) (ν : Dir → Point) (M : Point × Dir → ℝ) (n : Dir → ℂ) (q : ℝ × ℝ → ℂ)
    (l : ℝ) (x : Point × Point) : ℂ := frontConst l * poleWave τ ν M n q l x.2 x.1

/-- The directions near the pole at the distance `t` from its hyperplane: the third coordinate
`d 2` measures the distance in units of `t`. The first two coordinates do not change. -/
def poleChart (τ t : ℝ) (d : Dir) : Dir := ![d 0, d 1, τ * (d 1 - t * d 2)]

/-- The part of the phase that does not depend on the later position, at the distance `t` from the
pole. -/
def poleShift (τ t : ℝ) (M : Point × Dir → ℝ) (p : Point × Dir) : ℝ :=
  M (p.1, poleChart τ t p.2)

/-- The directions in the chart that lie near the direction `a` of the pole. -/
def poleBox (a : Dir) (ρ : ℝ) : Set Dir :=
  {d | |d 0 - a 0| ≤ ρ ∧ |d 1 - a 1| ≤ ρ ∧ |d 2| ≤ 4}

/-- The value that the trace of a chain takes from the function `Φ` of the frequency, when the law
of the total delay enters through `γ`. One factor `1 / (2 π)` comes from the trace, the other one
from the inversion of the transform of the law. -/
def delayReading (γ : ℝ → ℂ) (Φ : ℝ → ℂ) (k : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) ^ 2 * ∫ τ, timeTransform γ τ * Φ (k + τ)

/-- The data of a chain with one front that has a pole and `r + 1` gaps treated by images. -/
structure EndLink (r : ℕ) where
  /-- The modes of the first gap. -/
  first : GapModes
  /-- The delay of the first gap. -/
  firstDelay : ℝ
  /-- The models of the later gaps. -/
  model : Fin (r + 1) → WaveModel
  /-- The placements of the later gaps. -/
  place : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point
  /-- The chosen images. -/
  image : (j : Fin (r + 1)) → (model j).images.Element
  /-- The delays of the later gaps. -/
  delay : Fin (r + 1) → ℝ
  /-- The places of the marks after the first gap; the last one is the base point. -/
  center : Fin (r + 2) → Point
  /-- The base point on the end member of the band, before the first gap. -/
  base : Point
  /-- The frame at the base point: the direction of the rays, the transverse direction of the
  band, and the normal. -/
  frame : OrthonormalBasis (Fin 3) ℝ Point
  /-- The sign of the pole: `1` for the difference and `-1` for the sum of the azimuths. -/
  sign : ℝ
  /-- The directions of the plane waves of the front. -/
  dir : Dir → Point
  /-- The part of the phase that does not depend on the later position. -/
  shift : Point × Dir → ℝ
  /-- The numerator of the density of the front, cutoff included. -/
  numer : Dir → ℂ
  /-- The density on the hyperplane of the pole, cutoff included. -/
  plane : ℝ × ℝ → ℂ
  /-- The product of the chosen images. -/
  turn : Point ≃ᵃⁱ[ℝ] Point

namespace EndLink

variable {r : ℕ} (D : EndLink r)

/-- The front of the first gap. -/
def front : ℝ → Point × Point → ℂ := poleKernel D.sign D.dir D.shift D.numer D.plane

/-- The front after the later gaps. The first position is that of the first mark. -/
def arrived (l : ℝ) (x : Point × Point) : ℂ :=
  poleWave D.sign (pullDir D.turn D.dir) (pullShift D.turn D.dir D.shift) D.numer D.plane l
    x.1 x.2 *
    (pathSign D.model D.image * frontConst l)

/-- The modes of all gaps. The last gap is free. -/
def modes : Fin (r + 3) → GapModes :=
  Fin.cons D.first (Fin.snoc (α := fun _ => GapModes) (fun j => (D.model j).modes (D.place j))
    (WaveModel.free.modes (AffineIsometryEquiv.refl ℝ Point)))

/-- The conditions on the data. The number `L` is the length of the closed rays. -/
structure Fits (L : ℝ) : Prop where
  /-- The modes of the first gap are regular. -/
  regular : D.first.Regular
  /-- The front of the first gap, for one cutoff in time that is one near the delay. -/
  front : ∃ ρ₁ : ℝ → ℝ, ContDiff ℝ ∞ ρ₁ ∧ HasCompactSupport ρ₁ ∧
    (∃ t₁ : ℝ, 0 < t₁ ∧ ∀ s, |s - D.firstDelay| ≤ t₁ → ρ₁ s = 1) ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧
      HasFront D.first (fun s => (ρ₁ s : ℂ)) D.front (D.center 0) D.base δ₁
  /-- The sign is a sign. -/
  sign_eq : D.sign = 1 ∨ D.sign = -1
  /-- The directions are smooth. -/
  dir_smooth : ContDiff ℝ ∞ D.dir
  /-- The rest of the phase is smooth. -/
  shift_smooth : ContDiff ℝ ∞ D.shift
  /-- The outgoing direction depends only on the first two coordinates. -/
  dir_two : ∀ d d' : Dir, d 0 = d' 0 → d 1 = d' 1 → D.dir d = D.dir d'
  /-- The numerator is smooth. -/
  numer_smooth : ContDiff ℝ ∞ D.numer
  /-- The density on the hyperplane is smooth. -/
  plane_smooth : ContDiff ℝ ∞ D.plane
  /-- The densities are supported near one direction `a` on the hyperplane of the pole. Near this
  direction the later gaps are clear at all small distances from the hyperplane. -/
  clear : ∃ (a : Dir) (ρ R : ℝ), 0 < ρ ∧ 0 < R ∧ poleCoord D.sign a = 0 ∧
    tsupport D.numer ⊆ Metric.closedBall a ρ ∧
    tsupport D.plane ⊆ Metric.closedBall (a 0, a 1) ρ ∧
    (∀ d ∈ poleBox a ρ, ∀ᶠ d' in 𝓝 d, ‖D.dir d'‖ = 1) ∧
    ∀ t ∈ Icc 0 ρ, PathClear (poleBox a ρ) R D.base (r + 1) D.model D.place D.image D.delay
      D.center D.dir (poleShift D.sign t D.shift)
  /-- The ray returns to the base point. -/
  returns : D.center (Fin.last (r + 1)) = D.base
  /-- The product of the images. -/
  turn_eq : ∀ z, pathMotion (r + 1) D.model D.place D.image z = D.turn z
  /-- The first delay is positive. -/
  first_pos : 0 < D.firstDelay
  /-- The later delays are positive. -/
  delay_pos : ∀ j, 0 < D.delay j
  /-- The delays add to the length. -/
  total : D.firstDelay + ∑ j, D.delay j = L

/-- **The integral at the base point.** The two marks at the base point have the apertures `c₀`
and `c₁`; the second one contains the transverse profile of the section. With the step function
`f` they read the value `Φ` from the front that has passed the later gaps, up to every power of
the frequency, for all laws of the short delay supported within `η`. -/
def BaseValue (c₀ c₁ : Point → ℝ) (f : ℝ → ℝ) (η : ℝ) (Φ : ℝ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ → ℂ, Continuous κ → (∃ A, 0 ≤ A ∧ TestBound κ A) →
    tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
      ‖baseIntegral (AffineIsometryEquiv.refl ℝ Point) c₀ (fun y => (c₁ y : ℂ)) f D.base (D.frame 0)
        κ k (D.arrived k) - (∫ s : ℝ, (s : ℂ) * κ s) * Φ k‖ ≤ C / k ^ N * ∫ s, ‖κ s‖

/-- **The trace of an end section.** There are apertures of the marks between, in arbitrarily
small balls, and a radius `t` such that the following holds for all apertures of the two marks at
the base point with support within `t` and every step function. If these marks read the value `Φ`
from the arrived front, then the trace of the chain is the value `delayReading` of `Φ`, for all
concentrated laws, up to rapid decay. -/
def Reads (L : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ c : Fin (r + 1) → Point → ℝ,
    (∀ j, IsAperture (c j) (D.center j.castSucc) R) ∧
    (∀ j w, IsAxial (c j) (D.center j.castSucc) w) ∧
    ∃ t : ℝ, 0 < t ∧ ∀ c₀ c₁ : Point → ℝ, ContDiff ℝ ∞ c₀ → ContDiff ℝ ∞ c₁ →
      tsupport c₀ ⊆ Metric.ball D.base t → tsupport c₁ ⊆ Metric.ball D.base t →
      ∀ (r₁ : ℝ) (f : ℝ → ℝ), StepFunction r₁ f → ∀ (η₁ : ℝ) (Φ : ℝ → ℂ), 0 < η₁ →
        Measurable Φ → (∃ (B : ℝ) (m : ℕ), ∀ l, ‖Φ l‖ ≤ B * (1 + l ^ 2) ^ m) →
        D.BaseValue c₀ c₁ f η₁ Φ → ∃ t' : ℝ, 0 < t' ∧ ∀ δ ε η, δ ≤ t' → ε ≤ t' → η ≤ t' →
          ∀ κ ρ g, DelayLaws D.delay L δ ε η κ ρ g → RapidDecay fun k =>
            chainTrace D.modes (fun z => ((linkWeight D.base (D.frame 0)
              (Fin.cons c₀ (Fin.snoc (α := fun _ => Point → ℝ) c c₁)) κ g f z : ℝ) : ℂ)) k -
                delayReading (fun T => ((T * ρ T : ℝ) : ℂ)) Φ k

end EndLink

end HearingTetrahedra.Wave.RowEvaluation
