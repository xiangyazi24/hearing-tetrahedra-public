import HearingTetrahedra.Wave.RowEvaluation.LinkAperture
import HearingTetrahedra.Wave.RowEvaluation.LinkLeadingTerm
import HearingTetrahedra.Wave.RowEvaluation.RetracedTrace

/-!
# The geometric data of an isolated closed ray

A closed ray passes one gap with a front, then finitely many gaps treated by images, and returns
to its base point. The front is a superposition of plane waves with a smooth density. The chart
of the directions need not be linear. The data determine an integral over the closed directions,
which is compared with a prescribed function of the frequency.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The data of a closed ray with one front and `r + 1` gaps treated by images. -/
structure SectionLink (r : ℕ) where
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
  /-- The base point, before the first gap. -/
  base : Point
  /-- The frame at the base point. Its first vector is the direction of the step function. -/
  frame : OrthonormalBasis (Fin 3) ℝ Point
  /-- The directions of the plane waves of the front. -/
  dir : Dir → Point
  /-- The part of the phase that does not depend on the later position. -/
  shift : Point × Dir → ℝ
  /-- The density of the front, cutoff included. -/
  density : Dir → ℂ
  /-- The product of the chosen images. -/
  turn : Point ≃ᵃⁱ[ℝ] Point
  /-- The chart of the directions: transverse frequency and parameter of the closed directions. -/
  chart : Plane × ℝ → Dir
  /-- The density of the chart. -/
  jacobian : Plane × ℝ → ℂ
  /-- The length of the closed path in the chart. -/
  length : Plane × ℝ → ℝ
  /-- The longitudinal difference in the chart. -/
  slope : Plane × ℝ → ℝ
  /-- The radius of the chart. -/
  radius : ℝ

namespace SectionLink

variable {r : ℕ} (D : SectionLink r)

/-- The product of the leading amplitudes over the closed directions, with a cutoff `β`. -/
def amplitude (β : ℝ → ℂ) (u : ℝ) : ℂ :=
  β u * (D.jacobian (0, u) * D.density (D.chart (0, u))) *
    ((⟪pullDir D.turn D.dir (D.chart (0, u)), D.frame 0⟫ : ℝ) : ℂ)

/-- The integral over the closed directions. The law of the total delay enters through `γ`. -/
def sectionIntegral (β γ : ℝ → ℂ) (k : ℝ) : ℂ :=
  pathSign D.model D.image * (1 / (2 * Real.pi) * ∫ u : ℝ, wave k (D.length (0, u)) *
    (γ (D.length (0, u)) * D.amplitude β u))

/-- The conditions on the data. The number `L` is the length of the closed ray, and `target χ k`
is the prescribed value of the integral over the closed directions. -/
structure Fits (L : ℝ) (target : (ℝ → ℝ) → ℝ → ℂ) : Prop where
  /-- The modes of the first gap are regular. -/
  regular : D.first.Regular
  /-- The front of the first gap, for one cutoff in time that is one near the delay. -/
  front : ∃ ρ₁ : ℝ → ℝ, ContDiff ℝ ∞ ρ₁ ∧ HasCompactSupport ρ₁ ∧
    (∃ t₁ : ℝ, 0 < t₁ ∧ ∀ s, |s - D.firstDelay| ≤ t₁ → ρ₁ s = 1) ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧
      HasFront D.first (fun s => (ρ₁ s : ℂ)) (edgeKernel D.dir D.shift D.density) (D.center 0)
        D.base δ₁
  /-- The later gaps are clear for the directions of the density. -/
  clear : ∃ R : ℝ, 0 < R ∧ PathClear (tsupport D.density) R D.base (r + 1) D.model D.place D.image
    D.delay D.center D.dir D.shift
  /-- The directions are smooth. -/
  dir_smooth : ContDiff ℝ ∞ D.dir
  /-- The rest of the phase is smooth. -/
  shift_smooth : ContDiff ℝ ∞ D.shift
  /-- The directions are unit vectors near the support of the density. -/
  unit : ∀ d₀ ∈ tsupport D.density, ∀ᶠ d in 𝓝 d₀, ‖D.dir d‖ = 1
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
  /-- The chart of the directions. -/
  chart_data : SectionData D.frame D.base (pullDir D.turn D.dir) (pullShift D.turn D.dir D.shift)
    D.density D.chart D.jacobian D.length D.slope D.radius
  /-- The integral over the closed directions. -/
  limit : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β → tsupport β ⊆ Metric.ball 0 δ₀ →
    β =ᶠ[𝓝 0] 1 → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ρ =ᶠ[𝓝 L] 1 → ∀ γ : ℝ → ℂ,
      (∀ T, γ T = ((T * ρ T : ℝ) : ℂ)) → ∀ χ : ℝ → ℝ, CircleCutoff χ δ₀ →
        RapidDecay fun k => D.sectionIntegral β γ k - target χ k

/-- The places of all marks: the first and the last mark lie at the base point. -/
def markCenter : Fin (r + 3) → Point := Fin.cons D.base D.center

/-- The modes of all gaps. The last gap is free. -/
def modes : Fin (r + 3) → GapModes :=
  Fin.cons D.first (Fin.snoc (α := fun _ => GapModes) (fun j => (D.model j).modes (D.place j))
    (WaveModel.free.modes (AffineIsometryEquiv.refl ℝ Point)))

end SectionLink

/-- The delays of all gaps at the centre: the first delay, the later delays and a short delay. -/
def linkDelay {r : ℕ} (a₀ : ℝ) (a : Fin (r + 1) → ℝ) : Fin (r + 3) → ℝ :=
  Fin.cons a₀ (Fin.snoc (α := fun _ => ℝ) a 0)

/-- The weight of a chain with base point `p`, direction `d`, apertures `c`, laws `κ` of the later
delays, joint law `g` of the short and the total delay and step function `f`. -/
def linkWeight {r : ℕ} (p d : Point) (c : Fin (r + 3) → Point → ℝ) (κ : Fin (r + 1) → ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (z : MarkedPoint (r + 2)) : ℝ :=
  g (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) * (∏ j, κ j (z.2 j.castSucc.succ)) *
    (f ⟪z.1 0 - p, d⟫ - f ⟪z.1 (Fin.last (r + 2)) - p, d⟫) * ∏ j, c j (z.1 j)

/-- **The statement for one closed ray.** There are apertures in arbitrarily small balls about the
places of the marks such that, for every narrow step function and all concentrated laws, the
quantity `T c κ g f` is the target up to rapid decay. The apertures are axial. -/
def LinkRead {r : ℕ} (x : Fin (r + 3) → Point) (d : Point) (a : Fin (r + 1) → ℝ) (L : ℝ)
    (T : (Fin (r + 3) → Point → ℝ) → (Fin (r + 1) → ℝ → ℝ) → (ℝ × ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℂ)
    (target : (ℝ → ℝ) → ℝ → ℂ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, 0 < R → R ≤ R₀ →
    ∃ c : Fin (r + 3) → Point → ℝ, (∀ j, IsAperture (c j) (x j) R) ∧
      (∀ j, j = 0 → IsAxial (c j) (x j) d) ∧ (∀ j, j ≠ 0 → ∀ w, IsAxial (c j) (x j) w) ∧
        ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r₁, 0 < r₁ → r₁ < r₀ → ∀ f, StepFunction r₁ f →
          ∃ t : ℝ, 0 < t ∧ ∀ δ ε η, δ ≤ t → ε ≤ t → η ≤ t → ∀ κ ρ g,
            DelayLaws a L δ ε η κ ρ g → ∀ χ, CircleCutoff χ δ₀ →
              RapidDecay fun k => T c κ g f k - target χ k

end HearingTetrahedra.Wave.RowEvaluation
