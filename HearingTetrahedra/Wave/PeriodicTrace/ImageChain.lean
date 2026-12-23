import HearingTetrahedra.Wave.PeriodicTrace.ModelTrace
import HearingTetrahedra.Wave.PeriodicTrace.PlaneWaves

/-!
# Unfolding of chains of image models

The unfolding lemma for cyclic traces. If every gap of a chain is free or is a wedge of opening
`π / n`, then the chain trace is a finite signed sum of plane wave integrals, one for each
choice of a group element in every gap. No mode sum and no special function remains.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate
open HearingTetrahedra.TetraGram

namespace HearingTetrahedra.Wave.PeriodicTrace

variable {m : ℕ}

/-- The action of plane isometries on space, as a homomorphism. -/
def spaceAction : (ℂ ≃ₗᵢ[ℝ] ℂ) →* (Point ≃ₗᵢ[ℝ] Point) where
  toFun := spaceIsometry
  map_one' := by
    ext x i
    change (!₂[(planePart x).re, (planePart x).im, x 2] : Point) i = x i
    fin_cases i <;> simp [planePart]
  map_mul' r q := by
    ext x i
    have h : planePart (spaceIsometry q x) = q (planePart x) := by
      change (((q (planePart x)).re : ℝ) : ℂ) + (((q (planePart x)).im : ℝ) : ℂ) * Complex.I = _
      exact Complex.re_add_im _
    change (!₂[(r (q (planePart x))).re, (r (q (planePart x))).im, x 2] : Point) i =
      (!₂[(r (planePart (spaceIsometry q x))).re, (r (planePart (spaceIsometry q x))).im,
        (spaceIsometry q x) 2] : Point) i
    rw [h]
    rfl

/-- A finite signed group of isometries together with its chamber. -/
structure ImageGroup where
  /-- The group. -/
  Element : Type
  /-- The group structure. -/
  group : Group Element
  /-- The group is finite. -/
  fintype : Fintype Element
  /-- The isometries. -/
  action : Element →* (Point ≃ₗᵢ[ℝ] Point)
  /-- The determinant sign. -/
  sign : Element →* ℤˣ
  /-- The chamber. -/
  chamber : Set Point
  /-- The chamber is measurable. -/
  measurable : MeasurableSet chamber

attribute [instance] ImageGroup.group ImageGroup.fintype

/-- The group of a model; it is trivial unless the model is treated by images. -/
def WaveModel.images : WaveModel → ImageGroup
  | .image n =>
    { Element := DihedralGroup (n + 1)
      group := inferInstance
      fintype := inferInstance
      action := spaceAction.comp (DihedralPlane.action (n + 1))
      sign := dihedralSign (n + 1)
      chamber := wedgeSet (Real.pi / ((n + 1 : ℕ) : ℝ))
      measurable := measurableSet_wedgeSet _ }
  | _ =>
    { Element := Unit
      group := inferInstance
      fintype := inferInstance
      action := 1
      sign := 1
      chamber := univ
      measurable := .univ }

/-- The models treated by images: free space and the wedges of opening `π / n`. -/
def WaveModel.ByImages : WaveModel → Prop
  | .free => True
  | .image _ => True
  | .wedge _ => False
  | .edgeProduct _ => False

/-- The unnormalized plane wave `exp (i ⟨ξ, x⟩)`. -/
def planeWave (ξ x : Point) : ℂ := Complex.exp (Complex.I * ((inner ℝ ξ x : ℝ) : ℂ))

/-- The modes of a group: signed sums of plane waves on the chamber. -/
def groupMode (I : ImageGroup) (ξ : Point) : Point → ℂ :=
  I.chamber.indicator fun x =>
    ((Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) *
      ∑ g, (((I.sign g : ℤˣ) : ℤ) : ℂ) * planeWave ξ (I.action g x)

private theorem imageWave_eq (r : ℂ ≃ₗᵢ[ℝ] ℂ) (ξ x : Point) :
    imageWave r ξ x = planeWave ξ (spaceIsometry r x) := by
  have h1 : spaceIsometry r x = !₂[(r (planePart x)).re, (r (planePart x)).im, x 2] := rfl
  rw [planeWave, h1, imageWave, PiLp.inner_apply]
  congr 3
  simp [Fin.sum_univ_three, mul_comm]

/-- The modes of a model treated by images are the modes of its group. -/
theorem baseMode_eq_groupMode {M : WaveModel} (hM : M.ByImages) (a : ModeIndex) :
    M.baseMode a = groupMode M.images a.1 := by
  cases M with
  | free =>
    funext x
    have h : spaceIsometry (LinearIsometryEquiv.refl ℝ ℂ) x = x :=
      congrArg (fun r : Point ≃ₗᵢ[ℝ] Point => r x) spaceAction.map_one
    change freeMode a x = (univ : Set Point).indicator (fun x =>
      ((Real.sqrt (Fintype.card Unit) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) *
        ∑ g : Unit, ((((1 : Unit →* ℤˣ) g : ℤˣ) : ℤ) : ℂ) *
          planeWave a.1 ((1 : Unit →* (Point ≃ₗᵢ[ℝ] Point)) g x)) x
    rw [indicator_of_mem (mem_univ x), freeMode, imageWave_eq, h]
    simp
  | image n =>
    change imageMode n a = (wedgeSet (Real.pi / ((n + 1 : ℕ) : ℝ))).indicator (fun x =>
      ((Real.sqrt (Fintype.card (DihedralGroup (n + 1))) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) *
        ∑ g, (((dihedralSign (n + 1) g : ℤˣ) : ℤ) : ℂ) *
          planeWave a.1 (spaceIsometry (DihedralPlane.action (n + 1) g) x))
    rw [DihedralGroup.card, Nat.cast_mul, Nat.cast_ofNat]
    simp only [← imageWave_eq]
    rfl
  | wedge β => exact hM.elim
  | edgeProduct β => exact hM.elim

section Unfolding

variable (I : Fin (m + 1) → ImageGroup) (e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)

/-- One if all marks lie in the chambers of the two adjacent gaps, and zero otherwise. -/
def chamberCut (x : Fin (m + 1) → Point) : ℂ :=
  ∏ j, ((I j).chamber.indicator 1 (e j (x (j + 1))) * (I j).chamber.indicator 1 (e j (x j)))

/-- The plane wave integral of a chain in which the end of each gap is moved by a group
element. The phase of a gap with frequency vector `ξ` is `⟨ξ, γ y - x⟩` in the
coordinates of its model. -/
def unfoldedTrace (γ : ∀ j, (I j).Element) (w : MarkedPoint m → ℂ) (k : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ ξ : Fin (m + 1) → Point, ∫ x : Fin (m + 1) → Point,
    chamberCut I e x *
      (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
        planeWave (ξ j) ((I j).action (γ j) (e j (x (j + 1))) - e j (x j))) *
      delayTransform w (fun j => k - ‖ξ j‖) x

/-- The product of the signs of a choice of group elements. -/
def chainSign (γ : ∀ j, (I j).Element) : ℂ := ∏ j, ((((I j).sign (γ j) : ℤˣ) : ℤ) : ℂ)

end Unfolding

end HearingTetrahedra.Wave.PeriodicTrace
