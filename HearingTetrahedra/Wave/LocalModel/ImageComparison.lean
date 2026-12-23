import HearingTetrahedra.Wave.PeriodicTrace.ModelTrace
import HearingTetrahedra.Wave.LocalModel.EigenRepresentation
import HearingTetrahedra.Wave.LocalModel.SignedImages
import HearingTetrahedra.Wave.LocalModel.WedgeGeometry

/-!
# Local comparison with the models treated by images

Free space and the wedges of opening `π / n`, placed by an isometry, represent their Dirichlet
forms. Hence their wave cosines agree with the wave cosine of a tetrahedron as long as the
tetrahedron and the placed model agree in a neighborhood of the region reached by the wave. The
comparison with the general wedges and the edge products is reduced to the representation of
their Dirichlet forms.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- The wedge of opening `π / (n + 1)` as an open set. -/
def imageWedge (n : ℕ) : Opens Point :=
  ⟨wedgeSet (imageOpening n), isOpen_wedgeSet (imageOpening_pos n) (imageOpening_le n)⟩

/-- The wedge of opening `π / (n + 1)` is the chamber of the dihedral group. -/
theorem isChamber_image (n : ℕ) : IsChamber (WaveModel.image n).images (imageWedge n) where
  chamber := rfl
  unique_image := ae_unique_image n
  mirror x hx hx' := by
    obtain ⟨g, hg, hgz⟩ := exists_reflection n
      (wall_of_mem_closure (imageOpening_pos n) (imageOpening_le n) hx hx')
    refine ⟨g, hg, ?_⟩
    change spaceIsometry (DihedralPlane.action (n + 1) g) x = x
    have h1 : spaceIsometry (DihedralPlane.action (n + 1) g) x =
        !₂[(DihedralPlane.action (n + 1) g (planePart x)).re,
          (DihedralPlane.action (n + 1) g (planePart x)).im, x 2] := rfl
    rw [h1, hgz]
    ext i
    fin_cases i <;> simp [planePart]

/-- A placed model represents the Dirichlet form of its placed domain. -/
def ModelRepresents (M : WaveModel) : Prop :=
  ∀ (e : Point ≃ᵃⁱ[ℝ] Point) (U : Opens Point), (U : Set Point) = M.placedDomain e →
    Represents (M.modes e) U

/-- Free space represents its Dirichlet form in every placement. -/
theorem modelRepresents_free : ModelRepresents .free := fun e _ hU =>
  represents_free.moved e hU rfl rfl fun _ _ => rfl

/-- The wedge of opening `π / (n + 1)` represents its Dirichlet form in every placement. -/
theorem modelRepresents_image (n : ℕ) : ModelRepresents (.image n) := fun e _ hU =>
  (represents_groupGap (isChamber_image n)).moved e hU rfl rfl fun a x =>
    congrFun (baseMode_eq_groupMode (M := .image n) trivial a) (e x)

/-- The wave cosine of a tetrahedron agrees with that of a model which represents the
Dirichlet form of its placed domain, on functions supported in `C` and up to time `r`, if the
tetrahedron and the domain agree in an open set containing the closed `r`-neighborhood of
`C`. -/
theorem sameWaves_of_modelRepresents {v : Fin 4 → Point}
    (B : DirichletEigenbasis (tetrahedronInterior v)) {M : WaveModel} (hM : ModelRepresents M)
    (e : Point ≃ᵃⁱ[ℝ] Point) (hD : IsOpen (M.placedDomain e)) {O C : Set Point} (hO : IsOpen O)
    (hU : (tetrahedronInterior v : Set Point) ∩ O = M.placedDomain e ∩ O) (hC : IsCompact C)
    {r : ℝ} (hr : 0 ≤ r) (hCO : Metric.cthickening r C ⊆ O) :
    SameWaves (eigenGap B) (M.modes e) C r :=
  sameWaves_of_represents (U' := ⟨M.placedDomain e, hD⟩)
    (represents_eigenGap B (isBounded_tetrahedronInterior v)) (hM e _ rfl) hO hU hC hr hCO

/-- The domains of the models are open. -/
theorem isOpen_domain {M : WaveModel} (hM : M.Valid) : IsOpen M.domain := by
  cases M with
  | free => exact isOpen_univ
  | image n => exact isOpen_wedgeSet (imageOpening_pos n) (imageOpening_le n)
  | wedge β => exact isOpen_wedgeSet hM.1 hM.2.le
  | edgeProduct β =>
    exact (isOpen_wedgeSet hM.1 hM.2.le).inter (isOpen_lt continuous_const (by fun_prop))

/-- The local comparison for all models follows from the representation of the Dirichlet
forms of the general wedges and edge products by their Bessel modes. -/
theorem localComparison_of_wedge
    (h : ∀ β ∈ Ioo 0 Real.pi, ModelRepresents (.wedge β) ∧ ModelRepresents (.edgeProduct β)) :
    LocalComparison := by
  intro v _ B M hV e O hO hU C hC r hr hCO
  have hM : ModelRepresents M := by
    cases M with
    | free => exact modelRepresents_free
    | image n => exact modelRepresents_image n
    | wedge β => exact (h β hV).1
    | edgeProduct β => exact (h β hV).2
  exact sameWaves_of_modelRepresents B hM e ((isOpen_domain hV).preimage e.continuous) hO hU hC
    hr hCO

end HearingTetrahedra.Wave.LocalModel
