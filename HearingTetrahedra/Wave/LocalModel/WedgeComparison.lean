import HearingTetrahedra.Wave.LocalModel.ImageComparison
import HearingTetrahedra.Wave.LocalModel.ParsevalFamilies
import HearingTetrahedra.Wave.LocalModel.WedgeEigenfunctions

/-!
# Local comparison with all models

The Bessel modes of a wedge and of a wedge cut by the plane orthogonal to its edge represent the
Dirichlet forms of these domains as soon as they satisfy the Parseval identity on smooth
functions of compact support. The local comparison of wave cosines with every model follows from
these two Parseval identities.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- The domain of a valid model as an open set. -/
def modelOpens {M : WaveModel} (hM : M.Valid) : Opens Point := ⟨M.domain, isOpen_domain hM⟩

/-- The mode family of a model in standard coordinates. -/
abbrev standardModes (M : WaveModel) : GapModes := M.modes (AffineIsometryEquiv.refl ℝ Point)

/-- A model whose standard modes represent the Dirichlet form of its domain does so in every
placement. -/
theorem modelRepresents_of_standard {M : WaveModel} (hM : M.Valid)
    (h : Represents (standardModes M) (modelOpens hM)) : ModelRepresents M := fun e _ hU =>
  h.moved e hU rfl rfl fun _ _ => rfl

/-- The standard modes of a wedge are generalized eigenfunctions. -/
theorem isEigenfunction_standardWedge {β : ℝ} (hβ : (WaveModel.wedge β).Valid)
    (a : ModeIndex) : IsEigenfunction (modelOpens hβ) ((standardModes (.wedge β)).frequency a)
      ((standardModes (.wedge β)).mode a) := by
  have h1 : (standardModes (.wedge β)).mode a = wedgeMode β a := by
    change (fun x => wedgeMode (max β 0) a x) = _
    rw [max_eq_left hβ.1.le]
  rw [h1]
  exact isEigenfunction_wedgeMode hβ rfl a

/-- The modes of a wedge represent its Dirichlet form if they satisfy the Parseval
identity. -/
theorem modelRepresents_wedge {β : ℝ} (hβ : (WaveModel.wedge β).Valid)
    (hP : ParsevalOn (standardModes (.wedge β)) (modelOpens hβ)) :
    ModelRepresents (.wedge β) :=
  modelRepresents_of_standard hβ
    (represents_of_parseval (isEigenfunction_standardWedge hβ) hP)

/-- The standard modes of a cut wedge are generalized eigenfunctions. -/
theorem isEigenfunction_standardEdgeProduct {β : ℝ} (hβ : (WaveModel.edgeProduct β).Valid)
    (a : ModeIndex) : IsEigenfunction (modelOpens hβ) ((standardModes (.edgeProduct β)).frequency a)
      ((standardModes (.edgeProduct β)).mode a) := by
  have h1 : (standardModes (.edgeProduct β)).mode a = edgeProductMode β a := by
    change (fun x => edgeProductMode (max β 0) a x) = _
    rw [max_eq_left hβ.1.le]
  rw [h1]
  exact isEigenfunction_edgeProductMode hβ rfl a

/-- The modes of a wedge cut by the plane orthogonal to its edge represent the Dirichlet
form if they satisfy the Parseval identity. -/
theorem modelRepresents_edgeProduct {β : ℝ} (hβ : (WaveModel.edgeProduct β).Valid)
    (hP : ParsevalOn (standardModes (.edgeProduct β)) (modelOpens hβ)) :
    ModelRepresents (.edgeProduct β) :=
  modelRepresents_of_standard hβ
    (represents_of_parseval (isEigenfunction_standardEdgeProduct hβ) hP)

/-- The local comparison with all models follows from the Parseval identities of the Bessel
modes of wedges and cut wedges. -/
theorem localComparison_of_parseval
    (hw : ∀ (β : ℝ) (hβ : (WaveModel.wedge β).Valid),
      ParsevalOn (standardModes (.wedge β)) (modelOpens hβ))
    (he : ∀ (β : ℝ) (hβ : (WaveModel.edgeProduct β).Valid),
      ParsevalOn (standardModes (.edgeProduct β)) (modelOpens hβ)) : LocalComparison :=
  localComparison_of_wedge fun β hβ =>
    ⟨modelRepresents_wedge hβ (hw β hβ), modelRepresents_edgeProduct hβ (he β hβ)⟩

end HearingTetrahedra.Wave.LocalModel
