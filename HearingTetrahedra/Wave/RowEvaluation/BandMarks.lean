import HearingTetrahedra.Wave.RowEvaluation.RemainderModels
import HearingTetrahedra.Wave.ImageEvaluation.UnfoldedChain
import HearingTetrahedra.Wave.ImageEvaluation.GroupGap
import HearingTetrahedra.Wave.LocalModel.ImageComparison

/-!
# Marks on contacts in a chain of image models

A mark of a chain of image models may lie on a face or on an edge. If the weight is invariant
under the mirrors through the mark, then the restriction of the mark to the tetrahedron amounts
to a constant factor: the trace of the chain is a signed sum of traces of chains of free waves
over all of space, divided by the orders of the groups of the marks. All marks and the law of
the delays are unchanged.
-/

noncomputable section

open MeasureTheory Set Function TopologicalSpace
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ}

/-- The group of a model treated by images has the domain of the model as its chamber. -/
theorem exists_modelChamber {W : WaveModel} (hW : W.ByImages) :
    ∃ U : Opens Point, (U : Set Point) = W.domain ∧ IsChamber W.images U := by
  cases W with
  | free => exact ⟨⊤, rfl, isChamber_free⟩
  | image n => exact ⟨imageWedge n, rfl, LocalModel.isChamber_image n⟩
  | wedge β => exact absurd hW id
  | edgeProduct β => exact absurd hW id

private theorem det_spaceAction (r : ℂ ≃ₗᵢ[ℝ] ℂ) :
    LinearMap.det (spaceAction r).toLinearEquiv.toLinearMap =
      LinearMap.det r.toLinearEquiv.toLinearMap := by
  have h0 : planePart (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1 := by
    simp [planePart]
  have h1 : planePart (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = Complex.I := by
    simp [planePart]
  have h2 : planePart (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    simp [planePart]
  have h (x : Point) : (spaceAction r).toLinearEquiv.toLinearMap x =
      !₂[(r (planePart x)).re, (r (planePart x)).im, x 2] := rfl
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, h, h0, h1, h2, map_zero]
  simp

/-- The sign of an element of a group of images is the determinant of its isometry. -/
theorem images_sign_eq_det {W : WaveModel} (hW : W.ByImages) (g : W.images.Element) :
    (((W.images.sign g : ℤˣ) : ℤ) : ℝ) =
      LinearMap.det (W.images.action g).toLinearEquiv.toLinearMap := by
  cases W with
  | free =>
    have h : (WaveModel.free.images.action g).toLinearEquiv.toLinearMap = LinearMap.id := rfl
    rw [h, LinearMap.det_id]
    have h2 : WaveModel.free.images.sign g = 1 := rfl
    rw [h2]
    norm_num
  | image n =>
    change (((dihedralSign (n + 1) g : ℤˣ) : ℤ) : ℝ) =
      LinearMap.det (spaceAction (DihedralPlane.action (n + 1) g)).toLinearEquiv.toLinearMap
    rw [det_spaceAction]
    have hrot (a : Circle) : LinearMap.det (rotation a).toLinearEquiv.toLinearMap = 1 := by
      have h := congrArg Units.val (linearEquiv_det_rotation a)
      rwa [LinearEquiv.coe_det, Units.val_one] at h
    have hconj : LinearMap.det Complex.conjLIE.toLinearEquiv.toLinearMap = -1 := by
      have h : Complex.conjLIE.toLinearEquiv.toLinearMap = Complex.conjAe.toLinearMap := rfl
      rw [h, Complex.det_conjAe]
    rcases g with i | i
    · have h : DihedralPlane.action (n + 1) (DihedralGroup.r i) =
          DihedralPlane.rotation (n + 1) i := rfl
      have h2 : dihedralSign (n + 1) (DihedralGroup.r i) = 1 := rfl
      rw [h, h2]
      simp [DihedralPlane.rotation, hrot]
    · have h : (DihedralPlane.action (n + 1) (DihedralGroup.sr i)).toLinearEquiv.toLinearMap =
          (DihedralPlane.rotation (n + 1) (-i)).toLinearEquiv.toLinearMap.comp
            Complex.conjLIE.toLinearEquiv.toLinearMap := rfl
      have h2 : dihedralSign (n + 1) (DihedralGroup.sr i) = -1 := rfl
      have h3 : LinearMap.det
          (DihedralPlane.rotation (n + 1) (-i)).toLinearEquiv.toLinearMap = 1 := hrot _
      rw [h, h2, LinearMap.det_comp, hconj, h3]
      norm_num
  | wedge β => exact absurd hW id
  | edgeProduct β => exact absurd hW id

end HearingTetrahedra.Wave.RowEvaluation
