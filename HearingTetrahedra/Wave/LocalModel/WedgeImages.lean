import HearingTetrahedra.Wave.LocalModel.WedgeParseval
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Bessel modes and image sums at the openings `π / (n + 1)`

The wedge of opening `π / (n + 1)` cut by the plane orthogonal to its edge is a chamber of the
dihedral group times the reflection in that plane. The signed sums of plane waves over this
group therefore represent its Dirichlet form. Two families of modes which represent the form of
one open set have the same wave cosines, so the Bessel modes of the wedge and of the cut wedge
give the same tested waves as the image sums.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- The linear map which multiplies the third coordinate by a unit. -/
def axialScale (u : ℤˣ) (x : Point) : Point := !₂[x 0, x 1, ((u : ℤ) : ℝ) * x 2]

private theorem axialScale_one (x : Point) : axialScale 1 x = x := by
  ext i
  fin_cases i <;> simp [axialScale]

private theorem axialScale_mul (u v : ℤˣ) (x : Point) :
    axialScale (u * v) x = axialScale u (axialScale v x) := by
  ext i
  fin_cases i <;> simp [axialScale, mul_assoc]

private theorem norm_axialScale (u : ℤˣ) (x : Point) : ‖axialScale u x‖ = ‖x‖ := by
  have h : (((u : ℤ) : ℝ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [axialScale, Fin.sum_univ_three, mul_pow, h]

/-- The identity and the reflection in the plane orthogonal to the third axis. -/
def axialFlip : ℤˣ →* (Point ≃ₗᵢ[ℝ] Point) where
  toFun u := LinearIsometry.toLinearIsometryEquiv
    { toFun := axialScale u
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [axialScale, mul_add]
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp [axialScale, mul_left_comm]
      norm_map' := norm_axialScale u } rfl
  map_one' := by
    ext x : 1
    exact axialScale_one x
  map_mul' u v := by
    ext x : 1
    exact axialScale_mul u v x

private theorem planePart_axialScale (u : ℤˣ) (x : Point) :
    planePart (axialScale u x) = planePart x := by
  simp [planePart, axialScale]

private theorem commute_spaceAction_axialFlip (r : ℂ ≃ₗᵢ[ℝ] ℂ) (u : ℤˣ) :
    Commute (spaceAction r) (axialFlip u) := by
  refine LinearIsometryEquiv.ext fun x => ?_
  change spaceIsometry r (axialScale u x) = axialScale u (spaceIsometry r x)
  have h (y : Point) : spaceIsometry r y =
      !₂[(r (planePart y)).re, (r (planePart y)).im, y 2] := rfl
  rw [h, h, planePart_axialScale]
  ext i
  fin_cases i <;> simp [axialScale]

/-- The dihedral group of the wedge of opening `π / (n + 1)` times the reflection in the
plane orthogonal to its edge, with the chamber above that plane. -/
def productImages (n : ℕ) : ImageGroup where
  Element := DihedralGroup (n + 1) × ℤˣ
  group := inferInstance
  fintype := inferInstance
  action := (spaceAction.comp (DihedralPlane.action (n + 1))).noncommCoprod axialFlip
    fun _ u => commute_spaceAction_axialFlip _ u
  sign := (dihedralSign (n + 1)).coprod (MonoidHom.id ℤˣ)
  chamber := edgeProductSet (imageOpening n)
  measurable := measurableSet_edgeProductSet _

private theorem productImages_apply (n : ℕ) (g : DihedralGroup (n + 1)) (u : ℤˣ) (x : Point) :
    (productImages n).action (g, u) x =
      spaceIsometry (DihedralPlane.action (n + 1) g) (axialScale u x) := rfl

private theorem planePart_productImages (n : ℕ) (g : DihedralGroup (n + 1)) (u : ℤˣ)
    (x : Point) : planePart ((productImages n).action (g, u) x) =
      DihedralPlane.action (n + 1) g (planePart x) := by
  rw [productImages_apply, planePart_space, planePart_axialScale]

private theorem height_productImages (n : ℕ) (g : DihedralGroup (n + 1)) (u : ℤˣ)
    (x : Point) : (productImages n).action (g, u) x 2 = ((u : ℤ) : ℝ) * x 2 := rfl

/-- The wedge of opening `π / (n + 1)` cut by a plane, as an open set. -/
def imageEdgeProduct (n : ℕ) : Opens Point :=
  ⟨edgeProductSet (imageOpening n),
    (isOpen_wedgeSet (imageOpening_pos n) (imageOpening_le n)).inter
      (isOpen_lt continuous_const (by fun_prop))⟩

private theorem ae_height_ne_zero : ∀ᵐ x : Point, x 2 ≠ 0 := by
  let L : Point →ₗ[ℝ] ℝ := (EuclideanSpace.proj (2 : Fin 3) : Point →L[ℝ] ℝ).toLinearMap
  have hL (x : Point) : L x = x 2 := rfl
  have h1 : (volume : Measure Point) (LinearMap.ker L : Set Point) = 0 := by
    apply Measure.addHaar_submodule
    intro h
    have h2 : (EuclideanSpace.single 2 1 : Point) ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hL] at h2
    simp at h2
  rw [ae_iff]
  refine (congrArg _ ?_).trans h1
  ext x
  simp [hL]

/-- The cut wedge of opening `π / (n + 1)` is the chamber of its group of images. -/
theorem isChamber_product (n : ℕ) : IsChamber (productImages n) (imageEdgeProduct n) where
  chamber := rfl
  unique_image := by
    filter_upwards [ae_unique_image n, ae_height_ne_zero] with x ⟨g₀, hg₀⟩ hx
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℤˣ, ∀ u : ℤˣ, 0 < ((u : ℤ) : ℝ) * x 2 ↔ u = u₀ := by
      rcases lt_or_gt_of_ne hx with h | h
      · refine ⟨-1, fun u => ?_⟩
        rcases Int.units_eq_one_or u with rfl | rfl
        · simpa [show (1 : ℤˣ) ≠ -1 by decide] using h.le
        · simpa using h
      · refine ⟨1, fun u => ?_⟩
        rcases Int.units_eq_one_or u with rfl | rfl
        · simpa using h
        · simpa [show (-1 : ℤˣ) ≠ 1 by decide] using h.le
    refine ⟨(g₀, u₀), ?_⟩
    rintro ⟨g, u⟩
    have h1 : (productImages n).action (g, u) x ∈ wedgeSet (imageOpening n) ↔ g = g₀ := by
      rw [← hg₀ g]
      change (planePart ((productImages n).action (g, u) x)).arg ∈ Ioo 0 (imageOpening n) ↔
        (planePart (spaceIsometry (DihedralPlane.action (n + 1) g) x)).arg ∈
          Ioo 0 (imageOpening n)
      rw [planePart_productImages, planePart_space]
    have h2 : 0 < (productImages n).action (g, u) x 2 ↔ u = u₀ := by
      rw [height_productImages]
      exact hu₀ u
    exact (and_congr h1 h2).trans Prod.mk_inj.symm
  mirror x hx hx' := by
    have hβ := imageOpening_pos n
    have hβπ := imageOpening_le n
    have hxw : x ∈ closure (wedgeSet (imageOpening n)) := closure_mono inter_subset_left hx
    have hx2 : 0 ≤ x 2 :=
      closure_minimal (s := (imageEdgeProduct n : Set Point)) (t := {y : Point | 0 ≤ y 2})
        (fun y hy => show 0 ≤ y 2 from le_of_lt hy.2)
        (isClosed_le continuous_const (by fun_prop)) hx
    by_cases hw : x ∈ wedgeSet (imageOpening n)
    · have h0 : x 2 = 0 := le_antisymm (not_lt.mp fun h => hx' ⟨hw, h⟩) hx2
      refine ⟨((1 : DihedralGroup (n + 1)), (-1 : ℤˣ)), ?_, ?_⟩
      · change dihedralSign (n + 1) 1 * (-1 : ℤˣ) = -1
        rw [map_one, one_mul]
      · have h1 : axialScale (-1) x = x := by
          ext i
          fin_cases i <;> simp [axialScale, h0]
        rw [productImages_apply, h1, map_one]
        change spaceAction 1 x = x
        rw [map_one]
        rfl
    · obtain ⟨g, hg, hgz⟩ := exists_reflection n (wall_of_mem_closure hβ hβπ hxw hw)
      refine ⟨(g, (1 : ℤˣ)), ?_, ?_⟩
      · change dihedralSign (n + 1) g * (1 : ℤˣ) = -1
        rw [mul_one, hg]
      · have h1 : spaceIsometry (DihedralPlane.action (n + 1) g) x =
            !₂[(DihedralPlane.action (n + 1) g (planePart x)).re,
              (DihedralPlane.action (n + 1) g (planePart x)).im, x 2] := rfl
        rw [productImages_apply, axialScale_one, h1, hgz]
        ext i
        fin_cases i <;> simp [planePart]

end HearingTetrahedra.Wave.LocalModel
