import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Finite reflection chambers and signed image extensions

The constructions in this module are the algebraic parts of the flat-chart analysis.  A
fundamental chamber gives a canonical fold.  The signed extension is written as a sum over the
whole group, so it does not depend on a choice of representative of an orbit. Averaging smooth
functions gives invariant smooth functions and turns a finite smooth partition of unity into a
reflection-compatible one.

Coordinate hyperplane models include the half-space and the right wedge times
a line.  The dihedral action below is the standard action on the normal plane
of a wedge of opening `π / n`.
-/

noncomputable section

namespace HearingTetrahedra.Wave

open Set Function
open scoped BigOperators ContDiff

namespace ReflectionChamber

variable {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

end ReflectionChamber

/-- The sign character of a dihedral group: rotations have sign one and
reflections have sign minus one. -/
def dihedralSign (n : ℕ) : DihedralGroup n →* ℤˣ where
  toFun
    | .r _ => 1
    | .sr _ => -1
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j) <;> simp

namespace DihedralPlane

open Real

variable (n : ℕ) [NeZero n]

/-- The additive homomorphism sending the generator of `ZMod n` to the angle
`2π / n` in the circle of angles modulo `2π`. -/
def angleHom : ZMod n →+ Real.Angle := by
  let f : ℤ →+ Real.Angle :=
    { toFun := fun j => (((2 * π / n) * (j : ℝ) : ℝ) : Real.Angle)
      map_zero' := by simp
      map_add' := by
        intro a b
        push_cast
        rw [mul_add]
        exact Real.Angle.coe_add _ _ }
  have hn : f (n : ℤ) = 0 := by
    change (((2 * π / n) * ((n : ℤ) : ℝ) : ℝ) : Real.Angle) = 0
    rw [show (2 * π / n) * ((n : ℤ) : ℝ) = 2 * π by
      push_cast
      field_simp [NeZero.ne n]]
    exact Real.Angle.coe_two_pi
  exact ZMod.lift n ⟨f, hn⟩

/-- Rotation by the angle indexed by an element of `ZMod n`. -/
def rotation (j : ZMod n) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  _root_.rotation (Real.Angle.toCircle (angleHom n j))

/-- Indexed rotations add their indices. -/
theorem rotation_add (i j : ZMod n) : rotation n (i + j) = rotation n i * rotation n j := by
  rw [rotation, rotation, rotation, map_add, Real.Angle.toCircle_add, map_mul]

/-- Conjugation turns an indexed rotation into the rotation with the opposite
index. -/
theorem rotation_conj (i : ZMod n) (z : ℂ) :
    rotation n (-i) (starRingEnd ℂ z) = starRingEnd ℂ (rotation n i z) := by
  simp only [rotation, map_neg, Real.Angle.toCircle_neg, map_inv]
  change (_root_.rotation ((angleHom n i).toCircle)).symm (starRingEnd ℂ z) = _
  rw [_root_.rotation_symm, _root_.rotation_apply, _root_.rotation_apply]
  rw [Circle.coe_inv_eq_conj, map_mul]

/-- The standard dihedral action on the normal plane.  With the convention of
Mathlib's dihedral multiplication, `r i` rotates by `2πi/n`, while `sr i`
rotates by `-2πi/n` after complex conjugation. -/
def isometry : DihedralGroup n → ℂ ≃ₗᵢ[ℝ] ℂ
  | .r i => rotation n i
  | .sr i => Complex.conjLIE.trans (rotation n (-i))

/-- The dihedral action as a group homomorphism into plane isometries. -/
def action : DihedralGroup n →* ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun := isometry n
  map_one' := by
    change rotation n 0 = 1
    rw [rotation, map_zero, Real.Angle.toCircle_zero, map_one]
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, isometry]
    · exact rotation_add n i j
    · ext z
      change rotation n (-(j - i)) (starRingEnd ℂ z) =
        rotation n i (rotation n (-j) (starRingEnd ℂ z))
      have h := rotation_add n i (-j)
      rw [show i + -j = -(j - i) by abel] at h
      exact LinearIsometryEquiv.congr_fun h (starRingEnd ℂ z)
    · ext z
      change rotation n (-(i + j)) (starRingEnd ℂ z) =
        rotation n (-i) (starRingEnd ℂ (rotation n j z))
      rw [← rotation_conj]
      have h := rotation_add n (-i) (-j)
      rw [show -i + -j = -(i + j) by abel] at h
      exact LinearIsometryEquiv.congr_fun h (starRingEnd ℂ z)
    · ext z
      change rotation n (j - i) z =
        rotation n (-i) (starRingEnd ℂ (rotation n (-j) (starRingEnd ℂ z)))
      have hr := rotation_conj n (-j) (starRingEnd ℂ z)
      simp only [neg_neg, Complex.conj_conj] at hr
      rw [← hr]
      have h := rotation_add n (-i) j
      rw [show -i + j = j - i by abel] at h
      exact LinearIsometryEquiv.congr_fun h z

/-- The closed angular sector of opening `π / n`.  The explicit zero clause
also covers the convention for the argument of the origin. -/
def wedge : Set ℂ := {z | z = 0 ∨ (0 ≤ Complex.arg z ∧ Complex.arg z ≤ π / n)}

end DihedralPlane

end HearingTetrahedra.Wave
