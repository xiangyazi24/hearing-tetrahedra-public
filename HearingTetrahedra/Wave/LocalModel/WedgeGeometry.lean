import HearingTetrahedra.Wave.PeriodicTrace.ImageChain
import HearingTetrahedra.Wave.DihedralChamber
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Geometry of wedges and of the dihedral action

A wedge of opening at most `π` is the intersection of two half spaces, hence open. For opening
`π / n` every point of the closure outside the wedge is fixed by a reflection of the dihedral
group, and almost every point of space is moved into the wedge by exactly one element of the
group.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- The imaginary part after a rotation by `-β`. -/
def sideForm (β : ℝ) (z : ℂ) : ℝ := z.im * Real.cos β - z.re * Real.sin β

/-- The imaginary part in polar coordinates. -/
theorem im_eq_polar (z : ℂ) : z.im = ‖z‖ * Real.sin z.arg := by
  have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h
  exact h.symm

/-- The real part in polar coordinates. -/
theorem re_eq_polar (z : ℂ) : z.re = ‖z‖ * Real.cos z.arg := by
  have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
  exact h.symm

/-- The side form in polar coordinates. -/
theorem sideForm_eq (β : ℝ) (z : ℂ) : sideForm β z = ‖z‖ * Real.sin (z.arg - β) := by
  rw [sideForm, Real.sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← im_eq_polar, ← re_eq_polar]

/-- A sector of opening at most `π` is the intersection of two open half planes. -/
theorem arg_mem_Ioo_iff {β : ℝ} (hβ : 0 < β) (hβπ : β ≤ Real.pi) (z : ℂ) :
    z.arg ∈ Ioo 0 β ↔ 0 < z.im ∧ sideForm β z < 0 := by
  have him : z.im = ‖z‖ * Real.sin z.arg := im_eq_polar z
  have hle := Complex.arg_le_pi z
  have hgt := Complex.neg_pi_lt_arg z
  constructor
  · rintro ⟨h1, h2⟩
    have hz : 0 < ‖z‖ := by
      rw [norm_pos_iff]
      rintro rfl
      rw [Complex.arg_zero] at h1
      exact lt_irrefl _ h1
    refine ⟨?_, ?_⟩
    · rw [him]
      exact mul_pos hz (Real.sin_pos_of_pos_of_lt_pi h1 (h2.trans_le hβπ))
    · rw [sideForm_eq]
      exact mul_neg_of_pos_of_neg hz
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
  · rintro ⟨h1, h2⟩
    have h3 : 0 < z.arg := by
      by_contra h
      rw [him] at h1
      have h4 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp h) hgt.le
      exact absurd h1 (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) h4))
    refine ⟨h3, ?_⟩
    by_contra h
    rw [sideForm_eq] at h2
    have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (x := z.arg - β) (by linarith [not_lt.mp h])
      (by linarith)
    exact absurd h2 (not_lt.mpr (mul_nonneg (norm_nonneg z) h4))

/-- The plane part depends continuously on the point. -/
theorem continuous_plane : Continuous planePart := by
  unfold planePart
  fun_prop

private theorem continuous_sideForm (β : ℝ) : Continuous (sideForm β) := by
  unfold sideForm
  fun_prop

/-- Wedges of opening at most `π` are open. -/
theorem isOpen_wedgeSet {β : ℝ} (hβ : 0 < β) (hβπ : β ≤ Real.pi) : IsOpen (wedgeSet β) := by
  have h : wedgeSet β = {x | 0 < (planePart x).im} ∩ {x | sideForm β (planePart x) < 0} := by
    ext x
    exact arg_mem_Ioo_iff hβ hβπ _
  rw [h]
  exact (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_plane)).inter
    (isOpen_lt ((continuous_sideForm β).comp continuous_plane) continuous_const)

/-- A boundary point of a wedge lies on one of its two walls. -/
theorem wall_of_mem_closure {β : ℝ} (hβ : 0 < β) (hβπ : β ≤ Real.pi) {x : Point}
    (hx : x ∈ closure (wedgeSet β)) (hx' : x ∉ wedgeSet β) :
    (planePart x).im = 0 ∨ sideForm β (planePart x) = 0 := by
  have h1 : 0 ≤ (planePart x).im :=
    closure_minimal (fun y hy => ((arg_mem_Ioo_iff hβ hβπ _).mp hy).1.le)
      (isClosed_le continuous_const (Complex.continuous_im.comp continuous_plane)) hx
  have h2 : sideForm β (planePart x) ≤ 0 :=
    closure_minimal (fun y hy => ((arg_mem_Ioo_iff hβ hβπ _).mp hy).2.le)
      (isClosed_le ((continuous_sideForm β).comp continuous_plane) continuous_const) hx
  by_contra h
  rw [not_or] at h
  exact hx' ((arg_mem_Ioo_iff hβ hβπ _).mpr
    ⟨lt_of_le_of_ne h1 (Ne.symm h.1), lt_of_le_of_ne h2 h.2⟩)

section Dihedral

variable (n : ℕ)

/-- The opening of the wedge treated by images. -/
def imageOpening : ℝ := Real.pi / ((n + 1 : ℕ) : ℝ)

/-- The opening is positive. -/
theorem imageOpening_pos : 0 < imageOpening n :=
  div_pos Real.pi_pos (Nat.cast_pos.mpr n.succ_pos)

/-- The opening is at most `π`. -/
theorem imageOpening_le : imageOpening n ≤ Real.pi :=
  DihedralPlane.pi_div_nat_le_pi (n + 1)

private theorem rotation_one (z : ℂ) :
    DihedralPlane.rotation (n + 1) 1 z =
      Complex.exp ((2 * imageOpening n : ℝ) * Complex.I) * z := by
  have h1 : DihedralPlane.angleHom (n + 1) 1 = ((2 * imageOpening n : ℝ) : Real.Angle) := by
    have h2 := DihedralPlane.angleHom_intCast (n + 1) 1
    rw [Int.cast_one, Int.cast_one, mul_one] at h2
    rw [h2, imageOpening, mul_div_assoc]
  rw [DihedralPlane.rotation, h1, _root_.rotation_apply, Real.Angle.toCircle_coe, Circle.coe_exp]

/-- Every wall point is fixed by an element of determinant `-1`. -/
theorem exists_reflection {z : ℂ} (hz : z.im = 0 ∨ sideForm (imageOpening n) z = 0) :
    ∃ g : DihedralGroup (n + 1), dihedralSign (n + 1) g = -1 ∧
      DihedralPlane.action (n + 1) g z = z := by
  rcases hz with hz | hz
  · refine ⟨.sr 0, rfl, ?_⟩
    change DihedralPlane.rotation (n + 1) (-0) (conj z) = z
    have h1 : DihedralPlane.rotation (n + 1) 0 = 1 := (DihedralPlane.action (n + 1)).map_one
    rw [neg_zero, h1]
    exact Complex.conj_eq_iff_im.mpr hz
  · refine ⟨.sr (-1), rfl, ?_⟩
    change DihedralPlane.rotation (n + 1) (- -1) (conj z) = z
    rw [neg_neg, rotation_one]
    set β := imageOpening n
    have h1 : Complex.exp ((2 * β : ℝ) * Complex.I) =
        (Real.cos (2 * β) : ℂ) + (Real.sin (2 * β) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have h2 : z.im * Real.cos β = z.re * Real.sin β := sub_eq_zero.mp hz
    have h3 := Real.sin_sq_add_cos_sq β
    rw [h1, Real.cos_two_mul, Real.sin_two_mul]
    have h4 (X Y : ℝ) (hr : X * z.re + Y * z.im = z.re) (hi : Y * z.re - X * z.im = z.im) :
        ((X : ℂ) + (Y : ℂ) * Complex.I) * conj z = z := by
      apply Complex.ext
      · simp
        linarith
      · simp
        linarith
    apply h4
    · linear_combination (2 * Real.sin β) * h2 + (2 * z.re) * h3
    · linear_combination (-2 * Real.cos β) * h2

/-- Only the identity fixes a point of the open sector. -/
theorem eq_one_of_apply_eq_self {g : DihedralGroup (n + 1)} {z : ℂ}
    (hz : z.arg ∈ Ioo 0 (imageOpening n)) (hg : DihedralPlane.action (n + 1) g z = z) :
    g = 1 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ (Complex.arg_zero ▸ hz.1)
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr n.succ_pos
  have hpi := Real.pi_pos
  rcases g with j | j
  · have h1 := DihedralPlane.arg_action_r_coe (n + 1) j hz0
    rw [hg, right_eq_add] at h1
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
    rw [DihedralPlane.angleHom_intCast, ← Real.Angle.coe_zero,
      Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h1
    obtain ⟨m, hm⟩ := h1
    have h2 : (k : ℝ) = ((n + 1 : ℕ) : ℝ) * m := by
      rw [sub_zero, div_mul_eq_mul_div, div_eq_iff hN.ne'] at hm
      have h3 : 2 * Real.pi * (k : ℝ) = 2 * Real.pi * (((n + 1 : ℕ) : ℝ) * m) := by
        rw [hm]
        ring
      exact mul_left_cancel₀ (by positivity) h3
    have h3 : k = ((n + 1 : ℕ) : ℤ) * m := by exact_mod_cast h2
    have h4 : ((k : ℤ) : ZMod (n + 1)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd k (n + 1)).mpr ⟨m, h3⟩
    rw [h4]
    rfl
  · exfalso
    have h1 := DihedralPlane.arg_action_sr_coe (n + 1) j hz0
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (-j)
    rw [hg, ← hk, DihedralPlane.angleHom_intCast, ← Real.Angle.coe_sub,
      Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h1
    obtain ⟨m, hm⟩ := h1
    let q : ℤ := k + ((n + 1 : ℕ) : ℤ) * m
    have h2 : z.arg = imageOpening n * q := by
      have h3 : z.arg - (2 * Real.pi / ((n + 1 : ℕ) : ℝ) * k - z.arg) = 2 * Real.pi * m := hm
      have h4 : imageOpening n * ((n + 1 : ℕ) : ℝ) = Real.pi := div_mul_cancel₀ _ hN.ne'
      have h5 : 2 * Real.pi / ((n + 1 : ℕ) : ℝ) = 2 * imageOpening n := by
        rw [imageOpening, mul_div_assoc]
      rw [h5] at h3
      have h6 : (q : ℝ) = k + ((n + 1 : ℕ) : ℝ) * m := by
        simp only [q]
        push_cast
        ring
      rw [h6]
      linear_combination h3 / 2 - (m : ℝ) * h4
    have hβ := imageOpening_pos n
    rw [h2] at hz
    have h7 : (0 : ℝ) < q := (mul_pos_iff_of_pos_left hβ).mp hz.1
    have h8 : (q : ℝ) < 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_left (not_lt.mp h) hβ.le
      linarith [hz.2]
    have h9 : 0 < q := by exact_mod_cast h7
    have h10 : q < 1 := by exact_mod_cast h8
    omega

/-- The plane part of the image of a point. -/
theorem planePart_space (r : ℂ ≃ₗᵢ[ℝ] ℂ) (x : Point) :
    planePart (spaceIsometry r x) = r (planePart x) := by
  change (((r (planePart x)).re : ℝ) : ℂ) + (((r (planePart x)).im : ℝ) : ℂ) * Complex.I = _
  exact Complex.re_add_im _

/-- Almost no point is moved to the first wall by a given isometry. -/
theorem ae_im_ne_zero (r : ℂ ≃ₗᵢ[ℝ] ℂ) : ∀ᵐ x : Point, (r (planePart x)).im ≠ 0 := by
  let L : Point →ₗ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 3) : Point →L[ℝ] ℝ).toLinearMap
  have hL (x : Point) : L x = x 1 := rfl
  have h1 : (volume : Measure Point) (LinearMap.ker L : Set Point) = 0 := by
    apply Measure.addHaar_submodule
    intro h
    have h2 : (EuclideanSpace.single 1 1 : Point) ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hL] at h2
    simp at h2
  have h3 : ∀ᵐ x : Point, x 1 ≠ 0 := by
    rw [ae_iff]
    refine (congrArg _ ?_).trans h1
    ext x
    simp [hL]
  exact (spaceIsometry r).measurePreserving.quasiMeasurePreserving.ae h3

/-- Almost no point is moved to the second wall by a given isometry. -/
theorem ae_sideForm_ne_zero (β : ℝ) (r : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∀ᵐ x : Point, sideForm β (r (planePart x)) ≠ 0 := by
  filter_upwards [ae_im_ne_zero (r.trans (_root_.rotation (Circle.exp (-β))))] with x hx
  intro h
  apply hx
  change (_root_.rotation (Circle.exp (-β)) (r (planePart x))).im = 0
  rw [_root_.rotation_apply, Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  rw [sideForm] at h
  linarith

/-- Almost every point is moved into the wedge by exactly one element of the group. -/
theorem ae_unique_image : ∀ᵐ x : Point, ∃ g₀ : DihedralGroup (n + 1),
    ∀ g, spaceIsometry (DihedralPlane.action (n + 1) g) x ∈ wedgeSet (imageOpening n) ↔
      g = g₀ := by
  have h1 : ∀ᵐ x : Point, ∀ g : DihedralGroup (n + 1),
      (DihedralPlane.action (n + 1) g (planePart x)).im ≠ 0 :=
    ae_all_iff.mpr fun g => ae_im_ne_zero _
  have h2 : ∀ᵐ x : Point, ∀ g : DihedralGroup (n + 1),
      sideForm (imageOpening n) (DihedralPlane.action (n + 1) g (planePart x)) ≠ 0 :=
    ae_all_iff.mpr fun g => ae_sideForm_ne_zero _ _
  filter_upwards [h1, h2] with x h3 h4
  set z := planePart x
  have hz : z ≠ 0 := by
    intro h
    apply h3 1
    rw [h, map_zero, Complex.zero_im]
  obtain ⟨w, hw, g₀, hg₀⟩ := DihedralPlane.exists_action_mem_wedge (n + 1) z hz
  have hw0 : w ≠ 0 := hg₀ ▸ DihedralPlane.action_ne_zero (n + 1) g₀ hz
  have harg : w.arg ∈ Icc 0 (imageOpening n) := hw.resolve_left hw0
  have hwo : w.arg ∈ Ioo 0 (imageOpening n) := by
    refine ⟨lt_of_le_of_ne harg.1 fun h => ?_, lt_of_le_of_ne harg.2 fun h => ?_⟩
    · apply h3 g₀
      rw [hg₀, im_eq_polar, ← h, Real.sin_zero, mul_zero]
    · apply h4 g₀
      rw [hg₀, sideForm_eq, h, sub_self, Real.sin_zero, mul_zero]
  refine ⟨g₀, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · have hg' : (DihedralPlane.action (n + 1) g z).arg ∈ Ioo 0 (imageOpening n) := by
      rw [← planePart_space]
      exact hg
    have h5 : DihedralPlane.action (n + 1) (g * g₀⁻¹) w = DihedralPlane.action (n + 1) g z := by
      have h := DFunLike.congr_fun ((DihedralPlane.action (n + 1)).map_mul (g * g₀⁻¹) g₀) z
      rw [inv_mul_cancel_right] at h
      rw [← hg₀]
      exact h.symm
    have h6 := DihedralPlane.eq_of_mem_wedge_of_action (n + 1) hw
      (Or.inr ⟨hg'.1.le, hg'.2.le⟩) _ h5
    exact mul_inv_eq_one.mp (eq_one_of_apply_eq_self n hwo (h5.trans h6.symm))
  · rw [hg]
    change (planePart (spaceIsometry (DihedralPlane.action (n + 1) g₀) x)).arg ∈
      Ioo 0 (imageOpening n)
    rw [planePart_space, hg₀]
    exact hwo

end Dihedral

end HearingTetrahedra.Wave.LocalModel
