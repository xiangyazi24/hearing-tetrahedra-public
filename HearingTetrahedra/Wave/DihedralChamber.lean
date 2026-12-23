import HearingTetrahedra.Wave.ReflectionGroup
import Mathlib.Algebra.Order.Ring.Interval
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The dihedral chamber in the normal plane

This file proves that the closed sector of opening `π / n` is a fundamental
chamber for the dihedral action on `ℂ`.  A rotation first reduces the argument
modulo `2 * π / n`; if necessary, a reflection then moves it from the second
half of that interval to the sector.  Uniqueness follows from the width of the
sector: a rotational relation would give a nonzero integral multiple of
`2 * π / n` strictly smaller than one step, while a reflection relation can
only fix the lower or upper wall.
-/

noncomputable section

namespace HearingTetrahedra.Wave

namespace DihedralPlane

open Real

variable (n : ℕ) [NeZero n]

/-- The rotation step is positive for every nonzero index. -/
lemma two_pi_div_pos : 0 < 2 * π / n := by
  apply div_pos
  · positivity
  · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))

/-- Multiplication by `n` cancels the denominator of the rotation step. -/
lemma nat_mul_two_pi_div : (n : ℝ) * (2 * π / n) = 2 * π := by
  field_simp [NeZero.ne n]

/-- The opening of the dihedral sector is at most `π`. -/
lemma pi_div_nat_le_pi : π / n ≤ π := by
  have hn : 1 ≤ (n : ℝ) := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne n)
  exact div_le_self pi_pos.le hn

/-- Evaluate `angleHom` on an integer representative of a `ZMod` index. -/
lemma angleHom_intCast (j : ℤ) :
    angleHom n (j : ZMod n) =
      (((2 * π / n) * (j : ℝ) : ℝ) : Real.Angle) := by
  simp [angleHom, ZMod.lift_coe]

/-- A dihedral rotation adds its angle to the principal argument modulo `2π`. -/
lemma arg_action_r_coe (j : ZMod n) {z : ℂ} (hz : z ≠ 0) :
    (Complex.arg (action n (.r j) z) : Real.Angle) =
      angleHom n j + Complex.arg z := by
  change (Complex.arg (rotation n j z) : Real.Angle) = _
  rw [rotation, _root_.rotation_apply,
    Complex.arg_mul_coe_angle (Circle.coe_ne_zero _) hz,
    Real.Angle.arg_toCircle]

/-- A dihedral reflection conjugates and then rotates the principal argument. -/
lemma arg_action_sr_coe (j : ZMod n) {z : ℂ} (hz : z ≠ 0) :
    (Complex.arg (action n (.sr j) z) : Real.Angle) =
      angleHom n (-j) - Complex.arg z := by
  have hconj : starRingEnd ℂ z ≠ 0 := by
    intro h
    apply hz
    apply (starRingEnd ℂ).injective
    simpa using h
  change (Complex.arg (rotation n (-j) (starRingEnd ℂ z)) : Real.Angle) = _
  rw [rotation, _root_.rotation_apply,
    Complex.arg_mul_coe_angle (Circle.coe_ne_zero _) hconj,
    Real.Angle.arg_toCircle, Complex.arg_conj_coe_angle, sub_eq_add_neg]

/-- The dihedral action preserves the property of being nonzero. -/
lemma action_ne_zero (g : DihedralGroup n) {z : ℂ} (hz : z ≠ 0) :
    action n g z ≠ 0 := by
  intro h
  apply hz
  apply (action n g).injective
  simpa using h

/-- Two points in an interval of width one half-step cannot differ by a
nonzero integral number of steps. -/
lemma eq_of_sub_eq_int_mul_of_mem_Icc {a b β : ℝ} (hβ : 0 < β)
    (ha : a ∈ Set.Icc 0 (β / 2)) (hb : b ∈ Set.Icc 0 (β / 2))
    (m : ℤ) (h : b - a = (m : ℝ) * β) : a = b := by
  have hm : m = 0 := by
    apply IsStrictOrderedRing.int_eq_of_mul_mem_Ioo hβ (m := 0)
    norm_num
    rw [mul_comm β (m : ℝ), ← h]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hab : b = a := by
    apply sub_eq_zero.mp
    simpa [hm] using h
  exact hab.symm

/-- If two points in an interval of width one half-step have a sum equal to an
integral number of steps, they are both at the lower wall or both at the upper
wall. -/
lemma eq_of_add_eq_int_mul_of_mem_Icc {a b β : ℝ} (hβ : 0 < β)
    (ha : a ∈ Set.Icc 0 (β / 2)) (hb : b ∈ Set.Icc 0 (β / 2))
    (m : ℤ) (h : a + b = (m : ℝ) * β) : a = b := by
  have hm0r : (0 : ℝ) ≤ (m : ℝ) := by
    apply le_of_mul_le_mul_right (a := β) ?_ hβ
    rw [zero_mul, ← h]
    exact add_nonneg ha.1 hb.1
  have hm1r : (m : ℝ) ≤ 1 := by
    apply le_of_mul_le_mul_right (a := β) ?_ hβ
    rw [one_mul, ← h]
    linarith [ha.2, hb.2]
  have hm0 : 0 ≤ m := by exact_mod_cast hm0r
  have hm1 : m ≤ 1 := by exact_mod_cast hm1r
  have hm : m = 0 ∨ m = 1 := by omega
  rcases hm with rfl | rfl
  · have hab : a + b = 0 := by simpa using h
    have ha0 : a = 0 := by linarith [ha.1, hb.1]
    have hb0 : b = 0 := by linarith [ha.1, hb.1]
    rw [ha0, hb0]
  · have hab : a + b = β := by simpa using h
    linarith [ha.2, hb.2]

/-- A rotational angle relation between two sector arguments is trivial. -/
lemma eq_of_coe_eq_add_angleHom {a b : ℝ}
    (ha : a ∈ Set.Icc 0 (π / n)) (hb : b ∈ Set.Icc 0 (π / n))
    (j : ZMod n)
    (h : (b : Real.Angle) = (a : Real.Angle) + angleHom n j) : a = b := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective j
  rw [angleHom_intCast] at h
  change (b : Real.Angle) =
    ((a + (2 * π / n) * (j : ℝ) : ℝ) : Real.Angle) at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  let m : ℤ := j + (n : ℤ) * k
  have hreal : b - a = (m : ℝ) * (2 * π / n) := by
    calc
      b - a = (2 * π / n) * (j : ℝ) + 2 * π * (k : ℝ) := by
        linarith [hk]
      _ = (2 * π / n) * (j : ℝ) + ((n : ℝ) * (2 * π / n)) * (k : ℝ) := by
        rw [nat_mul_two_pi_div n]
      _ = (m : ℝ) * (2 * π / n) := by
        dsimp [m]
        push_cast
        ring
  have hhalf : (2 * π / n) / 2 = π / n := by ring
  have ha' : a ∈ Set.Icc 0 ((2 * π / n) / 2) := by rwa [hhalf]
  have hb' : b ∈ Set.Icc 0 ((2 * π / n) / 2) := by rwa [hhalf]
  exact eq_of_sub_eq_int_mul_of_mem_Icc (two_pi_div_pos n) ha' hb' m hreal

/-- A reflected angle relation between two sector arguments holds only at a
wall, and in either case the two arguments agree. -/
lemma eq_of_coe_eq_neg_add_angleHom {a b : ℝ}
    (ha : a ∈ Set.Icc 0 (π / n)) (hb : b ∈ Set.Icc 0 (π / n))
    (j : ZMod n)
    (h : (b : Real.Angle) = -(a : Real.Angle) + angleHom n j) : a = b := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective j
  rw [angleHom_intCast] at h
  change (b : Real.Angle) =
    ((-a + (2 * π / n) * (j : ℝ) : ℝ) : Real.Angle) at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  let m : ℤ := j + (n : ℤ) * k
  have hreal : a + b = (m : ℝ) * (2 * π / n) := by
    calc
      a + b = (2 * π / n) * (j : ℝ) + 2 * π * (k : ℝ) := by
        linarith [hk]
      _ = (2 * π / n) * (j : ℝ) + ((n : ℝ) * (2 * π / n)) * (k : ℝ) := by
        rw [nat_mul_two_pi_div n]
      _ = (m : ℝ) * (2 * π / n) := by
        dsimp [m]
        push_cast
        ring
  have hhalf : (2 * π / n) / 2 = π / n := by ring
  have ha' : a ∈ Set.Icc 0 ((2 * π / n) / 2) := by rwa [hhalf]
  have hb' : b ∈ Set.Icc 0 ((2 * π / n) / 2) := by rwa [hhalf]
  exact eq_of_add_eq_int_mul_of_mem_Icc (two_pi_div_pos n) ha' hb' m hreal

/-- A point whose argument modulo `2π` is represented by a number in the
sector belongs to the sector. -/
lemma mem_wedge_of_arg_eq {z : ℂ} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ π / n)
    (h : (Complex.arg z : Real.Angle) = (s : Real.Angle)) : z ∈ wedge n := by
  have hsReal : (s : Real.Angle).toReal = s :=
    Real.Angle.toReal_coe_eq_self_iff.mpr
      ⟨by linarith [Real.pi_pos, hs0], hs.trans (pi_div_nat_le_pi n)⟩
  have harg : Complex.arg z = s := by
    have h' := Complex.arg_coe_angle_eq_iff_eq_toReal.mp h
    rwa [hsReal] at h'
  refine Or.inr ⟨?_, ?_⟩
  · simpa [harg] using hs0
  · simpa [harg] using hs

/-- Every nonzero point has a dihedral image in the closed sector. -/
lemma exists_action_mem_wedge (z : ℂ) (hz : z ≠ 0) :
    ∃ w : ℂ, w ∈ wedge n ∧ ∃ g : DihedralGroup n, action n g z = w := by
  let β : ℝ := 2 * π / n
  have hβ : 0 < β := by
    dsimp [β]
    exact two_pi_div_pos n
  let k : ℤ := toIocDiv hβ 0 (Complex.arg z)
  let t : ℝ := toIocMod hβ 0 (Complex.arg z)
  have ht : t ∈ Set.Ioc (0 : ℝ) β := by
    dsimp [t]
    simpa using (toIocMod_mem_Ioc hβ (0 : ℝ) (Complex.arg z))
  have hkt : t + k • β = Complex.arg z := by
    dsimp [t, k]
    exact toIocMod_add_toIocDiv_zsmul hβ (0 : ℝ) (Complex.arg z)
  by_cases htα : t ≤ π / n
  · let g : DihedralGroup n := .r (-(k : ZMod n))
    have hphase : (Complex.arg (action n g z) : Real.Angle) =
        (t : Real.Angle) := by
      dsimp [g]
      rw [arg_action_r_coe n _ hz, map_neg, angleHom_intCast]
      have hr : -(β * (k : ℝ)) + Complex.arg z = t := by
        rw [zsmul_eq_mul] at hkt
        linarith
      exact congrArg (fun x : ℝ => (x : Real.Angle)) hr
    exact ⟨action n g z,
      mem_wedge_of_arg_eq n ht.1.le htα hphase,
      ⟨g, rfl⟩⟩
  · let g : DihedralGroup n := .sr (((-(k + 1) : ℤ) : ZMod n))
    have hphase : (Complex.arg (action n g z) : Real.Angle) =
        ((β - t : ℝ) : Real.Angle) := by
      dsimp [g]
      rw [arg_action_sr_coe n _ hz]
      rw [show -(((-(k + 1) : ℤ) : ZMod n)) = ((k + 1 : ℤ) : ZMod n) by simp]
      rw [angleHom_intCast]
      have hr : β * ((k + 1 : ℤ) : ℝ) - Complex.arg z = β - t := by
        dsimp [β]
        push_cast
        rw [zsmul_eq_mul] at hkt
        dsimp [β] at hkt
        linarith
      exact congrArg (fun x : ℝ => (x : Real.Angle)) hr
    have hs0 : 0 ≤ β - t := sub_nonneg.mpr ht.2
    have htα' : π / n < t := lt_of_not_ge htα
    have hsα : β - t ≤ π / n := by
      have hβα : β = 2 * (π / n) := by
        dsimp [β]
        ring
      linarith
    exact ⟨action n g z,
      mem_wedge_of_arg_eq n hs0 hsα hphase,
      ⟨g, rfl⟩⟩

/-- Two sector points in the same dihedral orbit coincide. -/
lemma eq_of_mem_wedge_of_action {a b : ℂ}
    (ha : a ∈ wedge n) (hb : b ∈ wedge n)
    (g : DihedralGroup n) (h : action n g a = b) : a = b := by
  by_cases ha0 : a = 0
  · subst a
    simpa using h
  have hb0 : b ≠ 0 := by
    rw [← h]
    exact action_ne_zero n g ha0
  have haI : Complex.arg a ∈ Set.Icc 0 (π / n) := by
    rcases ha with ha | ha
    · exact (ha0 ha).elim
    · exact ha
  have hbI : Complex.arg b ∈ Set.Icc 0 (π / n) := by
    rcases hb with hb | hb
    · exact (hb0 hb).elim
    · exact hb
  have harg : Complex.arg a = Complex.arg b := by
    cases g with
    | r j =>
        apply eq_of_coe_eq_add_angleHom n haI hbI j
        have hp := arg_action_r_coe n j ha0
        rw [h] at hp
        simpa [add_comm] using hp
    | sr j =>
        apply eq_of_coe_eq_neg_add_angleHom n haI hbI (-j)
        have hp := arg_action_sr_coe n j ha0
        rw [h] at hp
        simpa [sub_eq_add_neg, add_comm] using hp
  apply Complex.ext_norm_arg
  · rw [← h]
    exact ((action n g).norm_map a).symm
  · exact harg

end DihedralPlane

end HearingTetrahedra.Wave
