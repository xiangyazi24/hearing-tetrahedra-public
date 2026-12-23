import HearingTetrahedra.Inverse.SecondKey
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Frozen-number recovery of the assignment

Ordinary wedge values cannot equal simple-pole finite parts.  Within either form, equal frozen
numbers determine the angular cosine; on the physical angular interval this leaves only
reflection about half the opening.  The angular area formula therefore recovers the same
unordered assignment.  Repeated copies are summed with their integer row weights.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open ActiveRow AreaNormals.PairedGram Comparison
open scoped BigOperators

/-- The tangent-chart angle stored in a frozen number. -/
def frozenAngle {k : Key} : Frozen k → ℝ
  | .regular φ _ _ => φ
  | .pole φ _ _ => φ

/-- The cosine appearing in the denominator of a frozen number. -/
def frozenCosine {k : Key} (f : Frozen k) : ℝ := Real.cos (2 * k.nu * frozenAngle f)

/-- The nonintegral reciprocal opening makes the sine in `e_ν` nonzero. -/
theorem key_sin_pi_nu_ne_zero (k : Key) : Real.sin (Real.pi * k.nu) ≠ 0 := by
  intro hs
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  apply k.active n
  apply mul_left_cancel₀ Real.pi_pos.ne'
  change (n : ℝ) * Real.pi = Real.pi * (Real.pi / k.angle) at hn
  linear_combination -hn

/-- The frozen pole parameter has absolute cosine strictly below one. -/
theorem key_abs_cos_pi_nu_lt (k : Key) : |Real.cos (Real.pi * k.nu)| < 1 := by
  have hs := key_sin_pi_nu_ne_zero k
  have hne : |Real.cos (Real.pi * k.nu)| ≠ 1 := by
    intro h
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h1 | h1
    · exact hs (Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl h1))
    · exact hs (Real.sin_eq_zero_iff_cos_eq.mpr (Or.inr h1))
  exact lt_of_le_of_ne (Real.abs_cos_le_one _) hne

/-- The reciprocal opening is positive. -/
theorem key_nu_pos (k : Key) : 0 < k.nu := div_pos Real.pi_pos k.anglePos

/-- The wedge numerator is nonzero on a physical key. -/
theorem key_e_ne_zero (k : Key) : k.e ≠ 0 := by
  unfold Key.e
  exact div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (key_nu_pos k).ne') (key_sin_pi_nu_ne_zero k))
    (mul_ne_zero (by norm_num) Real.pi_pos.ne')

/-- Equal ordinary values or equal simple-pole finite parts determine the
same angular cosine; the mixed alternative is impossible. -/
theorem frozen_cos_eq_of_value_eq {k : Key} (f g : Frozen k)
    (hval : f.value = g.value) : frozenCosine f = frozenCosine g := by
  cases f with
  | regular φ hφ hden =>
      cases g with
      | regular ψ hψ hden' =>
          have heq := ordinary_value_cos_eq k.e (Real.cos (Real.pi * k.nu))
            (Real.cos (2 * k.nu * Real.arctan (Real.tan φ)))
            (Real.cos (2 * k.nu * Real.arctan (Real.tan ψ)))
            (key_e_ne_zero k) (sub_ne_zero.mp hden) (sub_ne_zero.mp hden') hval
          obtain ⟨hφ0, hφ1⟩ := abs_lt.mp hφ
          obtain ⟨hψ0, hψ1⟩ := abs_lt.mp hψ
          simpa only [frozenCosine, frozenAngle,
            Real.arctan_tan hφ0 hφ1, Real.arctan_tan hψ0 hψ1] using heq
      | pole ψ hψ hden' =>
          have hn := ordinary_not_finite_part k.e (Real.cos (Real.pi * k.nu))
            (Real.cos (2 * k.nu * Real.arctan (Real.tan φ)))
            (key_e_ne_zero k) (key_abs_cos_pi_nu_lt k)
            (Real.abs_cos_le_one _) (sub_ne_zero.mp hden)
          exact (hn hval).elim
  | pole φ hφ hden =>
      cases g with
      | regular ψ hψ hden' =>
          have hn := ordinary_not_finite_part k.e (Real.cos (Real.pi * k.nu))
            (Real.cos (2 * k.nu * Real.arctan (Real.tan ψ)))
            (key_e_ne_zero k) (key_abs_cos_pi_nu_lt k)
            (Real.abs_cos_le_one _) (sub_ne_zero.mp hden')
          exact (hn hval.symm).elim
      | pole ψ hψ hden' =>
          change Real.cos (2 * k.nu * φ) = Real.cos (2 * k.nu * ψ)
          obtain ⟨hφ0, hφ1⟩ := abs_lt.mp hφ
          obtain ⟨hψ0, hψ1⟩ := abs_lt.mp hψ
          unfold Key.den at hden hden'
          rw [Real.arctan_tan hφ0 hφ1] at hden
          rw [Real.arctan_tan hψ0 hψ1] at hden'
          linarith

/-- On the physical angular interval, equality of the denominator cosines
leaves only the identity and the reflection `φ ↦ β - φ`. -/
theorem frozen_angle_reflection {k : Key} (f g : Frozen k)
    (hf0 : 0 ≤ frozenAngle f) (hfβ : frozenAngle f ≤ k.angle)
    (hg0 : 0 ≤ frozenAngle g) (hgβ : frozenAngle g ≤ k.angle)
    (hcos : frozenCosine f = frozenCosine g) :
    frozenAngle g = frozenAngle f ∨ frozenAngle g = k.angle - frozenAngle f := by
  have hν := key_nu_pos k
  have hfπ : k.nu * frozenAngle f ≤ Real.pi := by
    calc
      k.nu * frozenAngle f ≤ k.nu * k.angle := mul_le_mul_of_nonneg_left hfβ hν.le
      _ = Real.pi := by
        dsimp [Key.nu]
        field_simp [k.anglePos.ne']
  have hgπ : k.nu * frozenAngle g ≤ Real.pi := by
    calc
      k.nu * frozenAngle g ≤ k.nu * k.angle := mul_le_mul_of_nonneg_left hgβ hν.le
      _ = Real.pi := by
        dsimp [Key.nu]
        field_simp [k.anglePos.ne']
  have hf0' : 0 ≤ 2 * k.nu * frozenAngle f := by positivity
  have hg0' : 0 ≤ 2 * k.nu * frozenAngle g := by positivity
  have hfπ' : 2 * k.nu * frozenAngle f ≤ 2 * Real.pi := by nlinarith
  have hgπ' : 2 * k.nu * frozenAngle g ≤ 2 * Real.pi := by nlinarith
  change Real.cos (2 * k.nu * frozenAngle f) = Real.cos (2 * k.nu * frozenAngle g) at hcos
  rcases cosine_eq_reflection (2 * k.nu * frozenAngle f) (2 * k.nu * frozenAngle g)
    hf0' hfπ' hg0' hgπ' hcos with h | h
  · left
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hν.ne') h
  · right
    apply mul_left_cancel₀ (a := 2 * k.nu) (mul_ne_zero (by norm_num) hν.ne')
    have hperiod : 2 * k.nu * k.angle = 2 * Real.pi := by
      calc
        2 * k.nu * k.angle = 2 * (k.nu * k.angle) := by ring
        _ = 2 * Real.pi := by
          dsimp [Key.nu]
          field_simp [k.anglePos.ne']
    linear_combination h - hperiod

/-- Equal frozen values on the physical angular domain recover the angle up
to the stated reflection. -/
theorem frozen_value_reflection {k : Key} (f g : Frozen k)
    (hf0 : 0 ≤ frozenAngle f) (hfβ : frozenAngle f ≤ k.angle)
    (hg0 : 0 ≤ frozenAngle g) (hgβ : frozenAngle g ≤ k.angle)
    (hval : f.value = g.value) :
    frozenAngle g = frozenAngle f ∨ frozenAngle g = k.angle - frozenAngle f :=
  frozen_angle_reflection f g hf0 hfβ hg0 hgβ (frozen_cos_eq_of_value_eq f g hval)

/-- The same reflection law for frozen numbers transported across an equality
of their physical keys. -/
theorem frozen_value_reflection_of_keys {k l : Key} (hkl : k = l)
    (f : Frozen k) (g : Frozen l)
    (hf0 : 0 ≤ frozenAngle f) (hfβ : frozenAngle f ≤ k.angle)
    (hg0 : 0 ≤ frozenAngle g) (hgβ : frozenAngle g ≤ l.angle)
    (hval : f.value = g.value) :
    frozenAngle g = frozenAngle f ∨ frozenAngle g = l.angle - frozenAngle f := by
  subst l
  exact frozen_value_reflection f g hf0 hfβ hg0 hgβ hval

/-- The unordered active area pair computed from an angular assignment. -/
def angularAreaPair (Q β φ : ℝ) : Multiset ℝ :=
  {Q / Real.sin β * Real.cos φ, Q / Real.sin β * Real.cos (β - φ)}

/-- Reflection of the angular assignment preserves the unordered active area
pair. -/
theorem angularAreaPair_reflection (Q β : ℝ) {φ ψ : ℝ}
    (h : ψ = φ ∨ ψ = β - φ) : angularAreaPair Q β ψ = angularAreaPair Q β φ := by
  rcases h with rfl | rfl
  · rfl
  · have hh : β - (β - φ) = φ := by ring
    simp only [angularAreaPair, hh]
    exact Multiset.pair_comm _ _

/-- Total integer row weight, retaining all repeated copies. -/
def totalWeight {ι : Type*} (I : Finset ι) (r : ι → Row) : ℕ :=
  ∑ i ∈ I, (r i).owner.weight

/-- If every copy has the same key and frozen value, the frozen aggregate is
the common value times the total integer weight and the key denominator. -/
theorem frozen_sum_constant {ι : Type*} (I : Finset ι) (r : ι → Row)
    (k : Key) (h : ℝ)
    (hkey : ∀ i ∈ I, (r i).key = k) (hfixed : ∀ i ∈ I, (r i).fixed.value = h) :
    (∑ i ∈ I, frozen (r i)) =
      (totalWeight I r : ℝ) / (k.Q * k.skew) * h := by
  have hone : ∀ i ∈ I, frozen (r i) =
      ((r i).owner.weight : ℝ) / (k.Q * k.skew) * h := by
    intro i hi
    calc
      frozen (r i) =
          ((r i).owner.weight : ℝ) / ((r i).key.Q * (r i).key.skew) *
            (r i).fixed.value := by
        simp only [frozen, Row.coeff, Slot.amplitude_eq]
      _ = ((r i).owner.weight : ℝ) / (k.Q * k.skew) * h := by
        rw [hfixed i hi, hkey i hi]
  calc
    (∑ i ∈ I, frozen (r i)) =
        ∑ i ∈ I, ((r i).owner.weight : ℝ) / (k.Q * k.skew) * h :=
      Finset.sum_congr rfl hone
    _ = (totalWeight I r : ℝ) / (k.Q * k.skew) * h := by
      simp only [totalWeight, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]

/-- Equal positive total weights and equal frozen aggregates recover the
common frozen value on each side, including arbitrarily repeated copies. -/
theorem frozen_value_of_repeated_copies {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (r : ι → Row) (p : κ → Row)
    (k : Key) (a b : ℝ)
    (hkeyI : ∀ i ∈ I, (r i).key = k) (hkeyJ : ∀ j ∈ J, (p j).key = k)
    (hfixI : ∀ i ∈ I, (r i).fixed.value = a)
    (hfixJ : ∀ j ∈ J, (p j).fixed.value = b)
    (hweight : totalWeight I r = totalWeight J p) (hpos : 0 < totalWeight I r)
    (hsum : (∑ i ∈ I, frozen (r i)) = ∑ j ∈ J, frozen (p j)) : a = b := by
  rw [frozen_sum_constant I r k a hkeyI hfixI,
    frozen_sum_constant J p k b hkeyJ hfixJ, ← hweight] at hsum
  have hw : 0 < (totalWeight I r : ℝ) := by exact_mod_cast hpos
  have hfac : 0 < (totalWeight I r : ℝ) / (k.Q * k.skew) :=
    div_pos hw k.denominator_pos
  exact mul_left_cancel₀ hfac.ne' hsum

end HearingTetrahedra.Inverse
