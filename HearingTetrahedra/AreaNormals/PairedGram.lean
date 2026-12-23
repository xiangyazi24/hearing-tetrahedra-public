import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse algebra for paired area normals

Paired products of areas for the inverse at equal multiplicity. The two exchange identities,
frozen angular values, and transverse sign are treated algebraically; the geometric slide
exclusion remains an explicit hypothesis.
-/

noncomputable section

namespace HearingTetrahedra.AreaNormals.PairedGram

/-- Squared half-sum minus the normalized resultant square. -/
def denom (x : ℝ) : ℝ := (x / 2)^2 - 1
/-- Product of the first normalized area pair in Hadamard coordinates. -/
def xprod (s p q r : ℝ) : ℝ := ((s+p)^2-(q+r)^2)/16
/-- Product of the second normalized area pair in Hadamard coordinates. -/
def yprod (s p q r : ℝ) : ℝ := ((s-p)^2-(q-r)^2)/16

/-- The exchange of the two openings gives the factored sum identity. -/
theorem exchange_sum_polynomial (s p q a b : ℝ) (hne : a ≠ b)
    (h₁ : xprod s p q a * denom (s-p) = yprod s p q b * denom (s+p))
    (h₂ : xprod s p q b * denom (s-p) = yprod s p q a * denom (s+p)) :
    (s^2+p^2-4)*(a+b)-4*s*p*q=0 := by
  have h : (a-b)*((s^2+p^2-4)*(a+b)-4*s*p*q)=0 := by
    dsimp [xprod,yprod,denom] at h₁ h₂
    linear_combination -32 * h₁ + 32 * h₂
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-- Positivity of the denominator of the exchanged sum. -/
theorem exchange_denom_pos (s p : ℝ)
    (hp : 0 < denom (s+p)) (hm : 0 < denom (s-p)) :
    0 < s^2+p^2-4 := by
  dsimp [denom] at hp hm
  nlinarith only [hp,hm]

/-- Equality of the normalized area products gives the quartic identity. -/
theorem exchange_product_polynomial (s p q a b : ℝ) (hne : a ≠ b)
    (hP : xprod s p q a * yprod s p q a =
          xprod s p q b * yprod s p q b) :
    (a+b)*(a^2+b^2-2*(s^2+p^2+q^2))+8*s*p*q=0 := by
  have h : (a-b)*((a+b)*(a^2+b^2-2*(s^2+p^2+q^2))+8*s*p*q)=0 := by
    dsimp [xprod,yprod] at hP
    linear_combination 256 * hP
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-- The two exchange identities, with all cancellations justified by positivity. -/
theorem exchange_identities (s p q a b : ℝ)
    (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (hne : a ≠ b) (hdp : 0 < denom (s+p)) (hdm : 0 < denom (s-p))
    (h₁ : xprod s p q a * denom (s-p) = yprod s p q b * denom (s+p))
    (h₂ : xprod s p q b * denom (s-p) = yprod s p q a * denom (s+p))
    (hP : xprod s p q a * yprod s p q a =
          xprod s p q b * yprod s p q b) :
    a+b=4*s*p*q/(s^2+p^2-4) ∧ a^2+b^2=8+2*q^2 := by
  have hsum := exchange_sum_polynomial s p q a b hne h₁ h₂
  have hquartic := exchange_product_polynomial s p q a b hne hP
  have hd := exchange_denom_pos s p hdp hdm
  have hij : a+b=4*s*p*q/(s^2+p^2-4) :=
    (eq_div_iff hd.ne').2 (by linear_combination hsum)
  have hpos : 0 < a+b := by
    rw [hij]
    exact div_pos (by positivity) hd
  have h : (a+b)*(a^2+b^2-(8+2*q^2))=0 := by
    linear_combination hquartic + 2*hsum
  exact ⟨hij, sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hpos.ne')⟩

/-- Strict triangle differences exclude the positive second contrast exchange. -/
theorem exchange_abs_contradiction (q a b : ℝ)
    (ha : |a| < 2) (hb : |b| < 2) (h : a^2+b^2=8+2*q^2) : False := by
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_lt.mp hb
  have ha' : 0 < (2+a)*(2-a) := mul_pos (by linarith) (by linarith)
  have hb' : 0 < (2+b)*(2-b) := mul_pos (by linarith) (by linarith)
  nlinarith only [h,ha',hb',sq_nonneg q]

/-- Equal unordered quadratic roots from the same sum and product. -/
theorem same_sum_product (u v x y : ℝ)
    (hs : u+v=x+y) (hp : u*v=x*y) :
    (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  have hz : (u-x)*(u-y)=0 := by
    linear_combination u * hs - hp
  rcases mul_eq_zero.mp hz with h | h
  · have h' := sub_eq_zero.mp h
    exact Or.inl ⟨h',by linarith only [hs,h']⟩
  · have h' := sub_eq_zero.mp h
    exact Or.inr ⟨h',by linarith only [hs,h']⟩

/-- Positive paired products determine the positive root. -/
theorem positive_root_eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : a^2=b^2) : a=b := by
  have hz : (a-b)*(a+b)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (ne_of_gt (add_pos ha hb)))

/-- Ordinary frozen values cannot coincide with a simple-pole finite part. -/
theorem ordinary_not_finite_part (e h c : ℝ) (he : e ≠ 0)
    (hh : |h| < 1) (hc : |c| ≤ 1) (hne : c ≠ h) :
    e/(c-h) ≠ e*h/(2*(1-h^2)) := by
  intro heq
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hh
  have hsq : 0 < 1-h^2 := by
    have hp : 0 < (1+h)*(1-h) := mul_pos (by linarith) (by linarith)
    nlinarith only [hp]
  have hn : 2*(1-h^2) ≠ 0 := ne_of_gt (by positivity)
  have hm := (div_eq_div_iff (sub_ne_zero.mpr hne) hn).mp heq
  have hz : e*(2-h^2-h*c)=0 := by linear_combination hm
  have hz' := (mul_eq_zero.mp hz).resolve_left he
  have hc' : |h*c| ≤ |h| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (abs_nonneg h)
  have hlt : h*c < 1 := (le_abs_self (h*c)).trans_lt (hc'.trans_lt hh)
  linarith only [hz',hsq,hlt]

/-- Ordinary frozen value equality determines the cosine. -/
theorem ordinary_value_cos_eq (e h a b : ℝ) (he : e ≠ 0)
    (ha : a ≠ h) (hb : b ≠ h) (hval : e/(a-h)=e/(b-h)) : a=b := by
  have hm := (div_eq_div_iff (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)).mp hval
  have hz : e*(b-a)=0 := by linear_combination hm
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left he)).symm

/-- Reflection about pi is the only ambiguity of cosine on a full period.
Strict antitonicity on the first half-period gives injectivity after folding
the second half-period back to the first. -/
theorem cosine_eq_reflection (x y : ℝ)
    (hx₁ : 0 ≤ x) (hx₂ : x ≤ 2*Real.pi)
    (hy₁ : 0 ≤ y) (hy₂ : y ≤ 2*Real.pi)
    (hcos : Real.cos x = Real.cos y) :
    y=x ∨ y=2*Real.pi-x := by
  have hanti := Real.strictAntiOn_cos
  have hfold (z : ℝ) : Real.cos (2*Real.pi-z)=Real.cos z := by
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
    ring
  by_cases hx : x ≤ Real.pi
  · by_cases hy : y ≤ Real.pi
    · exact Or.inl (hanti.injOn ⟨hy₁,hy⟩ ⟨hx₁,hx⟩ hcos.symm)
    · have hy' : 2*Real.pi-y ∈ Set.Icc (0:ℝ) Real.pi :=
        ⟨by linarith only [hy₂],by linarith only [lt_of_not_ge hy]⟩
      have he := hanti.injOn hy' ⟨hx₁,hx⟩
        (by rw [hfold,hcos])
      exact Or.inr (by linarith only [he])
  · have hx' : 2*Real.pi-x ∈ Set.Icc (0:ℝ) Real.pi :=
      ⟨by linarith only [hx₂],by linarith only [lt_of_not_ge hx]⟩
    by_cases hy : y ≤ Real.pi
    · exact Or.inr (hanti.injOn ⟨hy₁,hy⟩ hx'
        (by rw [hfold,hcos]))
    · have hy' : 2*Real.pi-y ∈ Set.Icc (0:ℝ) Real.pi :=
        ⟨by linarith only [hy₂],by linarith only [lt_of_not_ge hy]⟩
      have he := hanti.injOn hy' hx'
        (by rw [hfold,hfold,hcos])
      exact Or.inl (by linarith only [he])

end HearingTetrahedra.AreaNormals.PairedGram
