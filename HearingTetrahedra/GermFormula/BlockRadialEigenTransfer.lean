import HearingTetrahedra.GermFormula.BlockKernelModes
import Mathlib.Data.Nat.Choose.Sum

/-! # The exact finite radial transform on the angular eigenbasis

In the squared radial coordinate the tilted Bessel transform is triangular
on monomials. Its action on the monic eigenpolynomial is diagonal.
The proof below works coefficient by coefficient, without invoking a
normalization convention for generalized Laguerre polynomials.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real CrossMoment.OUPolynomial
open scoped BigOperators

/-- Gamma weight associated with index k in angular order m. -/
def radialWeight (m : ℝ) (k : ℕ) : ℝ := Gamma (m + k + 1)

theorem radialWeight_pos {m : ℝ} (hm : -1 < m) (k : ℕ) :
    0 < radialWeight m k :=
  Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem radialWeight_step {m : ℝ} (hm : -1 < m) (k : ℕ) :
    radialWeight m (k+1) = ((k:ℝ)+1+m) * radialWeight m k := by
  have h : 0 < m+(k:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  unfold radialWeight
  push_cast
  rw [show m+((k:ℝ)+1)+1 = (m+k+1)+1 by ring, Gamma_add_one h.ne']
  ring

/-- Weighted explicit coefficients for the monic eigenpolynomial. -/
theorem radialWeight_coefficient {m : ℝ} (hm : -1 < m) (i d : ℕ) :
    radialWeight m i * coefficient m (i+d) i =
      (-1:ℝ)^d * ((i+d).choose i:ℝ) * radialWeight m (i+d) := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    let j := i+(d+1)
    have hj : (i+1)+d = j := by dsimp [j]; omega
    have hj' : (j:ℝ) = (i:ℝ)+(d:ℝ)+1 := by dsimp [j]; push_cast; ring
    have hC := ih (i+1)
    rw [hj] at hC
    have hs := coefficient_step m j i
    rw [hj', show (i:ℝ)-((i:ℝ)+d+1) = -((d:ℝ)+1) by ring] at hs
    have hb₀ := Nat.choose_succ_right_eq j i
    rw [show j-i=d+1 by dsimp [j]; omega] at hb₀
    have hb : (j.choose (i+1):ℝ) * ((i:ℝ)+1) =
        (j.choose i:ℝ) * ((d:ℝ)+1) := by exact_mod_cast hb₀
    change radialWeight m i * coefficient m j i =
      (-1:ℝ)^(d+1) * (j.choose i:ℝ) * radialWeight m j
    apply mul_left_cancel₀ (show (d:ℝ)+1 ≠ 0 by positivity)
    calc
      ((d:ℝ)+1)*(radialWeight m i*coefficient m j i) =
          -((i:ℝ)+1)*(radialWeight m (i+1)*coefficient m j (i+1)) := by
        rw [radialWeight_step hm]
        linear_combination radialWeight m i * hs
      _ = ((d:ℝ)+1)*((-1:ℝ)^(d+1)*(j.choose i:ℝ)*radialWeight m j) := by
        rw [hC,pow_succ]
        linear_combination -((-1:ℝ)^d * radialWeight m j) * hb

/-- The ordinary Bessel transition matrix on radial powers. Here b is the
noise fraction and c is the squared contraction; both indices are physical
degrees, with the upper index written as i+v to avoid truncated powers. -/
def radialTransitionCoeff (m b c : ℝ) (i v : ℕ) : ℝ :=
  ((i+v).choose i:ℝ) * (radialWeight m (i+v) / radialWeight m i) *
    b^v * c^i

/-- Coefficient of x^i after transforming the entire eigenpolynomial
of degree i+d. Its eigenvalue on radial powers (after removing the angular
factor) is c^(i+d). -/
theorem radialTransition_eigen {m b c : ℝ} (hm : -1 < m) (hbc : b+c=1)
    (i d : ℕ) :
    (∑ v ∈ Finset.range (d+1),
      coefficient m (i+d) (i+v) * radialTransitionCoeff m b c i v) =
       c^(i+d) * coefficient m (i+d) i := by
  have hW := (radialWeight_pos hm i).ne'
  have each (v : ℕ) (hv : v ∈ Finset.range (d+1)) :
      radialWeight m i *
        (coefficient m (i+d) (i+v) * radialTransitionCoeff m b c i v) =
          (radialWeight m (i+d) * ((i+d).choose i:ℝ) * c^i) *
          (b^v * (-1:ℝ)^(d-v) * (d.choose v:ℝ)) := by
    have hv' : v ≤ d := by simpa using Finset.mem_range.mp hv
    have hj : (i+v)+(d-v) = i+d := by omega
    have hh := radialWeight_coefficient hm (i+v) (d-v)
    rw [hj] at hh
    have hc₀ := Nat.choose_mul (n:=i+d) (s:=i) (k:=i+v) (by omega)
    rw [show i+d-i = d by omega, show i+v-i = v by omega] at hc₀
    have hc : ((i+d).choose (i+v):ℝ) * ((i+v).choose i:ℝ) =
        ((i+d).choose i:ℝ) * (d.choose v:ℝ) := by exact_mod_cast hc₀
    calc
      _ = (radialWeight m (i+v) * coefficient m (i+d) (i+v)) *
          ((i+v).choose i:ℝ) * b^v * c^i := by
        unfold radialTransitionCoeff
        field_simp [hW]

      _ = _ := by
        rw [hh]
        linear_combination ((-1:ℝ)^(d-v) * radialWeight m (i+d) * b^v * c^i) * hc
  apply mul_left_cancel₀ hW
  rw [Finset.mul_sum, Finset.sum_congr rfl each, ← Finset.mul_sum,
      ← add_pow b (-1) d]
  rw [show b+(-1) = -c by linarith, neg_eq_neg_one_mul, mul_pow, pow_add]
  have hh := radialWeight_coefficient hm i d
  linear_combination -(c^i*c^d)*hh

end HearingTetrahedra.GermFormula.BlockAmplitude
