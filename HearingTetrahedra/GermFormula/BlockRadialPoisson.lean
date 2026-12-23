import HearingTetrahedra.GermFormula.BlockRadialEigenTransfer
import Mathlib.RingTheory.Binomial

/-! # Factorial moments of the radial Bessel transform

The finite Vandermonde expansion is applied before summing over the Bessel
index.  It is valid for nonintegral angular orders. Each remaining infinite
sum is an exactly shifted exponential series.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory Filter
open scoped BigOperators

/-- A generalized binomial coefficient between two consecutive radial
indices is exactly their Gamma ratio divided by the gap factorial. -/
theorem gamma_binomial {m : ℝ} (hm : -1 < m) (i d : ℕ) :
    (d.factorial:ℝ) * Ring.choose (m+(i+d:ℕ)) d * radialWeight m i =
      radialWeight m (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let r := m+(i+(d+1):ℕ)
    have h1 := Ring.choose_smul_choose r (n:=d+1) (k:=1) (by omega)
    have hsub : r-1 = m+(i+d:ℕ) := by dsimp [r]; push_cast; ring
    simp only [Nat.choose_one_right,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      Ring.choose_one_right,Nat.add_sub_cancel,hsub] at h1
    have hrad : radialWeight m (i+(d+1)) = r * radialWeight m (i+d) := by
      rw [show i+(d+1)=(i+d)+1 by omega,radialWeight_step hm]
      dsimp [r]; push_cast; ring
    rw [hrad,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← ih]
    change (((d:ℝ)+1)*(d.factorial:ℝ))*Ring.choose r (d+1)*radialWeight m i = _
    push_cast at h1 ⊢
    simp only [← add_assoc] at h1 ⊢
    linear_combination ((d.factorial:ℝ)*radialWeight m i)*h1

/-- Exact polynomial factor of the j-th radial moment, in a Newton basis
indexed by the Bessel series order. -/
theorem radialVandermonde {m : ℝ} (hm : -1 < m) (n j : ℕ) :
    radialWeight m (n+j) / radialWeight m n =
      ∑ k ∈ Finset.range (j+1), (n.choose k:ℝ) *
        ((j.choose k:ℝ)*(k.factorial:ℝ)*radialWeight m j/radialWeight m k) := by
  have hN := (radialWeight_pos hm n).ne'
  have hj := gamma_binomial hm n j
  have hv := Ring.add_choose_eq (r:=(n:ℝ)) (s:=m+(j:ℝ)) j (Commute.all _ _)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => Ring.choose (n:ℝ) a * Ring.choose (m+(j:ℝ)) b)] at hv
  simp only [Ring.choose_natCast] at hv
  have harg : m + (n+j:ℕ) = (n:ℝ)+(m+(j:ℝ)) := by push_cast; ring
  rw [harg,hv] at hj
  calc
    _ = (j.factorial:ℝ) * ∑ k ∈ Finset.range (j+1), (n.choose k:ℝ) *
        Ring.choose (m+(j:ℝ)) (j-k) := by apply (div_eq_iff hN).mpr; exact hj.symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkj : k ≤ j := by simpa using Finset.mem_range.mp hk
      have hjk : k+(j-k)=j := by omega
      have hR := gamma_binomial hm k (j-k)
      rw [hjk] at hR
      have hfac : (j.choose k:ℝ)*(k.factorial:ℝ)*((j-k).factorial:ℝ) =
          (j.factorial:ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
      rw [← hfac,← hR]
      field_simp [(radialWeight_pos hm k).ne']

/-- The factorially weighted binomial term in a Poisson series. -/
theorem poisson_choose_hasSum (a : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (a^n/(n.factorial:ℝ))*(n.choose k:ℝ))
      ((a^k/(k.factorial:ℝ))*exp a) := by
  let f := fun n : ℕ => (a^n/(n.factorial:ℝ))*(n.choose k:ℝ)
  have he : HasSum (fun n : ℕ => a^n/(n.factorial:ℝ)) (exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hz : ∑ i ∈ Finset.range k, f i = 0 := Finset.sum_eq_zero (fun i hi => by
    simp [f,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)])
  apply (hasSum_nat_add_iff' (f:=f) k).mp
  rw [hz,sub_zero]
  apply (he.mul_left (a^k/(k.factorial:ℝ))).congr_fun
  intro n
  have hfac : ((n+k).choose k:ℝ)*(n.factorial:ℝ)*(k.factorial:ℝ) =
      ((n+k).factorial:ℝ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
  have hc : ((n+k).choose k:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ n+k)).ne'
  dsimp only [f]
  rw [pow_add,← hfac]
  field_simp [hc,Nat.factorial_ne_zero]

private theorem finite_hasSum (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (h : ∀ k, HasSum (f k) (a k)) :
    HasSum (fun n => ∑ k ∈ s, f k n) (∑ k ∈ s, a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- Summing every monomial moment, without differentiating a parameter
integral or assuming that an eigenbasis series converges pointwise. -/
theorem radialPoissonMoment {m : ℝ} (hm : -1 < m) (a : ℝ) (j : ℕ) :
    HasSum (fun n : ℕ => a^n/(n.factorial:ℝ) *
      (radialWeight m (n+j)/radialWeight m n))
      (exp a * ∑ k ∈ Finset.range (j+1),
        (j.choose k:ℝ)*(radialWeight m j/radialWeight m k)*a^k) := by
  let C := fun k : ℕ => (j.choose k:ℝ)*(k.factorial:ℝ)*radialWeight m j/radialWeight m k
  let f := fun k n : ℕ => ((a^n/(n.factorial:ℝ))*(n.choose k:ℝ))*C k
  have h := finite_hasSum (Finset.range (j+1)) f
    (fun k => (a^k/(k.factorial:ℝ))*exp a*C k)
    (fun k => (poisson_choose_hasSum a k).mul_right _)
  have hout : (∑ k ∈ Finset.range (j+1), a^k/(k.factorial:ℝ)*exp a*C k) =
      exp a * ∑ k ∈ Finset.range (j+1),
        (j.choose k:ℝ)*(radialWeight m j/radialWeight m k)*a^k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [C]
    field_simp [Nat.factorial_ne_zero,(radialWeight_pos hm k).ne']
  rw [hout] at h
  apply h.congr_fun
  intro n
  rw [radialVandermonde hm n j,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold f C
  ring

end HearingTetrahedra.GermFormula.BlockAmplitude
