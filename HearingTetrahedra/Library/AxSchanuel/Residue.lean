import HearingTetrahedra.Library.AxSchanuel.Derivations
import Mathlib.Algebra.BigOperators.Field
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Residues of logarithmic differentials of rational functions

For the logarithmic differential argument in Ax, "On Schanuel's Conjectures"
(1971), we use the coefficient of `X⁻¹` in a rational function at infinity.
The coefficient for an exact derivative is zero. For a logarithmic derivative
it is the degree of the rational function. The proof below uses polynomial
division and degree bounds to obtain the resulting identity for any finite
linear combination.
-/

namespace HearingTetrahedra.AxSchanuel

open scoped Polynomial BigOperators
open Polynomial

noncomputable section

variable {k : Type*} [Field k]

/-- There exists a derivation of the rational function field fixing the
coefficient field and sending the indeterminate to one. -/
theorem exists_ratFunc_derivation (k : Type*) [Field k] :
    ∃ d : Derivation ℤ (RatFunc k) (RatFunc k),
      (∀ a : k, d (algebraMap k (RatFunc k) a) = 0) ∧ d RatFunc.X = 1 := by
  obtain ⟨d, hd⟩ := exists_fraction_derivation k (Polynomial k) (RatFunc k)
    (Polynomial.mkDerivation k 1)
  refine ⟨d.restrictScalars ℤ, fun a => d.map_algebraMap a, ?_⟩
  change d (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) = 1
  rw [hd, Polynomial.mkDerivation_X, map_one]

/-- The degree of a power of the indeterminate equals its exponent. -/
theorem ratFunc_intDegree_X_pow (n : ℕ) :
    (RatFunc.X ^ n : RatFunc k).intDegree = (n : ℤ) := by
  rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial,
    Polynomial.natDegree_X_pow]

/-- The degree of a natural power of a nonzero rational function is the degree
of the rational function multiplied by the exponent. -/
private theorem ratFunc_intDegree_pow (x : RatFunc k) (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx) hx, ih, Nat.cast_succ,
      add_mul, one_mul]

/-- Degree is a homomorphism from nonzero rational functions under multiplication
to the integer additive group, so it commutes with integer powers. -/
theorem ratFunc_intDegree_zpow (x : RatFunc k) (hx : x ≠ 0) (m : ℤ) :
    (x ^ m).intDegree = m * x.intDegree := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ratFunc_intDegree_pow x hx]
  | negSucc n =>
    rw [zpow_negSucc, RatFunc.intDegree_inv, ratFunc_intDegree_pow x hx,
      Int.negSucc_eq, Nat.cast_succ, neg_mul]

/-- The degree of a Laurent monomial in nonzero rational functions is the sum of
the degrees weighted by their integer exponents. -/
theorem ratFunc_intDegree_monomial {I : Type*} [Fintype I]
    (r : I → RatFunc k) (hr : ∀ i, r i ≠ 0) (m : I → ℤ) :
    (∏ i, r i ^ m i).intDegree = ∑ i, m i * (r i).intDegree := by
  classical
  have hprod (s : Finset I) :
      (∏ i ∈ s, r i ^ m i).intDegree = ∑ i ∈ s, m i * (r i).intDegree := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        RatFunc.intDegree_mul (zpow_ne_zero (m i) (hr i))
          (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero (m j) (hr j)),
        ratFunc_intDegree_zpow (r i) (hr i), ih]
  exact hprod Finset.univ

/-- A degree bound at infinity, allowing the zero rational function. -/
private def degreeBound (n : ℤ) (x : RatFunc k) : Prop :=
  x ≠ 0 → x.intDegree ≤ n

/-- Every bound holds for zero. -/
private theorem degreeBound_zero (n : ℤ) : degreeBound n (0 : RatFunc k) :=
  fun h => (h rfl).elim

/-- The degree bound is monotone in the bound. -/
private theorem degreeBound_mono {n m : ℤ} {x : RatFunc k}
    (hx : degreeBound n x) (hn : n ≤ m) : degreeBound m x :=
  fun h => (hx h).trans hn

/-- Rational functions with the same upper degree bound are closed under addition. -/
private theorem degreeBound_add {n : ℤ} {x y : RatFunc k}
    (hx : degreeBound n x) (hy : degreeBound n y) : degreeBound n (x + y) := by
  intro h
  by_cases hₓ : x = 0
  · subst x
    rw [zero_add] at h ⊢
    exact hy h
  by_cases hᵧ : y = 0
  · subst y
    rw [add_zero] at h ⊢
    exact hx h
  exact (RatFunc.intDegree_add_le hᵧ h).trans (max_le (hx hₓ) (hy hᵧ))

/-- Negating a rational function preserves its degree bound. -/
private theorem degreeBound_neg {n : ℤ} {x : RatFunc k}
    (hx : degreeBound n x) : degreeBound n (-x) := by
  intro h
  rw [RatFunc.intDegree_neg]
  exact hx (neg_ne_zero.mp h)

/-- Subtracting two rational functions preserves their common degree bound. -/
private theorem degreeBound_sub {n : ℤ} {x y : RatFunc k}
    (hx : degreeBound n x) (hy : degreeBound n y) : degreeBound n (x - y) := by
  rw [sub_eq_add_neg]
  exact degreeBound_add hx (degreeBound_neg hy)

/-- Degree bounds add when rational functions are multiplied. -/
private theorem degreeBound_mul {n m : ℤ} {x y : RatFunc k}
    (hx : degreeBound n x) (hy : degreeBound m y) : degreeBound (n + m) (x * y) := by
  intro h
  have hnₓ : x ≠ 0 := fun hₓ => h (by rw [hₓ, zero_mul])
  have hnᵧ : y ≠ 0 := fun hᵧ => h (by rw [hᵧ, mul_zero])
  rw [RatFunc.intDegree_mul hnₓ hnᵧ]
  exact add_le_add (hx hnₓ) (hy hnᵧ)

/-- Finite sums preserve a common degree bound. -/
private theorem degreeBound_sum {I : Type*} (s : Finset I) {n : ℤ} {f : I → RatFunc k}
    (h : ∀ i ∈ s, degreeBound n (f i)) : degreeBound n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact degreeBound_zero n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact degreeBound_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

local notation "P" => algebraMap (Polynomial k) (RatFunc k)
local notation "Ck" => algebraMap k (RatFunc k)
local notation "Xr" => (RatFunc.X : RatFunc k)

/-- Constants have degree at most zero. -/
private theorem degreeBound_const (a : k) : degreeBound 0 (Ck a) := by
  intro _
  rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_C]

/-- A constant divided by the indeterminate has degree at most minus one. -/
private theorem degreeBound_const_div_X (a : k) : degreeBound (-1) (Ck a / Xr) := by
  intro h
  have ha : Ck a ≠ 0 := fun ha => h (by rw [ha, zero_div])
  rw [RatFunc.intDegree_div ha RatFunc.X_ne_zero, RatFunc.algebraMap_eq_C,
    RatFunc.intDegree_C, RatFunc.intDegree_X]
  omega

/-- The degree of a quotient of polynomials is the difference of their degrees. -/
private theorem degreeBound_poly_div {n : ℤ} {p q : Polynomial k} (hq : q ≠ 0)
    (hpq : p ≠ 0 → (p.natDegree : ℤ) - q.natDegree ≤ n) :
    degreeBound n (P p / P q) := by
  intro h
  have hp : p ≠ 0 := fun hp => h (by rw [hp, map_zero, zero_div])
  rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp)
    (RatFunc.algebraMap_ne_zero hq), RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial]
  exact hpq hp

/-- A polynomial with nonzero derivative has degree strictly greater than its derivative. -/
private theorem derivative_degree_lt (p : Polynomial k) (hp : p.derivative ≠ 0) :
    p.derivative.natDegree < p.natDegree := by
  apply Polynomial.natDegree_lt_natDegree hp
  exact Polynomial.degree_derivative_lt (fun h => hp (by simp [h]))

variable (d : Derivation ℤ (RatFunc k) (RatFunc k))
variable (hconst : ∀ a : k, d (algebraMap k (RatFunc k) a) = 0)
variable (hX : d RatFunc.X = 1)

include hconst hX in
/-- The derivation fixing coefficients and sending the indeterminate to one
restricts to the usual polynomial derivative. -/
private theorem ratFunc_d_polynomial (p : Polynomial k) :
    d (P p) = P p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, d.map_add, hp, hq, derivative_add, map_add]
  | monomial n a =>
    rw [RatFunc.algebraMap_monomial, d.leibniz, d.leibniz_pow,
      ← RatFunc.algebraMap_eq_C, hconst, hX,
      Polynomial.derivative_monomial, RatFunc.algebraMap_monomial]
    simp only [← RatFunc.algebraMap_eq_C, map_mul, map_natCast, smul_eq_mul,
      nsmul_eq_mul, mul_zero, add_zero, mul_one]
    ring

/-- The quotient rule for a derivation expressed as a difference of two terms. -/
private theorem ratFunc_d_div (x y : RatFunc k) (hy : y ≠ 0) :
    d (x / y) = d x / y - x / y * (d y / y) := by
  rw [d.leibniz_div]
  simp only [smul_eq_mul]
  field_simp [hy]

/-- The highest-degree term cancels when subtracting the degree times a polynomial
from the indeterminate times its derivative. -/
private theorem polynomial_log_cancel (p : Polynomial k) :
    (Polynomial.X * p.derivative - Polynomial.C (p.natDegree : k) * p).degree <
      (p.natDegree : WithBot ℕ) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases m with
  | zero =>
    have hn : p.natDegree = 0 := by omega
    simp [hn]
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    by_cases h : m + 1 = p.natDegree
    · have hc : (m : k) + 1 = (p.natDegree : k) := by
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : k)) h
      rw [h, hc]
      ring
    · have hn : p.natDegree < m + 1 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn]
      simp

include hconst hX in
/-- A polynomial logarithmic derivative differs from its degree divided by the
indeterminate by terms of degree at most minus two. -/
private theorem ratFunc_polynomial_log_bound (p : Polynomial k) (hp : p ≠ 0) :
    degreeBound (-2) (d (P p) / P p - Ck (p.natDegree : k) / Xr) := by
  let q := Polynomial.X * p.derivative - Polynomial.C (p.natDegree : k) * p
  have he : d (P p) / P p - Ck (p.natDegree : k) / Xr = P q / P (Polynomial.X * p) := by
    rw [ratFunc_d_polynomial d hconst hX]
    dsimp only [q]
    rw [map_sub, map_mul, map_mul, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C]
    field_simp [RatFunc.X_ne_zero, RatFunc.algebraMap_ne_zero hp]
  rw [he]
  apply degreeBound_poly_div (mul_ne_zero Polynomial.X_ne_zero hp)
  intro hq
  have hl : q.natDegree < p.natDegree :=
    (Polynomial.natDegree_lt_iff_degree_lt hq).mpr (polynomial_log_cancel p)
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hp, Polynomial.natDegree_X]
  omega

include hconst hX in
/-- A logarithmic derivative in the rational function field has coefficient at
degree minus one given by the integer degree of the original function. -/
private theorem ratFunc_log_bound (r : RatFunc k) (hr : r ≠ 0) :
    degreeBound (-2) (d r / r - Ck (r.intDegree : k) / Xr) := by
  have hp := RatFunc.num_ne_zero hr
  have hq := RatFunc.denom_ne_zero r
  have hpr := RatFunc.algebraMap_ne_zero hp
  have hqr := RatFunc.algebraMap_ne_zero hq
  have hlog : d r / r = d (P r.num) / P r.num - d (P r.denom) / P r.denom := by
    calc
      d r / r = d (P r.num / P r.denom) / (P r.num / P r.denom) :=
        congrArg (fun z => d z / z) (RatFunc.num_div_denom r).symm
      _ = _ := by
        rw [ratFunc_d_div d _ _ hqr]
        field_simp [hpr, hqr]
  have he : d r / r - Ck (r.intDegree : k) / Xr =
      (d (P r.num) / P r.num - Ck (r.num.natDegree : k) / Xr) -
      (d (P r.denom) / P r.denom - Ck (r.denom.natDegree : k) / Xr) := by
    rw [hlog]
    simp only [RatFunc.intDegree, Int.cast_sub, Int.cast_natCast, map_sub]
    ring
  rw [he]
  exact degreeBound_sub (ratFunc_polynomial_log_bound d hconst hX r.num hp)
    (ratFunc_polynomial_log_bound d hconst hX r.denom hq)

include hconst hX in
/-- The derivative of a proper rational fraction has degree at most minus two. -/
private theorem ratFunc_d_proper (p q : Polynomial k) (hq : q ≠ 0)
    (hpq : p ≠ 0 → p.natDegree < q.natDegree) :
    degreeBound (-2) (d (P p / P q)) := by
  rw [ratFunc_d_div d _ _ (RatFunc.algebraMap_ne_zero hq),
    ratFunc_d_polynomial d hconst hX, ratFunc_d_polynomial d hconst hX]
  apply degreeBound_sub
  · apply degreeBound_poly_div hq
    intro hp'
    have hl := derivative_degree_lt p hp'
    have h := hpq (fun hp => hp' (by simp [hp]))
    omega
  · have h₁ : degreeBound (-1) (P p / P q) :=
      degreeBound_poly_div hq (fun hp => by have := hpq hp; omega)
    have h₂ : degreeBound (-1) (P q.derivative / P q) :=
      degreeBound_poly_div hq (fun hp => by have := derivative_degree_lt q hp; omega)
    exact degreeBound_mul h₁ h₂

include hconst hX in
/-- An exact derivative is the sum of a polynomial and a rational function
of degree at most minus two. -/
private theorem ratFunc_d_decomposition (w : RatFunc k) :
    ∃ p : Polynomial k, ∃ t : RatFunc k, degreeBound (-2) t ∧ d w = P p + t := by
  let p := w.num / w.denom
  let r := w.num % w.denom
  have hq := RatFunc.denom_ne_zero w
  have hqr := RatFunc.algebraMap_ne_zero hq
  have he : w = P p + P r / P w.denom := by
    have hdiv : w.denom * p + r = w.num :=
      EuclideanDomain.div_add_mod w.num w.denom
    have hdiv' := congrArg P hdiv
    rw [map_add, map_mul] at hdiv'
    calc
      w = P w.num / P w.denom := (RatFunc.num_div_denom w).symm
      _ = (P w.denom * P p + P r) / P w.denom := by rw [hdiv']
      _ = _ := by field_simp [hqr]
  refine ⟨p.derivative, d (P r / P w.denom), ?_, ?_⟩
  · apply ratFunc_d_proper d hconst hX r w.denom hq
    intro hr
    apply Polynomial.natDegree_lt_natDegree hr
    exact Polynomial.degree_mod_lt _ hq
  · calc
      d w = d (P p + P r / P w.denom) := congrArg d he
      _ = _ := by rw [d.map_add, ratFunc_d_polynomial d hconst hX]

include hconst hX in
/-- In a rational function field, a constant linear combination of logarithmic
derivatives which is an exact derivative has zero sum of the corresponding
weighted integer degrees. This is the residue identity at infinity used in Ax
(1971). -/
theorem ratFunc_logDeriv_relation {I : Type*} [Fintype I]
    (c : I → k) (r : I → RatFunc k) (hr : ∀ i, r i ≠ 0) (w : RatFunc k)
    (h : ∑ i, algebraMap k (RatFunc k) (c i) * (d (r i) / r i) = d w) :
    ∑ i, c i * ((r i).intDegree : k) = 0 := by
  let a := ∑ i, c i * ((r i).intDegree : k)
  let e := fun i => d (r i) / r i - Ck ((r i).intDegree : k) / Xr
  let s := ∑ i, Ck (c i) * e i
  have hs : degreeBound (-2) s := by
    apply degreeBound_sum
    intro i _
    exact degreeBound_mul (degreeBound_const (c i))
      (ratFunc_log_bound d hconst hX (r i) (hr i))
  have he : ∑ i, Ck (c i) * (d (r i) / r i) = Ck a / Xr + s := by
    calc
      _ = ∑ i, (Ck (c i * ((r i).intDegree : k)) / Xr + Ck (c i) * e i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [e]
        rw [map_mul]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← map_sum]
  obtain ⟨p, t, ht, hw⟩ := ratFunc_d_decomposition d hconst hX w
  have heq : Ck a / Xr + s = P p + t := he.symm.trans (h.trans hw)
  have hpoly : degreeBound (-1) (P p) := by
    have he' : P p = Ck a / Xr + s - t := by rw [heq, add_sub_cancel_right]
    rw [he']
    exact degreeBound_sub (degreeBound_add (degreeBound_const_div_X a)
      (degreeBound_mono hs (by omega))) (degreeBound_mono ht (by omega))
  have hp : P p = 0 := by
    by_contra hn
    have hl := hpoly hn
    rw [RatFunc.intDegree_polynomial] at hl
    omega
  rw [hp, zero_add] at heq
  have ha : degreeBound (-2) (Ck a / Xr) := by
    have he' : Ck a / Xr = t - s := eq_sub_of_add_eq heq
    rw [he']
    exact degreeBound_sub ht hs
  change a = 0
  by_contra hn
  have hne : Ck a ≠ 0 := fun h => hn ((FaithfulSMul.algebraMap_injective k (RatFunc k))
    (h.trans (map_zero _).symm))
  have hl := ha (div_ne_zero hne RatFunc.X_ne_zero)
  rw [RatFunc.intDegree_div hne RatFunc.X_ne_zero, RatFunc.algebraMap_eq_C,
    RatFunc.intDegree_C, RatFunc.intDegree_X] at hl
  omega

end

end HearingTetrahedra.AxSchanuel
