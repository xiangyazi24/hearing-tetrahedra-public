import HearingTetrahedra.CrossMoment.OUEigenDensity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Gamma moment integration by parts and radial orthogonality

The finite-degree flux identity is verified on each monomial by the
Gamma recurrence. No symmetry or domain assumption about the closed
Ornstein–Uhlenbeck generator or its semigroup is needed. -/

noncomputable section
namespace HearingTetrahedra.CrossMoment
open MeasureTheory Polynomial Set OUPolynomial
open scoped Polynomial

private theorem gamma_poly_integrable {m : ℝ} (hm : -1 < m) (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x) (gammaWeight m) := by
  let : IsFiniteMeasure (gammaWeight m) := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
    simpa using gammaWeight_exp (t := 0) hm zero_lt_one
  exact (polynomial_eval_memLp hm p).integrable (by norm_num)

/-- Integration on the real polynomial core of the radial Gamma measure. -/
def gammaMean (m : ℝ) (hm : -1 < m) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂(gammaWeight m)
  map_add' p q := by
    simp only [Polynomial.eval_add]
    exact integral_add (gamma_poly_integrable hm p) (gamma_poly_integrable hm q)
  map_smul' c p := by simp [Polynomial.eval_smul, smul_eq_mul, integral_const_mul]

/-- The unnormalized moments, including the total mass at n = 0. -/
theorem gammaMean_pow (m : ℝ) (hm : -1 < m) (n : ℕ) :
    gammaMean m hm (X ^ n) = Real.Gamma (m + (n:ℝ) + 1) := by
  change (∫ x, ((X:ℝ[X])^n).eval x ∂(gammaWeight m)) = _
  simp only [Polynomial.eval_pow,Polynomial.eval_X]
  rw [Real.Gamma_eq_integral (by linarith [Nat.cast_nonneg (α:=ℝ) n] :
      0 < m+(n:ℝ)+1), gammaWeight,integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hp : 0 < x := hx
  simp only [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.exp_pos _).le),
    smul_eq_mul,add_sub_cancel_right,Real.rpow_add hp,Real.rpow_natCast]
  ring

/-- The one-step moment recursion. -/
theorem gammaMean_pow_succ (m : ℝ) (hm : -1 < m) (n : ℕ) :
    gammaMean m hm (X^(n+1)) = (m+(n:ℝ)+1) * gammaMean m hm (X^n) := by
  rw [gammaMean_pow,gammaMean_pow,Nat.cast_add,Nat.cast_one,
    show m+((n:ℝ)+1)+1 = (m+n+1)+1 by ring,
    Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α:=ℝ) n] : m+(n:ℝ)+1 ≠ 0)]

private def flux (m : ℝ) (p : ℝ[X]) : ℝ[X] :=
  X * p.derivative + (C (m+1) - X) * p

private theorem flux_pow (m : ℝ) (n : ℕ) :
    flux m (X^n) = (m+(n:ℝ)+1) • X^n - X^(n+1) := by
  cases n with
  | zero => simp [flux,Polynomial.smul_eq_C_mul]
  | succ n =>
    simp only [flux,Polynomial.derivative_X_pow_succ]
    simp only [Polynomial.smul_eq_C_mul,Nat.cast_succ,map_add,map_one,pow_succ]
    ring

/-- Gamma-weighted integration by parts against any polynomial. The
endpoint cancellation is included in the Gamma recursion, valid since
the flux has weight x^(m+1) exp(-x) with m+1 positive. -/
theorem gammaMean_flux (m : ℝ) (hm : -1 < m) (p : ℝ[X]) :
    gammaMean m hm (X*p.derivative + (C (m+1)-X)*p) = 0 := by
  change gammaMean m hm (flux m p) = 0
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : flux m (p+q) = flux m p + flux m q := by
      simp only [flux,map_add]; ring
    rw [e,map_add,hp,hq,add_zero]
  | monomial n a =>
    have h0 : gammaMean m hm (flux m (X^n)) = 0 := by
      rw [flux_pow,map_sub,map_smul,smul_eq_mul,gammaMean_pow_succ,sub_self]
    have he : monomial n a = a • (X:ℝ[X])^n := by
      rw [Polynomial.smul_eq_C_mul,Polynomial.C_mul_X_pow_eq_monomial]
    have hs (q : ℝ[X]) : flux m (a • q) = a • flux m q := by
      simp only [flux,Polynomial.smul_eq_C_mul,Polynomial.derivative_C_mul]
      ring
    rw [he,hs,map_smul,h0,smul_zero]

/-- Symmetry of the differential expression on the polynomial core. -/
theorem gammaMean_radial_symmetric (m : ℝ) (hm : -1 < m) (p q : ℝ[X]) :
    gammaMean m hm (radialOp m p*q) = gammaMean m hm (p*radialOp m q) := by
  let s := p.derivative*q-p*q.derivative
  have e : radialOp m p*q - p*radialOp m q =
      (2:ℝ) • (X*s.derivative + (C (m+1)-X)*s) := by
    simp only [radialOp,s,Polynomial.derivative_sub,Polynomial.derivative_mul,
      Polynomial.smul_eq_C_mul,map_add,map_mul,map_one]
    ring
  apply sub_eq_zero.mp
  rw [← map_sub,e,map_smul,gammaMean_flux,smul_zero]

/-- Distinct radial eigenpolynomials are orthogonal, including for
noninteger and negative integrable Gamma exponents. -/
theorem gammaEigen_integral_zero (m : ℝ) (hm : -1 < m) {i j : ℕ} (hij : i ≠ j) :
    gammaMean m hm (eigenpoly m i * eigenpoly m j) = 0 := by
  let p := eigenpoly m i
  let q := eigenpoly m j
  let A := gammaMean m hm
  have hp : radialOp m p = C (-(m+2*(i:ℝ))) * p := radialOp_eigenpoly m i
  have hq : radialOp m q = C (-(m+2*(j:ℝ))) * q := radialOp_eigenpoly m j
  have h := gammaMean_radial_symmetric m hm p q
  change A (radialOp m p*q) = A (p*radialOp m q) at h
  rw [hp,hq] at h
  have e₁ (a : ℝ) : (C a*p)*q = a • (p*q) := by rw [Polynomial.smul_eq_C_mul,mul_assoc]
  have e₂ (a : ℝ) : p*(C a*q) = a • (p*q) := by rw [Polynomial.smul_eq_C_mul]; ring
  rw [e₁,e₂,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  change A (p*q) = 0
  by_contra hn
  have he := mul_right_cancel₀ hn h
  have hr : (i:ℝ) = (j:ℝ) := by linarith
  exact hij (by exact_mod_cast hr)

/-- Inner product version for the real L² evaluation classes. -/
theorem radial_eigenpolys_orthogonal (m : ℝ) (hm : -1 < m) {i j : ℕ} (hij : i ≠ j) :
    inner ℝ (gammaEvalLp m hm (eigenpoly m i)) (gammaEvalLp m hm (eigenpoly m j)) = 0 := by
  rw [L2.inner_def]
  calc
    _ = gammaMean m hm (eigenpoly m i * eigenpoly m j) := by
      change _ = ∫ x, (eigenpoly m i * eigenpoly m j).eval x ∂(gammaWeight m)
      apply integral_congr_ae
      filter_upwards [gammaEvalLp_ae hm (eigenpoly m i),gammaEvalLp_ae hm (eigenpoly m j)]
        with x hi hj
      rw [hi,hj,Polynomial.eval_mul]
      simp [RCLike.inner_apply,mul_comm]
    _ = 0 := gammaEigen_integral_zero m hm hij

end HearingTetrahedra.CrossMoment
