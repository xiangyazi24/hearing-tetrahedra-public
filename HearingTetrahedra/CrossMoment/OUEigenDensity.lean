import HearingTetrahedra.CrossMoment.GammaDensity
import HearingTetrahedra.CrossMoment.OUPolynomial
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Eval.SMul

/-! # Completeness of the monic radial eigenpolynomials

The algebraic statement holds for every real parameter. Only the passage
to radial L² requires the Gamma exponent to exceed minus one. -/

noncomputable section
namespace HearingTetrahedra.CrossMoment
open MeasureTheory Polynomial Set
open OUPolynomial
open scoped Polynomial

/-- The degree-indexed sequence of monic radial eigenpolynomials. -/
def radialSequence (m : ℝ) : Polynomial.Sequence ℝ where
  elems' := eigenpoly m
  degree_eq' j := by
    rw [Polynomial.degree_eq_natDegree (eigenpoly_monic m j).ne_zero, eigenpoly_natDegree]

private theorem radial_lead_unit (m : ℝ) (j : ℕ) :
    IsUnit ((radialSequence m) j).leadingCoeff := by
  change IsUnit (eigenpoly m j).leadingCoeff
  rw [show (eigenpoly m j).leadingCoeff = 1 from eigenpoly_monic m j]
  exact isUnit_one

/-- The full polynomial module is generated before taking any closure. -/
theorem eigenpoly_span (m : ℝ) :
    Submodule.span ℝ (Set.range (eigenpoly m)) = ⊤ :=
  (radialSequence m).span (radial_lead_unit m)

/-- Evaluation of each real polynomial is square integrable. -/
theorem polynomial_eval_memLp {m : ℝ} (hm : -1 < m) (p : ℝ[X]) :
    MemLp (fun x : ℝ => p.eval x) 2 (gammaWeight m) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact (gamma_monomial_mem hm n).const_smul a

/-- Polynomial evaluation modulo almost everywhere equality. This is a
linear map on the algebraic polynomial module, not a bounded map for an
unspecified polynomial norm. -/
def gammaEvalLp (m : ℝ) (hm : -1 < m) : ℝ[X] →ₗ[ℝ] Lp ℝ 2 (gammaWeight m) := by
  let f (p : ℝ[X]) : Lp ℝ 2 (gammaWeight m) := (polynomial_eval_memLp hm p).toLp _
  have h (p : ℝ[X]) : ⇑(f p) =ᵐ[gammaWeight m] (fun x => p.eval x) :=
    (polynomial_eval_memLp hm p).coeFn_toLp
  refine { toFun := f, map_add' := ?_, map_smul' := ?_ }
  · intro p q
    apply Lp.ext
    filter_upwards [h (p+q), h p, h q, Lp.coeFn_add (f p) (f q)] with x ha hp hq hs
    rw [ha,hs]
    change (p+q).eval x = f p x + f q x
    rw [Polynomial.eval_add,hp,hq]
  · intro c p
    change f (c • p) = c • f p
    apply Lp.ext
    filter_upwards [h (c • p),h p,Lp.coeFn_smul c (f p)] with x ha hp hs
    rw [ha,hs]
    change (c • p).eval x = c • f p x
    rw [Polynomial.eval_smul,hp]

/-- The representative of polynomial evaluation is its pointwise evaluation
almost everywhere. -/
theorem gammaEvalLp_ae {m : ℝ} (hm : -1 < m) (p : ℝ[X]) :
    ⇑(gammaEvalLp m hm p) =ᵐ[gammaWeight m] (fun x => p.eval x) :=
  (polynomial_eval_memLp hm p).coeFn_toLp

@[simp] theorem gammaEvalLp_X_pow {m : ℝ} (hm : -1 < m) (n : ℕ) :
    gammaEvalLp m hm (X^n) = radialMonomial m hm n := by
  apply Lp.ext
  filter_upwards [gammaEvalLp_ae hm (X^n),(gamma_monomial_mem hm n).coeFn_toLp]
    with x hp hx
  change radialMonomial m hm n x = x^n at hx
  rw [hp,hx]
  simp

/-- The monic radial eigenpolynomials have dense linear span for every
integrable Gamma exponent. No spectral assertion is being assumed. -/
theorem radial_eigenpolys_dense (m : ℝ) (hm : -1 < m) :
    (Submodule.span ℝ (Set.range (fun n => gammaEvalLp m hm (eigenpoly m n)))).topologicalClosure
      = ⊤ := by
  let F := gammaEvalLp m hm
  let K := Submodule.span ℝ (Set.range (fun n => F (eigenpoly m n)))
  have hpre : Submodule.span ℝ (Set.range (eigenpoly m)) ≤ K.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact Submodule.subset_span ⟨n,rfl⟩
  rw [eigenpoly_span] at hpre
  have hin (p : ℝ[X]) : F p ∈ K := hpre (Submodule.mem_top : p ∈ ⊤)
  have hs : Submodule.span ℝ (Set.range (radialMonomial m hm)) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    have h := hin (X^n)
    simp only [F,gammaEvalLp_X_pow] at h
    exact h
  apply top_unique
  rw [← gamma_monomials_dense m hm]
  exact Submodule.topologicalClosure_mono hs

end HearingTetrahedra.CrossMoment
