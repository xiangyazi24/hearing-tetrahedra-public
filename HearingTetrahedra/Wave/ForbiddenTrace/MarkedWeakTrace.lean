import HearingTetrahedra.Wave.PeriodicTrace.CutTrace
import HearingTetrahedra.Wave.PeriodicTrace.EigenModes
import Mathlib.Tactic
import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import HearingTetrahedra.Wave.ForbiddenTrace.ConicMark
import Mathlib.MeasureTheory.SpecificCodomains.ContinuousMap
import HearingTetrahedra.Wave.LocalModel.EigenRepresentation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The marked trace with the form-domain gradient

A first-order mark `h b · ∇ + c` acts on a form-domain vector through its weak
gradient. The marked Dirichlet modes of a tetrahedron are absolutely summable,
the finite cuts converge, and the marked trace does not depend on the chosen
`L²` representatives or on the chosen weak gradient. The mark is moved onto a
smooth exterior factor, and past a smooth real weight, by integration by parts
on the form domain. No pointwise derivative of a mode is used.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace ComplexConjugate
  BoundedContinuousFunction
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace

open ForbiddenArc
open PeriodicTrace LocalModel

variable {U : Opens Point} {w : Ambient ℂ} {G G' : Ambient Jet}

/-! ### Integration by parts on the form domain -/

/-- One coordinate of the weak gradient moves onto a smooth compactly supported
coefficient, which need not vanish on the boundary of the domain. -/
theorem integral_coeff_mul_gradient (hw : InForm U w G) {A : Point → ℂ}
    (hA : ContDiff ℝ ∞ A) (hAc : HasCompactSupport A) (i : Fin 3) :
    ∫ x, A x * G x i = -∫ x, fderiv ℝ A x (frame i) * w x := by
  have hdc : Continuous fun x => fderiv ℝ A x (frame i) :=
    (hA.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : HasCompactSupport fun x => fderiv ℝ A x (frame i) := hAc.fderiv_apply ℝ (frame i)
  have hP : MemLp (fun x => conj (A x) • EuclideanSpace.single i (1 : ℂ)) 2 volume :=
    ((Complex.continuous_conj.comp hA.continuous).smul
      continuous_const).memLp_of_hasCompactSupport
      (hAc.comp_left (g := fun z : ℂ => conj z • EuclideanSpace.single i (1 : ℂ)) (by simp))
  have hQ : MemLp (fun x => conj (fderiv ℝ A x (frame i))) 2 volume :=
    (Complex.continuous_conj.comp hdc).memLp_of_hasCompactSupport
      (hds.comp_left (g := fun z : ℂ => conj z) (by simp))
  have hL (H : Ambient Jet) : ⟪hP.toLp _, H⟫_ℂ = ∫ x, A x * H x i := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp] with x hx
    rw [hx, inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hR (v : Ambient ℂ) : ⟪hQ.toLp _, v⟫_ℂ = ∫ x, fderiv ℝ A x (frame i) * v x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQ.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, Complex.conj_conj, mul_comm]
  have hclosed : IsClosed {p : Ambient ℂ × Ambient Jet |
      ⟪hP.toLp _, p.2⟫_ℂ = -⟪hQ.toLp _, p.1⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_snd)
      (continuous_const.inner continuous_fst).neg
  have htest : range (fun f : 𝓓(U, ℂ) => (testLp U f, gradientLp U f)) ⊆
      {p : Ambient ℂ × Ambient Jet | ⟪hP.toLp _, p.2⟫_ℂ = -⟪hQ.toLp _, p.1⟫_ℂ} := by
    rintro _ ⟨f, rfl⟩
    change ⟪hP.toLp _, gradientLp U f⟫_ℂ = -⟪hQ.toLp _, testLp U f⟫_ℂ
    rw [hL, hR]
    have h1 : ∫ x, A x * gradientLp U f x i = ∫ x, A x * fderiv ℝ f x (frame i) := by
      apply integral_congr_ae
      filter_upwards [coeFn_gradientLp f] with x hx
      rw [hx]
      rfl
    have h2 : ∫ x, fderiv ℝ A x (frame i) * testLp U f x
        = ∫ x, fderiv ℝ A x (frame i) * f x := by
      apply integral_congr_ae
      filter_upwards [coeFn_testLp f] with x hx
      rw [hx]
    rw [h1, h2]
    have hfd : Continuous fun x => fderiv ℝ f x (frame i) :=
      (f.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := A) (g := (f : Point → ℂ)) (v := frame i)
      ((hdc.mul f.continuous).integrable_of_hasCompactSupport hds.mul_right)
      ((hA.continuous.mul hfd).integrable_of_hasCompactSupport hAc.mul_right)
      ((hA.continuous.mul f.continuous).integrable_of_hasCompactSupport hAc.mul_right)
      (fun x _ => (hA.differentiable (by simp)) x)
      (fun x _ => (f.contDiff.differentiable (by simp)) x)
  have H := closure_minimal htest hclosed hw
  change ⟪hP.toLp _, G⟫_ℂ = -⟪hQ.toLp _, w⟫_ℂ at H
  rwa [hL, hR] at H

/-- The weak gradient of a form-domain function is unique. -/
theorem gradient_ae_unique (h : InForm U w G) (h' : InForm U w G') :
    (G : Point → Jet) =ᵐ[volume] (G' : Point → Jet) := by
  have key (i : Fin 3) : ∀ᵐ x : Point, G x i - G' x i = 0 := by
    have hG : MemLp (fun x => G x i) 2 volume :=
      (EuclideanSpace.proj (𝕜 := ℂ) i).comp_memLp' (Lp.memLp G)
    have hG' : MemLp (fun x => G' x i) 2 volume :=
      (EuclideanSpace.proj (𝕜 := ℂ) i).comp_memLp' (Lp.memLp G')
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hG.sub hG').locallyIntegrable one_le_two) fun g hg hgc => ?_
    have hA : ContDiff ℝ ∞ fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
    have hAc : HasCompactSupport fun x => (g x : ℂ) :=
      hgc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
    have hAm : MemLp (fun x => (g x : ℂ)) 2 volume := hA.continuous.memLp_of_hasCompactSupport hAc
    have i1 : Integrable fun x => (g x : ℂ) * G x i := hAm.integrable_mul hG
    have i2 : Integrable fun x => (g x : ℂ) * G' x i := hAm.integrable_mul hG'
    simp only [Complex.real_smul, mul_sub]
    rw [integral_sub i1 i2, integral_coeff_mul_gradient h hA hAc i,
      integral_coeff_mul_gradient h' hA hAc i, sub_self]
  filter_upwards [ae_all_iff.2 key] with x hx
  ext i
  exact sub_eq_zero.mp (hx i)

/-! ### The mark as a bounded operator, and the completed conic mark -/

attribute [local irreducible] testLp pointwise
  HearingTetrahedra.Dirichlet.inclusion

/-! ### The marked modes of an eigenbasis -/

variable {m : ℕ}

end HearingTetrahedra.Wave.ForbiddenTrace
