import HearingTetrahedra.CrossMoment.OUCartesianAction
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Identifying an off-diagonal wedge density by radial Laplace transforms

A killed trace cannot identify a pointwise kernel. The physical operator's
mode action, coupled to completeness, does identify its endpoint
density almost everywhere. The scalar Bessel--Gamma transform below is
the radial coefficient identity needed to test a proposed density.
-/

noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory Filter ProbabilityTheory
open CrossMoment
open scoped NNReal ENNReal

/-- Coefficients after the substitution x = s². The Gamma powers in
each Bessel coefficient are not discarded before radial integration. -/
def radialLaplaceTerm (m h b : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (h^j/((j.factorial:ℝ)*Gamma (m+(j:ℝ)+1))) *
    (x^(m+(j:ℝ)) * exp (-(b*x)))

private theorem radialLaplaceTerm_int {m b : ℝ} (hm : -1 < m) (hb : 0 < b) (h : ℝ) (j : ℕ) :
    IntegrableOn (radialLaplaceTerm m h b j) (Ioi (0:ℝ)) := by
  have h₀ : -1 < m+(j:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow h₀ (by norm_num : (0:ℝ)<1) hb
  unfold radialLaplaceTerm
  simpa only [IntegrableOn,neg_mul,Real.rpow_one] using
    H.const_mul (h^j/((j.factorial:ℝ)*Gamma (m+(j:ℝ)+1)))

theorem integral_radialLaplaceTerm {m b : ℝ} (hm : -1 < m) (hb : 0 < b) (h : ℝ) (j : ℕ) :
    (∫ x in Ioi (0:ℝ), radialLaplaceTerm m h b j x) =
      (1/b)^(m+1) * ((h/b)^j/(j.factorial:ℝ)) := by
  have ha : 0 < m+(j:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hG := (Gamma_pos_of_pos ha).ne'
  have hb' := one_div_pos.mpr hb
  have factor : (1/b)^(m+(j:ℝ)+1) = (1/b)^(m+1)*(1/b)^j := by
    rw [show m+(j:ℝ)+1 = (m+1)+(j:ℝ) by ring,rpow_add hb',rpow_natCast]
  unfold radialLaplaceTerm
  rw [integral_const_mul]
  have H := integral_rpow_mul_exp_neg_mul_Ioi ha hb
  rw [show m+(j:ℝ)+1-1=m+(j:ℝ) by ring] at H
  rw [H,factor]
  simp only [div_pow,one_pow]
  field_simp [hG,hb.ne',Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]

/-- Exact positive radial Bessel--Gamma Laplace transform, with all
summation/interchange justified before cancellation of the Gamma factors. -/
theorem radialBesselLaplace {m h b : ℝ} (hm : -1 < m) (hh : 0 ≤ h) (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), ∑' j : ℕ, radialLaplaceTerm m h b j x) =
      (1/b)^(m+1) * exp (h/b) := by
  have hs : HasSum (fun j : ℕ => (h/b)^j/(j.factorial:ℝ)) (exp (h/b)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  let nu := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  have hterm (j : ℕ) : (∫ x, ‖radialLaplaceTerm m h b j x‖ ∂nu) =
      (1/b)^(m+1)*((h/b)^j/(j.factorial:ℝ)) := by
    rw [← integral_radialLaplaceTerm hm hb h j]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    have hx' : 0 < x := hx
    have hga := (Gamma_pos_of_pos (show 0 < m+(j:ℝ)+1 by
      linarith [Nat.cast_nonneg (α:=ℝ) j])).le
    apply Real.norm_of_nonneg
    unfold radialLaplaceTerm
    positivity
  have hsum : Summable (fun j : ℕ => ∫ x, ‖radialLaplaceTerm m h b j x‖ ∂nu) := by
    simp_rw [hterm]
    exact (hs.mul_left _).summable
  have hTonelli := hasSum_integral_of_summable_integral_norm
    (μ := nu) (fun j => radialLaplaceTerm_int hm hb h j) hsum
  have hscalar := hs.mul_left ((1/b)^(m+1))
  exact hTonelli.unique (by simpa only [nu,integral_radialLaplaceTerm hm hb] using hscalar)

open OUProductDensity OUProductBasis OUPhysicalTrace OUPolynomial OUHalfStepTrace

/-- A density tested on the same physical one-time OU modes agrees
sectionwise with the killed kernel. No equality of diagonals or
pointwise equality on a zero-measure complement is inferred. -/
theorem kernelSection_eq_of_mode_integrals {Ω : Type*} [MeasurableSpace Ω]
    {mu : Measure Ω} [IsProbabilityMeasure mu] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B mu) (hBm : ∀ t, Measurable (B t))
    {th T : ℝ} (hth : 0 < th) (hpi : th < Real.pi) (hT : 0 < T)
    (K : PolarPoint × PolarPoint → ℝ)
    (hK : ∀ᵐ x ∂wedgeMeasure th, MemLp (fun y => K (x,y)) 2 (wedgeMeasure th))
    (hcoeff : ∀ s : ℕ × ℕ, ∀ᵐ x ∂wedgeMeasure th,
      (∫ y, K (x,y) * mode th s.1 s.2 y ∂wedgeMeasure th) =
        exp (-T*modeRate th s) * mode th s.1 s.2 x) :
    ∀ᵐ x ∂wedgeMeasure th, (fun y => K (x,y)) =ᵐ[wedgeMeasure th]
      fun y => physicalKernel th T (x,y) := by
  let : IsFiniteMeasure (gammaWeight 0) := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
    simpa using gammaWeight_exp (m:=0) (t:=0) (by norm_num) (by norm_num)
  let : IsFiniteMeasure (OUProductDensity.angle th) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hnat := half_physical_memLp hth hpi (show 0 < 2*T by positivity)
  rw [show 2*T/2=T by ring] at hnat
  have hact := OUCartesianAction.polar hB hBm hth hpi hT
  filter_upwards [hK,kernel_section_memLp hnat,ae_all_iff.mpr hcoeff,ae_all_iff.mpr hact]
    with x hx hnatx hKx hAx
  have hz := product_annihilator hth (hx.sub hnatx) (fun k j => by
    dsimp only [Pi.sub_apply]
    simp_rw [sub_mul]
    have h1 : Integrable (fun y => K (x,y) * mode th k j y) (wedgeMeasure th) :=
      hx.integrable_mul (mode_memLp hth k j)
    have h2 : Integrable (fun y => physicalKernel th T (x,y) * mode th k j y) (wedgeMeasure th) :=
      hnatx.integrable_mul (mode_memLp hth k j)
    rw [integral_sub h1 h2,hKx (k,j),hAx (k,j),sub_self])
  filter_upwards [hz] with y hy
  exact sub_eq_zero.mp hy

end HearingTetrahedra.GermFormula.BlockAmplitude
