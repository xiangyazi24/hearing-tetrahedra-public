import HearingTetrahedra.GermFormula.BlockAngularNormalize
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Absolute convergence of the real-order angular mode series

The Gamma integral on a fixed interval provides a geometric majorant.
No Stirling formula and no estimate uniform in the opening are needed.
The same bound, with a moving interval, gives polynomial times exponential
growth in the radial argument for the square-integrable kernel sections.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory Filter

/-- A lower bound for the Gamma normalization valid for real order. -/
theorem gamma_interval_lower {m R : ℝ} (hm : 0 ≤ m) (hR : 0 < R) :
    R^m * exp (-(R+1)) ≤ Gamma (m+1) := by
  let f := fun x : ℝ => exp (-x) * x^m
  have hf : IntegrableOn f (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (show 0 < m+1 by linarith)
    simpa [f] using h
  have hs : Ioc R (R+1) ⊆ Ioi (0:ℝ) := fun x hx => hR.trans hx.1
  have hsub : (∫ x in Ioc R (R+1), f x) ≤ ∫ x in Ioi 0, f x :=
    setIntegral_mono_set hf
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
        mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt hx) _))
      (Filter.Eventually.of_forall hs)
  have hlow : (∫ x in Ioc R (R+1), R^m * exp (-(R+1))) ≤
      ∫ x in Ioc R (R+1), f x := by
    apply setIntegral_mono_on _ (hf.mono_set hs) measurableSet_Ioc
    · intro x hx
      dsimp [f]
      have h₁ := rpow_le_rpow hR.le hx.1.le hm
      have h₂ := exp_le_exp.mpr (show -(R+1) ≤ -x by linarith [hx.2])
      calc
        _ ≤ x^m * exp (-x) := mul_le_mul h₁ h₂ (exp_pos _).le (rpow_nonneg (hR.le.trans hx.1.le) _)
        _ = _ := mul_comm _ _
    · exact integrableOn_const (hs := by simp [Real.volume_Ioc])
  have hc : (∫ x in Ioc R (R+1), R^m * exp (-(R+1))) =
      R^m * exp (-(R+1)) := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith)]
    simp
  rw [hc] at hlow
  rw [Gamma_eq_integral (show 0 < m+1 by linarith)]
  exact hlow.trans (by simpa [f] using hsub)

/-- An elementary term majorant, simultaneous in the angular and radial
indices. -/
theorem regular_term_bound {m z R : ℝ} (hm : 0 ≤ m) (hz : 0<z) (hR : 0<R)
    (j : ℕ) :
    (z/2)^m * (((z/2)^2)^j / ((j.factorial:ℝ)*radialWeight m j)) ≤
      exp (R+1) * (z/(2*R))^m * ((z^2/(4*R))^j/(j.factorial:ℝ)) := by
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hG := gamma_interval_lower (show 0 ≤ m+(j:ℝ) by linarith) hR
  change R^(m+(j:ℝ))*exp (-(R+1)) ≤ radialWeight m j at hG
  have hp : 0 < R^(m+(j:ℝ))*exp (-(R+1)) := by positivity
  have hf : 0 < (j.factorial:ℝ) := by positivity
  have hden : 0 < (j.factorial:ℝ)*(R^(m+(j:ℝ))*exp (-(R+1))) :=
    mul_pos hf hp
  calc
    _ ≤ (z/2)^m * (((z/2)^2)^j /
        ((j.factorial:ℝ)*(R^(m+(j:ℝ))*exp (-(R+1))))) := by
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by linarith) _)
      exact div_le_div_of_nonneg_left (by positivity) hden
        (mul_le_mul_of_nonneg_left hG hf.le)
    _ = _ := by
      rw [rpow_add hR, rpow_natCast, exp_neg,
        show z/(2*R) = (z/2)/R by ring,
        div_rpow (by linarith : 0≤z/2) hR.le, div_pow]
      have hbase : (z/2)^2/R=z^2/(4*R) := by ring
      rw [← hbase,div_pow]
      field_simp [hR.ne', (rpow_pos_of_pos hR m).ne', hf.ne',
        (exp_pos (R+1)).ne']
      try
        have e1 : R^j*R⁻¹^j = 1 := by rw [← mul_pow,mul_inv_cancel₀ hR.ne',one_pow]
        have e2 : (1/4:ℝ)^j*4^j = 1 := by rw [← mul_pow]; norm_num
        symm
        calc _ = z^(j*2)*(R^j*R⁻¹^j)*((1/4:ℝ)^j*4^j) := by ring
          _ = _ := by rw [e1,e2,mul_one,mul_one,← pow_mul,Nat.mul_comm]

/-- The positive series defining a regular mode is bounded by an ordinary
exponential. This holds for any positive choice of the interval radius. -/
theorem regularCoefficient_bound {m z R : ℝ} (hm : 0 ≤ m) (hz : 0<z) (hR : 0<R) :
    0 ≤ regularCoefficient m z ∧
    regularCoefficient m z ≤ exp (R+1+z^2/(4*R)) * (z/(2*R))^m := by
  let f := fun j : ℕ => (z/2)^m * (((z/2)^2)^j / ((j.factorial:ℝ)*radialWeight m j))
  let b := fun j : ℕ => exp (R+1)*(z/(2*R))^m * ((z^2/(4*R))^j/(j.factorial:ℝ))
  have hb : HasSum b (exp (R+1)*(z/(2*R))^m * exp (z^2/(4*R))) := by
    have H : HasSum (fun j : ℕ => (z^2/(4*R))^j/(j.factorial:ℝ)) (exp (z^2/(4*R))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    exact H.mul_left _
  have hn (j : ℕ) : 0 ≤ f j := by
    have hw := radialWeight_pos (show -1 < m by linarith) j
    dsimp [f]; positivity
  have hs : Summable f := Summable.of_nonneg_of_le hn
    (fun j => regular_term_bound hm hz hR j) hb.summable
  have he : regularCoefficient m z = ∑' j, f j := by
    unfold regularCoefficient f
    rw [tsum_mul_left]
  rw [he]
  refine ⟨tsum_nonneg hn, ?_⟩
  calc
    _ ≤ ∑' j, b j := hs.tsum_le_tsum (fun j => regular_term_bound hm hz hR j) hb.summable
    _ = _ := by rw [hb.tsum_eq]; simp only [exp_add]; ring

end HearingTetrahedra.GermFormula.BlockAmplitude
