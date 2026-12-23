import HearingTetrahedra.GermFormula.BlockRadialPoisson

/-! # Integration of every radial Bessel monomial

The moment shift is performed in the Gamma exponent before cancelling any
normalization. Tonelli is justified by the exact positive Poisson moment,
not by a formal interchange of differentiated asymptotic expansions.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory Filter
open scoped BigOperators ENNReal

/-- Positive unnormalised integrand of the radial Bessel monomial moment. -/
def radialMonomialTerm (m h b : ℝ) (j n : ℕ) (x : ℝ) : ℝ :=
  (h^n/((n.factorial:ℝ)*radialWeight m n)) *
    (x^(m+(n+j:ℕ)) * exp (-(b*x)))

private theorem integrable_radialMonomialTerm {m b : ℝ} (hm : -1 < m)
    (hb : 0<b) (h : ℝ) (j n : ℕ) :
    IntegrableOn (radialMonomialTerm m h b j n) (Ioi (0:ℝ)) := by
  have h₀ : -1 < m+(n+j:ℕ) := by linarith [Nat.cast_nonneg (α:=ℝ) (n+j)]
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow h₀ (by norm_num : (0:ℝ)<1) hb
  unfold radialMonomialTerm
  simpa only [IntegrableOn,neg_mul,Real.rpow_one] using
    H.const_mul (h^n/((n.factorial:ℝ)*radialWeight m n))

theorem integral_radialMonomialTerm {m b : ℝ} (hm : -1 < m) (hb : 0 < b)
    (h : ℝ) (j n : ℕ) :
    (∫ x in Ioi (0:ℝ), radialMonomialTerm m h b j n x) =
      (1/b)^(m+j+1) * ((h/b)^n/(n.factorial:ℝ) *
        (radialWeight m (n+j)/radialWeight m n)) := by
  have ha : 0 < m+(n+j:ℕ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (n+j)]
  have hb' := one_div_pos.mpr hb
  have hh : m+(n+j:ℕ)+1 = (m+(j:ℝ)+1)+(n:ℝ) := by push_cast; ring
  have hp : (1/b)^(m+(n+j:ℕ)+1) = (1/b)^(m+j+1)*(1/b)^n := by
    rw [hh,rpow_add hb',rpow_natCast]
  have HI := integral_rpow_mul_exp_neg_mul_Ioi ha hb
  rw [show m+(n+j:ℕ)+1-1 = m+(n+j:ℕ) by ring] at HI
  unfold radialMonomialTerm
  rw [integral_const_mul,HI,hp]
  change _ = (1/b)^(m+j+1) * ((h/b)^n/(n.factorial:ℝ) *
    (Gamma (m+(n+j:ℕ)+1)/radialWeight m n))
  simp only [div_pow,one_pow]
  field_simp [hb.ne',Nat.factorial_ne_zero,(radialWeight_pos hm n).ne']

/-- Complete scalar Bessel transform of a monomial. This is the area-measure
radial integral after extracting the angular factor and the Gaussian at
the initial endpoint. -/
theorem radialBesselMonomial {m h b : ℝ} (hm : -1 < m) (hh : 0 ≤ h)
    (hb : 0 < b) (j : ℕ) :
    (∫ x in Ioi (0:ℝ), ∑' n : ℕ, radialMonomialTerm m h b j n x) =
      (1/b)^(m+j+1) * (exp (h/b) * ∑ k ∈ Finset.range (j+1),
        (j.choose k:ℝ) * (radialWeight m j/radialWeight m k) * (h/b)^k) := by
  let nu := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let c := (1/b)^(m+j+1)
  have H := (radialPoissonMoment hm (h/b) j).mul_left c
  have hterm (n : ℕ) : (∫ x, ‖radialMonomialTerm m h b j n x‖ ∂nu) =
      c * ((h/b)^n/(n.factorial:ℝ) * (radialWeight m (n+j)/radialWeight m n)) := by
    rw [← integral_radialMonomialTerm hm hb h j n]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    have hx' : 0 < x := hx
    have hw := radialWeight_pos hm n
    apply Real.norm_of_nonneg
    unfold radialMonomialTerm
    positivity
  have hs : Summable (fun n : ℕ => ∫ x, ‖radialMonomialTerm m h b j n x‖ ∂nu) := by
    simp_rw [hterm]
    exact H.summable
  have ht := hasSum_integral_of_summable_integral_norm (μ:=nu)
    (fun n => integrable_radialMonomialTerm hm hb h j n) hs
  exact ht.unique (by simpa only [nu,c,integral_radialMonomialTerm hm hb] using H)

end HearingTetrahedra.GermFormula.BlockAmplitude
