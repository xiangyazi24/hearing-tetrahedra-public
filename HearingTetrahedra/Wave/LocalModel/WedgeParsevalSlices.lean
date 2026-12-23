import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import HearingTetrahedra.Wave.LocalModel.HankelWedge

/-!
# The angular and axial Parseval identities

The normalized sines on an interval, the Fourier transform on the line and the sine transform on
the half line preserve the squared norm.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal FourierTransform SchwartzMap

namespace HearingTetrahedra.Wave.LocalModel

/-- The Plancherel identity for the Fourier integral of an integrable and square integrable
function on the line. -/
theorem lintegral_enorm_sq_fourierIntegral {u : ℝ → ℂ} (h1 : Integrable u)
    (h2 : MemLp u 2 volume) :
    (∫⁻ ξ, ‖𝓕 u ξ‖ₑ ^ 2) = ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  set U : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp u with hU
  set w : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 U with hw
  have hcont : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1
  have hae : (w : ℝ → ℂ) =ᵐ[volume] 𝓕 u := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp w).locallyIntegrable (by norm_num)) hcont.locallyIntegrable fun g hg hgc => ?_
    have hgC : ContDiff ℝ (⊤ : ℕ∞) fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
    have hgCc : HasCompactSupport fun x => (g x : ℂ) :=
      hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    set φ : 𝓢(ℝ, ℂ) := hgCc.toSchwartzMap hgC with hφ
    have hd := congrArg (fun T => T φ) (Lp.fourier_toTemperedDistribution_eq U)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hd
    have hl : (∫ x, (𝓕 φ) x • (U : ℝ → ℂ) x) = ∫ x, (𝓕 (φ : ℝ → ℂ)) x • u x := by
      refine integral_congr_ae ?_
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hU, hx, SchwartzMap.fourier_coe]
    have hr : (∫ x, (𝓕 (φ : ℝ → ℂ)) x • u x) = ∫ x, (φ : ℝ → ℂ) x • (𝓕 u) x :=
      by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        (μ := volume) (ν := volume) Real.continuous_fourierChar
        (by exact continuous_inner) φ.integrable h1
      rw [flip_innerₗ] at h
      exact h
    rw [hl, hr] at hd
    have e (v : ℝ → ℂ) : (∫ x, g x • v x) = ∫ x, (φ : ℝ → ℂ) x • v x := by
      congr 1
    rw [e, e]
    exact hd.symm
  have he : eLpNorm (𝓕 u) 2 volume = eLpNorm u 2 volume := by
    have hn : ‖w‖ = ‖U‖ := Lp.norm_fourier_eq U
    rw [Lp.norm_def, Lp.norm_def] at hn
    rw [← eLpNorm_congr_ae hae, ← eLpNorm_congr_ae (μ := volume) (p := 2) h2.coeFn_toLp]
    exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top w) (Lp.eLpNorm_ne_top U)).1 hn
  have hsq (v : ℝ → ℂ) : (∫⁻ x, ‖v x‖ₑ ^ 2) = eLpNorm v 2 volume ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := v) (p := 2) two_ne_zero
    simpa using h.symm
  rw [hsq, hsq, he]

/-- The Plancherel identity for the unitary Fourier transform in angular frequency. -/
theorem lintegral_enorm_sq_axialFourier {u : ℝ → ℂ} (h1 : Integrable u)
    (h2 : MemLp u 2 volume) :
    (∫⁻ ζ : ℝ, ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ z, Complex.exp (-(Complex.I * ((ζ * z : ℝ) : ℂ))) * u z‖ₑ ^ 2) =
      ∫⁻ z, ‖u z‖ₑ ^ 2 := by
  have hcont : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hF (ζ : ℝ) : (∫ z, Complex.exp (-(Complex.I * ((ζ * z : ℝ) : ℂ))) * u z) =
      𝓕 u ((2 * Real.pi)⁻¹ * ζ) := by
    rw [Real.fourier_eq']
    congr 1
    funext z
    have hin : inner ℝ z ((2 * Real.pi)⁻¹ * ζ) = (2 * Real.pi)⁻¹ * ζ * z := by
      simp [mul_comm]
    rw [hin, smul_eq_mul]
    congr 2
    have he : -2 * Real.pi * ((2 * Real.pi)⁻¹ * ζ * z) = -(ζ * z) := by
      field_simp
    rw [he]
    push_cast
    ring
  have hc : ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (2 * Real.pi)⁻¹ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h2π.le]
  have hscale : (∫⁻ ζ : ℝ, ‖𝓕 u ((2 * Real.pi)⁻¹ * ζ)‖ₑ ^ 2) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ ξ, ‖𝓕 u ξ‖ₑ ^ 2 := by
    have hm : Measurable fun ξ => ‖𝓕 u ξ‖ₑ ^ 2 := hcont.measurable.enorm.pow_const 2
    rw [← lintegral_map hm (measurable_const_mul _),
      Real.map_volume_mul_left (inv_ne_zero h2π.ne'), lintegral_smul_measure, inv_inv,
      abs_of_pos h2π, smul_eq_mul]
  simp only [hF, enorm_mul, mul_pow, hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 h2π.le), inv_mul_cancel₀ h2π.ne', ENNReal.ofReal_one,
    one_mul, lintegral_enorm_sq_fourierIntegral h1 h2]

private theorem lintegral_split_neg {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ x, Φ x) = ∫⁻ x in Ioi (0 : ℝ), (Φ x + Φ (-x)) := by
  have hn : (∫⁻ x in Iic (0 : ℝ), Φ x) = ∫⁻ x in Ioi (0 : ℝ), Φ (-x) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding Φ (Iic 0)
    have hp : (Neg.neg : ℝ → ℝ) ⁻¹' Iic 0 = Ici 0 := by
      ext x
      simp
    rw [hp] at h
    rw [← h]
    exact setLIntegral_congr Ioi_ae_eq_Ici.symm
  rw [← lintegral_add_compl Φ measurableSet_Ioi, compl_Ioi, hn, lintegral_add_left hΦ]

/-- The sine transform on the half line with the constant `√(2/π)` preserves the squared
norm. -/
theorem lintegral_enorm_sq_sineTransform {u : ℝ → ℂ} (hu : Continuous u)
    (hc : HasCompactSupport u) :
    (∫⁻ ζ in Ioi (0 : ℝ), ‖∫ z in Ioi (0 : ℝ),
        ((Real.sqrt (2 / Real.pi) * Real.sin (ζ * z) : ℝ) : ℂ) * u z‖ₑ ^ 2) =
      ∫⁻ z in Ioi (0 : ℝ), ‖u z‖ₑ ^ 2 := by
  have hui : Integrable u := hu.integrable_of_hasCompactSupport hc
  have hun : Integrable fun z => u (-z) := hui.comp_neg
  have hu2 : MemLp u 2 volume := hu.memLp_of_hasCompactSupport hc
  have hun2 : MemLp (fun z => u (-z)) 2 volume :=
    hu2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  set v : ℝ → ℂ := fun z => (Ioi (0 : ℝ)).indicator u z -
    (Iic (0 : ℝ)).indicator (fun z => u (-z)) z with hv
  have hvi : Integrable v :=
    (hui.indicator measurableSet_Ioi).sub (hun.indicator measurableSet_Iic)
  have hv2 : MemLp v 2 volume :=
    (hu2.indicator measurableSet_Ioi).sub (hun2.indicator measurableSet_Iic)
  have hvpos (z : ℝ) (hz : 0 < z) : v z = u z := by
    simp [hv, hz, not_le.2 hz]
  have hvneg (z : ℝ) (hz : 0 < z) : v (-z) = -u z := by
    have h1 : -z ∈ Iic (0 : ℝ) := by
      simpa using hz.le
    have h2 : -z ∉ Ioi (0 : ℝ) := by
      simpa using hz.le
    simp only [hv, indicator_of_mem h1, indicator_of_notMem h2, neg_neg, zero_sub]
  set S : ℝ → ℂ := fun ζ => ∫ z in Ioi (0 : ℝ), ((Real.sin (ζ * z) : ℝ) : ℂ) * u z with hS
  have hSm : Measurable S := by
    have h : StronglyMeasurable fun p : ℝ × ℝ => ((Real.sin (p.1 * p.2) : ℝ) : ℂ) * u p.2 :=
      (by fun_prop : Continuous fun p : ℝ × ℝ =>
        ((Real.sin (p.1 * p.2) : ℝ) : ℂ) * u p.2).stronglyMeasurable
    exact h.integral_prod_right'.measurable
  have hSodd (ζ : ℝ) : S (-ζ) = -S ζ := by
    simp only [hS, neg_mul, Real.sin_neg, Complex.ofReal_neg, integral_neg]
  have hFv (ζ : ℝ) : (∫ z, Complex.exp (-(Complex.I * ((ζ * z : ℝ) : ℂ))) * v z) =
      (-2 * Complex.I) * S ζ := by
    set e : ℝ → ℂ := fun z => Complex.exp (-(Complex.I * ((ζ * z : ℝ) : ℂ))) with he
    have hei {w : ℝ → ℂ} (hw : Integrable w) : Integrable fun z => e z * w z := by
      refine hw.bdd_mul (c := 1) (by fun_prop) (.of_forall fun z => ?_)
      simp [he, Complex.norm_exp]
    have hneg : (∫ z in Iic (0 : ℝ), e z * v z) = ∫ z in Ioi (0 : ℝ), e (-z) * v (-z) := by
      rw [← neg_zero, ← integral_comp_neg_Iic, neg_zero]
      simp only [neg_neg]
    have hvn : Integrable fun z => v (-z) := hvi.comp_neg
    have hen : Integrable fun z => e (-z) * v (-z) := (hei hvi).comp_neg
    change (∫ z, e z * v z) = _
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) (hei hvi).integrableOn
      (hei hvi).integrableOn, hneg,
      ← integral_add hen.integrableOn (hei hvi).integrableOn]
    simp only [hS]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have h0 : 0 < z := hz
    rw [hvpos z h0, hvneg z h0, Complex.ofReal_sin, Complex.sin]
    simp only [he, mul_neg, Complex.ofReal_neg, neg_neg, Complex.ofReal_mul]
    rw [show -(Complex.I * ((ζ : ℂ) * (z : ℂ))) = -((ζ : ℂ) * z) * Complex.I by ring,
      show Complex.I * ((ζ : ℂ) * (z : ℂ)) = ((ζ : ℂ) * z) * Complex.I by ring]
    linear_combination (u z * (Complex.exp (-((ζ : ℂ) * z) * Complex.I) -
      Complex.exp (((ζ : ℂ) * z) * Complex.I))) * Complex.I_mul_I
  have hmain := lintegral_enorm_sq_axialFourier hvi hv2
  have hvsq : (∫⁻ z, ‖v z‖ₑ ^ 2) = 2 * ∫⁻ z in Ioi (0 : ℝ), ‖u z‖ₑ ^ 2 := by
    have hm : AEMeasurable v volume := hvi.aemeasurable
    have hvm : Measurable v := by
      exact (hu.measurable.indicator measurableSet_Ioi).sub
        ((hu.measurable.comp measurable_neg).indicator measurableSet_Iic)
    rw [lintegral_split_neg (hvm.enorm.pow_const 2),
      ← lintegral_const_mul _ (hu.measurable.enorm.pow_const 2)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    rw [hvpos z hz, hvneg z hz, enorm_neg, two_mul]
  have hk : ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (-2 * Complex.I)‖ₑ ^ 2 =
      ‖((Real.sqrt (2 / Real.pi) : ℝ) : ℂ)‖ₑ ^ 2 := by
    have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, norm_neg,
      Complex.norm_I, RCLike.norm_ofNat, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one, mul_pow, inv_pow, Real.sq_sqrt h2π,
      Real.sq_sqrt (by positivity)]
    field_simp
  have hsplit : (∫⁻ ζ, ‖((Real.sqrt (2 / Real.pi) : ℝ) : ℂ)‖ₑ ^ 2 * ‖S ζ‖ₑ ^ 2) =
      2 * ∫⁻ ζ in Ioi (0 : ℝ), ‖((Real.sqrt (2 / Real.pi) : ℝ) : ℂ)‖ₑ ^ 2 * ‖S ζ‖ₑ ^ 2 := by
    have hm : Measurable fun ζ => ‖((Real.sqrt (2 / Real.pi) : ℝ) : ℂ)‖ₑ ^ 2 * ‖S ζ‖ₑ ^ 2 :=
      (hSm.enorm.pow_const 2).const_mul _
    rw [lintegral_split_neg hm, ← lintegral_const_mul _ hm]
    refine lintegral_congr fun ζ => ?_
    rw [hSodd, enorm_neg, two_mul]
  have hleft : (∫⁻ ζ : ℝ, ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ z, Complex.exp (-(Complex.I * ((ζ * z : ℝ) : ℂ))) * v z‖ₑ ^ 2) =
      ∫⁻ ζ, ‖((Real.sqrt (2 / Real.pi) : ℝ) : ℂ)‖ₑ ^ 2 * ‖S ζ‖ₑ ^ 2 := by
    refine lintegral_congr fun ζ => ?_
    rw [hFv, ← mul_assoc, enorm_mul, mul_pow, hk]
  rw [hleft, hvsq, hsplit] at hmain
  have h := (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 hmain
  rw [← h]
  refine lintegral_congr fun ζ => ?_
  rw [← mul_pow, ← enorm_mul]
  simp only [hS]
  rw [← integral_const_mul]
  congr 3
  funext z
  push_cast
  ring

/-- Parseval's identity for the normalized sines `√(2/β) sin((j+1) π θ / β)` on
`(0, β)`. -/
theorem tsum_enorm_sq_wedgeSine {β : ℝ} (hβ : 0 < β) {h : ℝ → ℂ} (hh : Continuous h) :
    (∑' j : ℕ, ‖∫ θ in Ioo 0 β, (normalizedWedgeSine β j θ : ℂ) * h θ‖ₑ ^ 2) =
      ∫⁻ θ in Ioo 0 β, ‖h θ‖ₑ ^ 2 := by
  set v : ℝ → ℂ := fun x => if 0 < x then h x else -h (-x) with hv
  have hvm : Measurable v :=
    Measurable.ite measurableSet_Ioi hh.measurable (hh.comp continuous_neg).measurable.neg
  have hab : -β < β := by linarith
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -β) (b := β)).exists_bound_of_continuousOn
    hh.continuousOn
  have hvC : ∀ x ∈ Ioc (-β) β, ‖v x‖ ≤ C := by
    intro x hx
    simp only [hv]
    split
    · exact hC x ⟨hx.1.le, hx.2⟩
    · rw [norm_neg]
      exact hC (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hv2 : MemLp v 2 (volume.restrict (Ioc (-β) β)) :=
    MemLp.of_bound hvm.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono hvC)
  have hvi : IntervalIntegrable v volume (-β) β := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hv2.integrable (by norm_num)
  have hsub {w : ℝ → ℂ} (hw : IntervalIntegrable w volume (-β) β) :
      IntervalIntegrable w volume (-β) 0 ∧ IntervalIntegrable w volume 0 β := by
    refine ⟨hw.mono_set ?_, hw.mono_set ?_⟩
    all_goals
      rw [uIcc_of_le (by linarith), uIcc_of_le hab.le]
      exact Icc_subset_Icc (by linarith) (by linarith)
  have hsym {w : ℝ → ℂ} (hw : IntervalIntegrable w volume (-β) β) :
      (∫ x in (-β)..β, w x) = ∫ x in (0 : ℝ)..β, (w x + w (-x)) := by
    have hn : (∫ x in (0 : ℝ)..β, w (-x)) = ∫ x in (-β)..0, w x := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
    have hi : IntervalIntegrable (fun x => w (-x)) volume 0 β := by
      have := ((hsub hw).1.comp_sub_left 0).symm
      simpa using this
    rw [intervalIntegral.integral_add (hsub hw).2 hi, hn, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hsub hw).1 (hsub hw).2]
  have hvneg (x : ℝ) (hx : 0 < x) : v (-x) = -h x := by
    have : ¬ 0 < -x := by linarith
    simp only [hv, if_neg this, neg_neg]
  set S : ℤ → ℂ := fun n =>
    ∫ x in (0 : ℝ)..β, ((Real.sin (n * Real.pi / β * x) : ℝ) : ℂ) * h x with hS
  have hcoef (n : ℤ) : fourierCoeffOn hab v n = -(Complex.I / β) * S n := by
    have hT : β - -β = 2 * β := by ring
    set e : ℝ → ℂ := fun x => Complex.exp (-(((n : ℝ) * Real.pi / β * x : ℝ) : ℂ) * Complex.I)
      with he
    have hfe (x : ℝ) : fourier (-n) (x : AddCircle (β - -β)) = e x := by
      rw [fourier_coe_apply, he]
      congr 1
      rw [hT]
      have : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      push_cast
      field_simp
    have hev : IntervalIntegrable (fun x => e x * v x) volume (-β) β :=
      hvi.continuousOn_mul (by
        apply Continuous.continuousOn
        simp only [he]
        fun_prop)
    have hint : (∫ x in (-β)..β, e x * v x) = (-2 * Complex.I) * S n := by
      rw [hsym hev]
      simp only [hS]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_le hβ.le]
      intro x hx
      have h0 : 0 < x := hx.1
      have hvp : v x = h x := by simp only [hv, if_pos h0]
      dsimp only
      rw [hvp, hvneg x h0, Complex.ofReal_sin, Complex.sin]
      simp only [he, mul_neg, Complex.ofReal_neg, neg_neg]
      set y : ℂ := (((n : ℝ) * Real.pi / β * x : ℝ) : ℂ)
      linear_combination (h x * (Complex.exp (-y * Complex.I) -
        Complex.exp (y * Complex.I))) * Complex.I_mul_I
    rw [fourierCoeffOn_eq_integral]
    simp only [hfe, smul_eq_mul]
    rw [hint, hT, Complex.real_smul]
    have : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    push_cast
    field_simp
  have hnorm : (∫ x in (-β)..β, ‖v x‖ ^ 2) = 2 * ∫ x in (0 : ℝ)..β, ‖h x‖ ^ 2 := by
    have hw : IntervalIntegrable (fun x => ((‖v x‖ ^ 2 : ℝ) : ℂ)) volume (-β) β := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      exact (hv2.integrable_norm_pow two_ne_zero).ofReal
    have e := hsym hw
    have e2 : (∫ x in (0 : ℝ)..β, (((‖v x‖ ^ 2 : ℝ) : ℂ) + ((‖v (-x)‖ ^ 2 : ℝ) : ℂ))) =
        ∫ x in (0 : ℝ)..β, ((2 * ‖h x‖ ^ 2 : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_le hβ.le]
      intro x hx
      have h0 : 0 < x := hx.1
      have hvp : v x = h x := by simp only [hv, if_pos h0]
      dsimp only
      rw [hvp, hvneg x h0, norm_neg]
      push_cast
      ring
    rw [e2, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul] at e
    exact_mod_cast e
  have hpar := hasSum_sq_fourierCoeffOn hab hv2
  set q : ℤ → ℝ := fun n => ‖S n‖ ^ 2 / β ^ 2 with hq
  have hpar' : HasSum q (β⁻¹ * ∫ x in (0 : ℝ)..β, ‖h x‖ ^ 2) := by
    have e1 : (fun i => ‖fourierCoeffOn hab v i‖ ^ 2) = q := by
      funext i
      rw [hcoef, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg hβ.le, hq]
      ring
    have e2 : (β - -β)⁻¹ • (∫ x in (-β)..β, ‖v x‖ ^ 2) =
        β⁻¹ * ∫ x in (0 : ℝ)..β, ‖h x‖ ^ 2 := by
      rw [hnorm, smul_eq_mul]
      field_simp
      ring
    rwa [e1, e2] at hpar
  have hS0 : S 0 = 0 := by
    simp [hS]
  have hSneg (n : ℤ) : S (-n) = -S n := by
    simp only [hS, Int.cast_neg, neg_mul, neg_div, Real.sin_neg, Complex.ofReal_neg,
      intervalIntegral.integral_neg]
  have hnat : HasSum (fun n : ℕ => 2 * q n) (β⁻¹ * ∫ x in (0 : ℝ)..β, ‖h x‖ ^ 2) := by
    have h1 := hpar'.nat_add_neg
    have hq0 : q 0 = 0 := by simp [hq, hS0]
    rw [hq0, add_zero] at h1
    refine h1.congr_fun fun n => ?_
    simp only [hq, hSneg, norm_neg]
    ring
  have hshift : HasSum (fun j : ℕ => 2 * q ((j + 1 : ℕ) : ℤ))
      (β⁻¹ * ∫ x in (0 : ℝ)..β, ‖h x‖ ^ 2) := by
    refine (hasSum_nat_add_iff (f := fun n : ℕ => 2 * q n) 1).2 ?_
    have : (∑ i ∈ Finset.range 1, 2 * q (i : ℤ)) = 0 := by
      simp [hq, hS0]
    rw [this, add_zero]
    exact hnat
  have hterm (j : ℕ) : ‖∫ θ in Ioo 0 β, (normalizedWedgeSine β j θ : ℂ) * h θ‖ ^ 2 =
      β * (2 * q ((j + 1 : ℕ) : ℤ)) := by
    have e : (∫ θ in Ioo 0 β, (normalizedWedgeSine β j θ : ℂ) * h θ) =
        (Real.sqrt (2 / β) : ℂ) * S ((j + 1 : ℕ) : ℤ) := by
      simp only [hS]
      rw [intervalIntegral.integral_of_le hβ.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      congr 1
      funext θ
      unfold normalizedWedgeSine
      have : ((j : ℝ) + 1) * (Real.pi / β) * θ =
          (((j + 1 : ℕ) : ℤ) : ℝ) * Real.pi / β * θ := by
        push_cast
        ring
      rw [this, Complex.ofReal_mul, mul_assoc]
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
    simp only [hq]
    field_simp
  have hfinal : HasSum (fun j : ℕ =>
      ‖∫ θ in Ioo 0 β, (normalizedWedgeSine β j θ : ℂ) * h θ‖ ^ 2)
      (∫ θ in Ioo 0 β, ‖h θ‖ ^ 2) := by
    have h1 := hshift.mul_left β
    rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul, intervalIntegral.integral_of_le hβ.le,
      integral_Ioc_eq_integral_Ioo] at h1
    exact h1.congr_fun hterm
  have hi : IntegrableOn (fun θ => ‖h θ‖ ^ 2) (Ioo 0 β) :=
    ((hh.norm.pow 2).integrableOn_Icc (a := 0) (b := β)).mono_set Ioo_subset_Icc_self
  have he (w : ℂ) : ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hfinal.summable, hfinal.tsum_eq,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _)]

end HearingTetrahedra.Wave.LocalModel
