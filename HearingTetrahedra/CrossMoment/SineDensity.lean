import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-! # Angular sine annihilator on a bounded wedge interval

We use an odd extension to one period and the complex Fourier basis.
The data need not be continuous, nor have prescribed endpoint values.
-/

noncomputable section
open MeasureTheory Set AddCircle
open scoped ENNReal Real

namespace HearingTetrahedra.CrossMoment.SineDensity

/-- Fourier uniqueness on a fundamental interval for unnormalized Lebesgue measure. -/
theorem interval_fourier_unique {T : ℝ} [hT : Fact (0 < T)] (a : ℝ) (F : ℝ → ℂ)
    (hF : MemLp F 2 (volume.restrict (Ioc a (a+T))))
    (hcoeff : ∀ n : ℤ, (∫ x in a..(a+T),
      fourier (-n) (x : AddCircle T) * F x) = 0) :
    F =ᵐ[volume.restrict (Ioc a (a+T))] 0 := by
  let G := AddCircle.liftIoc T a F
  have hG : MemLp G 2 (@AddCircle.haarAddCircle T hT) :=
    hF.memLp_liftIoc.haarAddCircle
  have hz (n : ℤ) : fourierCoeff (hG.toLp G) n = 0 := by
    rw [congrFun (fourierCoeff_congr_ae hG.coeFn_toLp) n,
      fourierCoeff_eq_intervalIntegral _ n a]
    have hI : (∫ x in a..(a+T), fourier (-n) (x : AddCircle T) • G x) =
        ∫ x in a..(a+T), fourier (-n) (x : AddCircle T) * F x := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le (by linarith [hT.out])] at hx
      change fourier (-n) (x : AddCircle T) * AddCircle.liftIoc T a F x = _
      rw [AddCircle.liftIoc_coe_apply hx]
    rw [hI, hcoeff n, smul_zero]
  have hs := hasSum_fourier_series_L2 (hG.toLp G)
  simp_rw [hz, zero_smul] at hs
  have hzero : hG.toLp G = 0 := hs.unique hasSum_zero
  have hrep := hG.coeFn_toLp
  rw [hzero] at hrep
  have hhaar : G =ᵐ[@AddCircle.haarAddCircle T hT] 0 :=
    hrep.symm.trans (Lp.coeFn_zero ℂ 2 _)
  have hvol : G =ᵐ[(volume : Measure (AddCircle T))] 0 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure hhaar _
  have hp := (AddCircle.measurePreserving_mk T a).quasiMeasurePreserving.ae hvol
  filter_upwards [hp, ae_restrict_mem (μ := volume)
    (measurableSet_Ioc (a := a) (b := a+T))] with x hx hm
  change AddCircle.liftIoc T a F (x : AddCircle T) = 0 at hx
  rwa [AddCircle.liftIoc_coe_apply hm] at hx

/-- Sine mode, as a real-valued scalar in the complex Hilbert space. -/
def sine (θ : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  (Real.sin (Real.pi * (n : ℝ) * x / θ) : ℂ)

private def charWave (θ : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-((Real.pi * (n : ℝ) * x / θ : ℝ) : ℂ) * Complex.I)

private theorem char_cont (θ : ℝ) (n : ℤ) : Continuous (charWave θ n) := by
  unfold charWave
  fun_prop

private theorem fourier_char {θ : ℝ} (hθ : 0 < θ) (n : ℤ) (x : ℝ) :
    fourier (-n) (x : AddCircle (2*θ)) = charWave θ n x := by
  rw [fourier_coe_apply]
  unfold charWave
  congr 1
  push_cast
  have hn : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
  field_simp [hn]

private theorem char_sub (θ : ℝ) (n : ℤ) (x : ℝ) :
    charWave θ n x - charWave θ n (-x) = (-2*Complex.I) * sine θ n x := by
  have he : Real.pi * (n : ℝ) * (-x) / θ = -(Real.pi * (n : ℝ) * x / θ) := by ring
  simp only [charWave, he, Complex.ofReal_neg, neg_neg, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, sine, Complex.ofReal_sin]
  ring

private theorem globalL2_localL1 {F : ℝ → ℂ} (h : MemLp F 2 volume) {a b : ℝ}
    (hab : a ≤ b) : IntervalIntegrable F volume a b := by
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((h.mono_measure (Measure.restrict_le_self : volume.restrict (Ioc a b) ≤ volume)).integrable
      (by norm_num))

/-- Folding one full Fourier integral: the factor is `-2i`, before Haar normalization. -/
theorem fold_odd {θ : ℝ} (hθ : 0 < θ) (n : ℤ) (F : ℝ → ℂ)
    (hF : MemLp F 2 volume) (hodd : ∀ x, F (-x) = -F x) :
    (∫ x in (-θ)..θ, charWave θ n x * F x) =
      (-2*Complex.I) * ∫ x in (0:ℝ)..θ, sine θ n x * F x := by
  let W := charWave θ n
  have hW : Continuous W := char_cont θ n
  have hp : IntervalIntegrable F volume 0 θ := globalL2_localL1 hF hθ.le
  have hm : IntervalIntegrable F volume (-θ) 0 := globalL2_localL1 hF (by linarith)
  have hplus := hp.continuousOn_mul hW.continuousOn
  have hminus := hm.continuousOn_mul hW.continuousOn
  have hback := hp.continuousOn_mul (hW.comp continuous_neg).continuousOn
  have href : (∫ x in (-θ)..0, W x * F x) = -(∫ x in (0:ℝ)..θ, W (-x) * F x) := by
    calc
      _ = ∫ x in (0:ℝ)..θ, (fun y => W y * F y) (-x) := by
        rw [intervalIntegral.integral_comp_neg (fun y => W y * F y)]; simp
      _ = ∫ x in (0:ℝ)..θ, -(W (-x) * F x) := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [hodd x, mul_neg]
      _ = _ := intervalIntegral.integral_neg
  change (∫ x in (-θ)..θ, W x * F x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hminus hplus, href]
  calc
    _ = (∫ x in (0:ℝ)..θ, W x * F x) - ∫ x in (0:ℝ)..θ, W (-x) * F x := by ring
    _ = ∫ x in (0:ℝ)..θ, W x * F x - W (-x) * F x :=
      (intervalIntegral.integral_sub hplus hback).symm
    _ = ∫ x in (0:ℝ)..θ, (-2*Complex.I) * (sine θ n x * F x) := by
      apply intervalIntegral.integral_congr
      intro x _
      show W x * F x - W (-x) * F x = -2*Complex.I*(sine θ n x * F x)
      rw [← sub_mul]; change (charWave θ n x - charWave θ n (-x)) * F x = _
      rw [char_sub]; ring
    _ = _ := intervalIntegral.integral_const_mul _ _

private theorem sine_neg (θ : ℝ) (n : ℤ) (x : ℝ) :
    sine θ (-n) x = -sine θ n x := by
  have he : Real.pi * ((-n : ℤ) : ℝ) * x / θ = -(Real.pi * (n : ℝ) * x / θ) := by
    push_cast; ring
  simp only [sine, he, Real.sin_neg, Complex.ofReal_neg]

/-- Completeness of the positive Dirichlet sine modes, in annihilator form. -/
theorem interval_sine_unique {θ : ℝ} (hθ : 0 < θ) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 θ)))
    (orth : ∀ k : ℕ, (∫ x in (0:ℝ)..θ, sine θ ((k+1 : ℕ) : ℤ) x * f x) = 0) :
    f =ᵐ[volume.restrict (Ioc 0 θ)] 0 := by
  classical
  let g := (Ioc (0:ℝ) θ).indicator f
  let F : ℝ → ℂ := fun x => g x - g (-x)
  have hg : MemLp g 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioc).2 hf
  have hF : MemLp F 2 volume := hg.sub (hg.comp_measurePreserving
    (Measure.measurePreserving_neg (volume : Measure ℝ)))
  have hodd (x : ℝ) : F (-x) = - F x := by simp [F, neg_sub]
  have hpos (x : ℝ) (hx : x ∈ Ioc 0 θ) : F x = f x := by
    have hn : -x ∉ Ioc (0:ℝ) θ := fun h => (not_lt_of_ge (neg_nonpos.mpr hx.1.le)) h.1
    simp [F, g, hx, hn]
  have hall (n : ℤ) : (∫ x in (0:ℝ)..θ, sine θ n x * f x) = 0 := by
    cases n with
    | ofNat k =>
      cases k with
      | zero => simp [sine]
      | succ k => exact orth k
    | negSucc k =>
      change (∫ x in (0:ℝ)..θ, sine θ (-((k+1 : ℕ) : ℤ)) x * f x) = 0
      simp_rw [sine_neg, neg_mul, intervalIntegral.integral_neg, orth k, neg_zero]
  have hperiod : -θ + 2*θ = θ := by ring
  let : Fact (0 < 2*θ) := ⟨by linarith⟩
  have hz := interval_fourier_unique (T := 2*θ) (-θ) F (hF.restrict _) (by
    intro n
    rw [hperiod]
    simp_rw [fourier_char hθ]
    rw [fold_odd hθ n F hF hodd]
    have hi : (∫ x in (0:ℝ)..θ, sine θ n x * F x) = ∫ x in (0:ℝ)..θ, sine θ n x * f x := by
      apply intervalIntegral.integral_congr_Ioo_of_le hθ.le
      intro x hx
      show sine θ n x * F x = sine θ n x * f x
      rw [hpos x ⟨hx.1,hx.2.le⟩]
    rw [hi, hall n, mul_zero])
  rw [hperiod] at hz
  have hsub : Ioc (0:ℝ) θ ⊆ Ioc (-θ) θ := fun x hx => ⟨by linarith [hx.1],hx.2⟩
  have hr := ae_restrict_of_ae_restrict_of_subset hsub hz
  filter_upwards [hr, ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := θ))] with x hx hm
  exact (hpos x hm).symm.trans hx

/-- Real angular data on the open interval (the side walls have zero measure). -/
theorem real_interval_sine_unique {θ : ℝ} (hθ : 0 < θ) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 θ)))
    (orth : ∀ k : ℕ, (∫ x in (0:ℝ)..θ,
      Real.sin (Real.pi * ((k+1 : ℕ) : ℝ) * x / θ) * f x) = 0) :
    f =ᵐ[volume.restrict (Ioo 0 θ)] 0 := by
  have he : volume.restrict (Ioo (0:ℝ) θ) = volume.restrict (Ioc (0:ℝ) θ) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [he] at hf ⊢
  have hfc : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Ioc (0:ℝ) θ)) := by
    apply hf.congr_norm (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.1)
    filter_upwards with x using (Complex.norm_real (f x)).symm
  have hz := interval_sine_unique hθ (fun x => (f x : ℂ)) hfc (by
    intro k
    simp only [sine, Int.cast_natCast, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal,
      orth k, Complex.ofReal_zero])
  filter_upwards [hz] with x hx
  exact_mod_cast (show (f x : ℂ) = 0 from hx)

end HearingTetrahedra.CrossMoment.SineDensity
