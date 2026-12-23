import HearingTetrahedra.Wave.PeriodicTrace.WaveModels
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Regularity of the plane wave models

The plane waves of free space and their signed dihedral sums are bounded, and Plancherel's
theorem gives the square integrability of the coefficients of compactly supported functions. The
conditions on model modes therefore hold for free space and for all wedges of opening `π / n`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate ENNReal FourierTransform SchwartzMap
open HearingTetrahedra.TetraGram

namespace HearingTetrahedra.Wave.PeriodicTrace

private theorem eLpNorm_fourier {g : Point → ℂ} (hc : HasCompactSupport g)
    (hs : ContDiff ℝ ∞ g) : eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
  let f : 𝓢(Point, ℂ) := hc.toSchwartzMap hs
  have h := SchwartzMap.norm_fourier_toL2_eq f
  have h1 := Lp.norm_toLp _ (f.memLp 2 volume)
  let q : 𝓢(Point, ℂ) := 𝓕 f
  have h2 := Lp.norm_toLp _ (q.memLp 2 volume)
  have h3 : (eLpNorm q 2 volume).toReal = (eLpNorm f 2 volume).toReal := by
    rw [← h1, ← h2]
    exact h
  have h4 := (ENNReal.toReal_eq_toReal_iff' (q.memLp 2 volume).eLpNorm_ne_top
    (f.memLp 2 volume).eLpNorm_ne_top).mp h3
  have h5 : (q : Point → ℂ) = 𝓕 (f : Point → ℂ) := SchwartzMap.fourier_coe f
  rw [h5] at h4
  exact h4

/-- The Fourier transform of a square-integrable function with bounded support is square
integrable. -/
theorem memLp_fourier {u : Point → ℂ} (hu : MemLp u 2 volume) {R : ℝ}
    (hR : Function.support u ⊆ Metric.closedBall 0 R) : MemLp (𝓕 u) 2 volume := by
  let χ : ContDiffBump (0 : Point) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hχ1 (x : Point) (hx : u x ≠ 0) : χ x = 1 := by
    apply χ.one_of_mem_closedBall
    exact Metric.closedBall_subset_closedBall ((le_abs_self R).trans (by simp [χ])) (hR hx)
  have hε (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose g hgc hgs hg using fun n : ℕ =>
    hu.exist_eLpNorm_sub_le (by norm_num) (by norm_num) (hε n)
  let f (n : ℕ) (x : Point) : ℂ := (χ x : ℂ) * g n x
  have hχs : ContDiff ℝ ∞ fun x => ((χ x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hfs (n) : ContDiff ℝ ∞ (f n) := hχs.mul (hgs n)
  have hfc (n) : HasCompactSupport (f n) := (hgc n).mul_left
  have hfm (n) : MemLp (f n) 2 volume := (hfs n).continuous.memLp_of_hasCompactSupport (hfc n)
  have hdiff (n) : eLpNorm (u - f n) 2 volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    refine le_trans (eLpNorm_mono fun x => ?_) (hg n)
    simp only [Pi.sub_apply, f]
    by_cases hx : u x = 0
    · rw [hx, zero_sub, zero_sub, norm_neg, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    · rw [hχ1 x hx, Complex.ofReal_one, one_mul]
  let S : Set Point := Metric.closedBall 0 (|R| + 2)
  have hS : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  have hzero (n) (x : Point) (hx : x ∉ S) : (u - f n) x = 0 := by
    have h1 : u x = 0 := by
      by_contra h
      exact hx (Metric.closedBall_subset_closedBall (by linarith [le_abs_self R]) (hR h))
    have h2 : χ x = 0 := by
      apply χ.zero_of_le_dist
      exact (not_le.mp fun h => hx (Metric.mem_closedBall.mpr h)).le
    simp only [Pi.sub_apply, f, h1, h2, Complex.ofReal_zero, zero_mul, sub_zero]
  have hrestrict (n) (p : ℝ≥0∞) :
      eLpNorm (u - f n) p (volume.restrict S) = eLpNorm (u - f n) p volume :=
    eLpNorm_restrict_eq_of_support_subset fun x hx => by
      by_contra h
      exact hx (hzero n x h)
  have hL1 (n) : eLpNorm (u - f n) 1 volume ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) * volume S ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
      ((hu.sub (hfm n)).aestronglyMeasurable.restrict (s := S))
    rw [hrestrict, hrestrict, Measure.restrict_apply_univ] at h
    refine h.trans (mul_le_mul' (hdiff n) (le_of_eq ?_))
    norm_num
  have hint (n) : Integrable (u - f n) :=
    memLp_one_iff_integrable.mp ⟨(hu.sub (hfm n)).aestronglyMeasurable,
      (hL1 n).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hS))⟩
  have hfi (n) : Integrable (f n) := (hfs n).continuous.integrable_of_hasCompactSupport (hfc n)
  have hui : Integrable u := by
    have h := (hint 0).add (hfi 0)
    rwa [sub_add_cancel] at h
  have hlim (ξ : Point) : Tendsto (fun n => 𝓕 (f n) ξ) atTop (𝓝 (𝓕 u ξ)) := by
    rw [tendsto_iff_edist_tendsto_0]
    have hb (n) : edist (𝓕 (f n) ξ) (𝓕 u ξ) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) * volume S ^ (1 / 2 : ℝ) := by
      refine le_trans ?_ (hL1 n)
      rw [edist_comm, edist_eq_enorm_sub, Real.fourier_eq, Real.fourier_eq,
        ← integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hui)
          ((Real.fourierIntegral_convergent_iff ξ).mpr (hfi n)), eLpNorm_one_eq_lintegral_enorm]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      congr 1
      funext x
      rw [← smul_sub]
      exact enorm_eq_iff_norm_eq.mpr (Circle.norm_smul _ _)
    have hz : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)) *
        volume S ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h1 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [ENNReal.ofReal_zero] at h1
      have h2 := ENNReal.Tendsto.mul_const h1
        (.inr (ENNReal.rpow_ne_top_of_nonneg (y := 1 / 2) (by norm_num) hS))
      rwa [zero_mul] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) hb
  have hm (n) : AEStronglyMeasurable (𝓕 (f n)) (volume : Measure Point) := by
    have h := ((𝓕 ((hfc n).toSchwartzMap (hfs n))).continuous).aestronglyMeasurable
      (μ := (volume : Measure Point))
    rw [SchwartzMap.fourier_coe] at h
    exact h
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hm (.of_forall hlim), ?_⟩
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ (.of_forall hlim)).trans_lt ?_
  have hbd (n) : eLpNorm (𝓕 (f n)) 2 volume ≤ eLpNorm u 2 volume + 1 := by
    rw [eLpNorm_fourier (hfc n) (hfs n)]
    have h1 : f n = u - (u - f n) := by simp
    rw [h1]
    refine (eLpNorm_sub_le hu.aestronglyMeasurable (hu.sub (hfm n)).aestronglyMeasurable
      (by norm_num)).trans (add_le_add le_rfl ((hdiff n).trans ?_))
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : liminf (fun n => eLpNorm (𝓕 (f n)) 2 volume) atTop ≤ eLpNorm u 2 volume + 1 :=
    (liminf_le_liminf (.of_forall hbd)).trans (le_of_eq (liminf_const _))
  exact h1.trans_lt (ENNReal.add_lt_top.mpr ⟨hu.eLpNorm_lt_top, ENNReal.one_lt_top⟩)

/-- A plane isometry acting on space, with the third coordinate fixed. -/
def spaceIsometry (r : ℂ ≃ₗᵢ[ℝ] ℂ) : Point ≃ₗᵢ[ℝ] Point :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun x => !₂[(r (planePart x)).re, (r (planePart x)).im, x 2]
      map_add' := by
        intro x y
        have h : planePart (x + y) = planePart x + planePart y := by
          simp only [planePart, PiLp.add_apply, Complex.ofReal_add]
          ring
        ext i
        fin_cases i <;> simp [h]
      map_smul' := by
        intro c x
        have h : planePart (c • x) = c • planePart x := by
          simp only [planePart, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
            Complex.real_smul]
          ring
        have h1 : r (planePart (c • x)) = c • r (planePart x) := by rw [h, map_smul]
        ext i
        fin_cases i <;> simp [h1]
      norm_map' := by
        intro x
        have h1 : (r (planePart x)).re ^ 2 + (r (planePart x)).im ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
          have h2 : ‖r (planePart x)‖ ^ 2 = ‖planePart x‖ ^ 2 := by rw [r.norm_map]
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.normSq_apply] at h2
          simp only [planePart, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im] at h2 ⊢
          linarith
        change ‖(!₂[(r (planePart x)).re, (r (planePart x)).im, x 2] : Point)‖ = ‖x‖
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        simpa using h1 } rfl

private theorem wave_eq (r : ℂ ≃ₗᵢ[ℝ] ℂ) (ξ x : Point) :
    imageWave r ξ x =
      Complex.exp (Complex.I * ((inner ℝ x ((spaceIsometry r).symm ξ) : ℝ) : ℂ)) := by
  have h : inner ℝ x ((spaceIsometry r).symm ξ) = inner ℝ (spaceIsometry r x) ξ := by
    rw [← (spaceIsometry r).inner_map_map x, LinearIsometryEquiv.apply_symm_apply]
  have h1 : spaceIsometry r x = !₂[(r (planePart x)).re, (r (planePart x)).im, x 2] := rfl
  rw [h, h1, imageWave, PiLp.inner_apply]
  simp [Fin.sum_univ_three]

private theorem coefficient_eq (r : ℂ ≃ₗᵢ[ℝ] ℂ) (u : Point → ℂ) (ξ : Point) :
    ∫ y, conj (imageWave r ξ y) * u y =
      𝓕 u ((2 * Real.pi)⁻¹ • (spaceIsometry r).symm ξ) := by
  rw [Real.fourier_eq']
  congr 1
  funext y
  rw [wave_eq, ← Complex.exp_conj, smul_eq_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
    inner_smul_right]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

private theorem coefficient_memLp (r : ℂ ≃ₗᵢ[ℝ] ℂ) {u : Point → ℂ} (hu : MemLp u 2 volume)
    {R : ℝ} (hR : Function.support u ⊆ Metric.closedBall 0 R) :
    MemLp (fun ξ => ∫ y, conj (imageWave r ξ y) * u y) 2 volume := by
  simp only [coefficient_eq]
  have h := memLp_fourier hu hR
  have hsq := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h1 : Integrable fun ξ : Point => ‖𝓕 u ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := hsq.comp_smul hc
  have h2 := (spaceIsometry r).symm.measurePreserving.integrable_comp_of_integrable h1
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr h2
  have h3 : AEStronglyMeasurable (fun ξ : Point => 𝓕 u ((2 * Real.pi)⁻¹ • ξ)) volume :=
    h.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hc)
  exact h3.comp_measurePreserving (spaceIsometry r).symm.measurePreserving

private theorem norm_wave (r : ℂ ≃ₗᵢ[ℝ] ℂ) (ξ x : Point) : ‖imageWave r ξ x‖ = 1 := by
  rw [imageWave, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem bounded_support_comp {u : Point → ℂ} (e : Point ≃ᵃⁱ[ℝ] Point) {R : ℝ}
    (hR : Function.support u ⊆ Metric.closedBall 0 R) :
    Function.support (u ∘ e.symm) ⊆ Metric.closedBall 0 (R + dist (e 0) 0) := by
  intro z hz
  have h := Metric.mem_closedBall.mp (hR hz)
  rw [Metric.mem_closedBall]
  calc
    dist z 0 ≤ dist z (e 0) + dist (e 0) 0 := dist_triangle _ _ _
    _ = dist (e.symm z) 0 + dist (e 0) 0 := by
      rw [← e.dist_map (e.symm z) 0, e.apply_symm_apply]
    _ ≤ _ := by linarith

/-- The function `(1 + |ξ|²)⁻³` is integrable on space. -/
theorem integrable_sixth_decay : Integrable fun ξ : Point => ((1 + ‖ξ‖ ^ 2) ^ 3)⁻¹ := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Point) (μ := volume) (r := 6)
    (by simp; norm_num)
  refine h.congr (.of_forall fun ξ => ?_)
  change (1 + ‖ξ‖ ^ 2) ^ (-6 / 2 : ℝ) = _
  rw [show (-6 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast]

/-- Affine isometries of space preserve Lebesgue measure. -/
theorem measurePreserving_affine (e : Point ≃ᵃⁱ[ℝ] Point) :
    MeasurePreserving e (volume : Measure Point) volume := by
  have h : (e : Point → Point) = (fun x => x + e 0) ∘ e.linearIsometryEquiv := by
    funext x
    have h1 := e.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h1
    exact h1
  rw [h]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

/-- A model with bounded modes over the frequency space is regular if the coefficients of
square-integrable functions with bounded support are square integrable. -/
private theorem regular_of_bounded (M : WaveModel) (e : Point ≃ᵃⁱ[ℝ] Point)
    (hμ : M.baseMeasure = planeMeasure) (hν : M.baseFrequency = planeFrequency) {D : ℝ}
    (hD : ∀ a x, ‖M.baseMode a x‖ ≤ D)
    (hb : ∀ u : Point → ℂ, MemLp u 2 volume → ∀ R, Function.support u ⊆ Metric.closedBall 0 R →
      Integrable (fun a => ‖∫ y, conj (M.baseMode a y) * u y‖ ^ 2) planeMeasure) :
    (M.modes e).Regular := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD (0, 0) 0)
  have hsq (a : ModeIndex) (x : Point) : ‖(M.modes e).mode a x‖ ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hD a (e x)) 2
  have hball (R : ℝ) : volume (Metric.closedBall (0 : Point) R) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hloc (a R) : IntegrableOn (fun x => ‖(M.modes e).mode a x‖ ^ 2)
      (Metric.closedBall (0 : Point) R) := by
    apply Integrable.mono' (integrableOn_const (C := D ^ 2) (hball R))
    · exact (((M.modes e).measurable_apply a).norm.pow_const 2).aestronglyMeasurable
    · exact .of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hsq a x
  refine ⟨hloc, fun R => ?_, fun u hu ⟨R, hR⟩ => ?_⟩
  · change Integrable (fun a => (M.modes e).mass R a *
      ((1 + M.baseFrequency a ^ 2) ^ 3)⁻¹) M.baseMeasure
    rw [hμ, hν]
    have h1 : Integrable (fun a : ModeIndex =>
        (D ^ 2 * volume.real (Metric.closedBall (0 : Point) R)) *
        ((1 + planeFrequency a ^ 2) ^ 3)⁻¹) planeMeasure :=
      (Integrable.comp_fst integrable_sixth_decay (Measure.dirac (0 : ℕ))).const_mul _
    apply h1.mono'
    · have hm : Measurable ((M.modes e).mass R) := by
        apply StronglyMeasurable.measurable
        apply StronglyMeasurable.integral_prod_right
          (f := fun a x => ‖(M.modes e).mode a x‖ ^ 2)
        exact ((M.modes e).measurable_mode.norm.pow_const 2).stronglyMeasurable
      have hf : Measurable planeFrequency := (continuous_norm.comp continuous_fst).measurable
      exact (hm.mul (((hf.pow_const 2).const_add 1).pow_const 3).inv).aestronglyMeasurable
    · refine .of_forall fun a => ?_
      rw [Real.norm_of_nonneg (mul_nonneg ((M.modes e).mass_nonneg R a) (by positivity))]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ∫ x in Metric.closedBall (0 : Point) R, D ^ 2 :=
          integral_mono (hloc a R) (integrableOn_const (hball R)) (hsq a)
        _ = _ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  · change Integrable (fun a => ‖∫ y, conj (M.baseMode a (e y)) * u y‖ ^ 2) M.baseMeasure
    rw [hμ]
    have hpres : MeasurePreserving e.symm (volume : Measure Point) volume :=
      measurePreserving_affine e.symm
    refine (hb (u ∘ e.symm) (hu.comp_measurePreserving hpres) _
      (bounded_support_comp e hR)).congr (.of_forall fun a => ?_)
    have h := (measurePreserving_affine e).integral_comp
      e.toHomeomorph.measurableEmbedding (fun z => conj (M.baseMode a z) * (u ∘ e.symm) z)
    simp only [Function.comp, AffineIsometryEquiv.symm_apply_apply] at h
    simp only [Function.comp]
    rw [← h]

/-- The modes of free space are regular. -/
theorem regular_free (e : Point ≃ᵃⁱ[ℝ] Point) : (WaveModel.free.modes e).Regular := by
  refine regular_of_bounded .free e rfl rfl
    (D := ‖(((Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ)‖) (fun a x => ?_) fun u hu R hR => ?_
  · change ‖freeMode a x‖ ≤ _
    rw [freeMode, norm_mul, norm_wave, mul_one]
  · have h := (coefficient_memLp (LinearIsometryEquiv.refl ℝ ℂ) hu hR).const_mul
      (conj (((Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ))
    have h1 := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    refine (Integrable.comp_fst h1 (Measure.dirac (0 : ℕ))).congr (.of_forall fun a => ?_)
    change ‖_ * ∫ y, _‖ ^ 2 = ‖∫ y, conj (freeMode a y) * u y‖ ^ 2
    rw [← integral_const_mul]
    congr 2
    apply integral_congr_ae
    exact .of_forall fun y => by
      simp only [freeMode, map_mul]
      ring

/-- The signed dihedral sums of plane waves are regular. -/
theorem regular_image (n : ℕ) (e : Point ≃ᵃⁱ[ℝ] Point) :
    ((WaveModel.image n).modes e).Regular := by
  let c : ℂ := ((Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ)
  let σ (g : DihedralGroup (n + 1)) : ℂ := (((dihedralSign (n + 1) g : ℤˣ) : ℤ) : ℂ)
  let W : Set Point := wedgeSet (Real.pi / ((n + 1 : ℕ) : ℝ))
  have hmode (a : ModeIndex) (x : Point) : (WaveModel.image n).baseMode a x =
      W.indicator (fun x => c * ∑ g, σ g * imageWave (DihedralPlane.action (n + 1) g) a.1 x) x :=
    rfl
  refine regular_of_bounded (.image n) e rfl rfl
    (D := ‖c‖ * ∑ g, ‖σ g‖) (fun a x => ?_) fun u hu R hR => ?_
  · rw [hmode]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun g _ => ?_))
    rw [norm_mul, norm_wave, mul_one]
  · let u' : Point → ℂ := W.indicator u
    have hu' : MemLp u' 2 volume := hu.indicator (measurableSet_wedgeSet _)
    have hR' : Function.support u' ⊆ Metric.closedBall 0 R := by
      rw [show Function.support u' = W ∩ Function.support u from support_indicator]
      exact inter_subset_right.trans hR
    have h : MemLp (fun ξ => ∑ g, conj (c * σ g) *
        ∫ y, conj (imageWave (DihedralPlane.action (n + 1) g) ξ y) * u' y) 2 volume :=
      memLp_finsetSum _ fun g _ => (coefficient_memLp _ hu' hR').const_mul _
    have h1 := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    refine (Integrable.comp_fst h1 (Measure.dirac (0 : ℕ))).congr (.of_forall fun a => ?_)
    have hui : Integrable u' := by
      have h2 : IntegrableOn u' (Metric.closedBall 0 R) :=
        haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Point) R)) :=
          ⟨by
            rw [Measure.restrict_apply_univ]
            exact measure_closedBall_lt_top⟩
        (hu'.restrict _).integrable (by norm_num)
      exact (integrableOn_iff_integrable_of_support_subset hR').mp h2
    have hint (g : DihedralGroup (n + 1)) : Integrable fun y =>
        conj (c * σ g) * (conj (imageWave (DihedralPlane.action (n + 1) g) a.1 y) * u' y) := by
      apply Integrable.const_mul
      apply hui.bdd_mul (c := 1)
      · apply Continuous.aestronglyMeasurable
        refine Complex.continuous_conj.comp ?_
        have h3 : imageWave (DihedralPlane.action (n + 1) g) a.1 = fun y =>
            Complex.exp (Complex.I * ((inner ℝ y
              ((spaceIsometry (DihedralPlane.action (n + 1) g)).symm a.1) : ℝ) : ℂ)) :=
          funext fun y => wave_eq _ _ _
        rw [h3]
        fun_prop
      · exact .of_forall fun y => by rw [RCLike.norm_conj, norm_wave]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun g _ => hint g]
    congr 2
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change ∑ g, _ = conj ((WaveModel.image n).baseMode a y) * u y
    rw [hmode]
    by_cases hy : y ∈ W
    · simp only [u', indicator_of_mem hy, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by ring
    · simp [u', indicator_of_notMem hy]

/-- Regularity of the modes of general wedges and edge products. -/
def WedgeModesRegular : Prop :=
  ∀ β ∈ Ioo 0 Real.pi, ∀ e : Point ≃ᵃⁱ[ℝ] Point,
    ((WaveModel.wedge β).modes e).Regular ∧ ((WaveModel.edgeProduct β).modes e).Regular

/-- All models are regular once the Bessel modes of wedges and edge products are. -/
theorem modelsRegular_of_wedge (h : WedgeModesRegular) : ModelsRegular := by
  intro M hM e
  cases M with
  | free => exact regular_free e
  | image n => exact regular_image n e
  | wedge β => exact (h β hM e).1
  | edgeProduct β => exact (h β hM e).2

end HearingTetrahedra.Wave.PeriodicTrace
