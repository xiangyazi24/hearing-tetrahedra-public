import HearingTetrahedra.HeatTrace.PathKernel
import HearingTetrahedra.HeatTrace.SemigroupLimit

/-!
# The limit kernel represents the Dirichlet heat semigroup

The dyadic powers of the killed heat operator are integral operators with the kernels of the
killed Gaussian walk. Passing to the limit on a Dirichlet eigenvector shows that the limit kernel
multiplies it by `exp (-τ μ)`. Parseval's identity at each point and Tonelli's theorem then give
the squared integral of the limit kernel as the series of `exp (-2 τ μ)`.
-/

noncomputable section
namespace HearingTetrahedra.HeatTrace

open TetraGram hiding volume
open MeasureTheory Dirichlet Filter TopologicalSpace
open scoped ENNReal Topology

/-- The action of an extended nonnegative kernel on a complex function over a set. -/
def kernelAction (U : Set Point) (K : Point → Point → ℝ≥0∞) (f : Point → ℂ) (x : Point) : ℂ :=
  ∫ y in U, ((K x y).toReal : ℂ) * f y

/-- The action depends only on the values of the function almost everywhere on the set. -/
theorem kernelAction_congr {U : Set Point} (K : Point → Point → ℝ≥0∞) {f g : Point → ℂ}
    (h : f =ᵐ[volume.restrict U] g) (x : Point) : kernelAction U K f x = kernelAction U K g x := by
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

/-- Bounded kernels act by composition. -/
theorem kernelAction_kernelAction {U : Set Point} (hU : volume U ≠ ⊤)
    {K L : Point → Point → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    (hL : Measurable (Function.uncurry L)) {C : ℝ} (hKC : ∀ x y, K x y ≤ ENNReal.ofReal C)
    (hLC : ∀ x y, L x y ≤ ENNReal.ofReal C) (hC : 0 ≤ C) {f : Point → ℂ}
    (hf : IntegrableOn f U volume) (x : Point) :
    kernelAction U K (kernelAction U L f) x = kernelAction U (kernelComp U K L) f x := by
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.lt_top⟩
  let Φ : Point → Point → ℂ := fun z y => (((K x z).toReal * (L z y).toReal : ℝ) : ℂ) * f y
  have hKr (z : Point) : (K x z).toReal ≤ C := ENNReal.toReal_le_of_le_ofReal hC (hKC x z)
  have hLr (z y : Point) : (L z y).toReal ≤ C := ENNReal.toReal_le_of_le_ofReal hC (hLC z y)
  have hΦ : Integrable (Function.uncurry Φ)
      ((volume.restrict U).prod (volume.restrict U)) := by
    have h1 : Integrable (fun p : Point × Point => ‖f p.2‖)
        ((volume.restrict U).prod (volume.restrict U)) := hf.norm.comp_snd _
    apply (h1.const_mul (C * C)).mono'
    · have hm : Measurable fun p : Point × Point => (K x p.1).toReal * (L p.1 p.2).toReal :=
        (hK.comp (measurable_const.prodMk measurable_fst)).ennreal_toReal.mul hL.ennreal_toReal
      exact (Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul hf.1.comp_snd
    · filter_upwards with p
      simp only [Function.uncurry, Φ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg]
      gcongr
      · exact hKr _
      · exact hLr _ _
  calc _ = ∫ z in U, ∫ y in U, Φ z y := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change _ * kernelAction U L f z = _
        rw [kernelAction, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Φ, Complex.ofReal_mul]
        ring
    _ = ∫ y in U, ∫ z in U, Φ z y := integral_integral_swap hΦ
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Φ]
        rw [integral_mul_const, integral_complex_ofReal]
        congr 2
        rw [kernelComp, ← integral_toReal]
        · simp only [ENNReal.toReal_mul]
        · exact ((hK.comp (measurable_const.prodMk measurable_id)).mul
            (hL.comp (measurable_id.prodMk measurable_const))).aemeasurable
        · filter_upwards with z
          exact ENNReal.mul_lt_top ((hKC x z).trans_lt ENNReal.ofReal_lt_top)
            ((hLC z y).trans_lt ENNReal.ofReal_lt_top)

/-- The dyadic powers of the killed heat operator are integral operators with the kernels of the
killed Gaussian walk. -/
theorem killedHeat_pow_coeFn {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point)) {s : ℝ}
    (hs : 0 < s) (i : ℕ) (u : Physical U) :
    ((killedHeat U s hs ^ (2 ^ i)) u : Point → ℂ) =ᵐ[volume.restrict U]
      kernelAction U (dyadicKernel U s i) u := by
  induction i generalizing u with
  | zero =>
    rw [pow_zero, pow_one]
    filter_upwards [ae_restrict_of_ae (killedHeat_coeFn U hs u),
      ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
    rw [hx, Set.indicator_of_mem hxU, kernelAction, average,
      ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := (U : Set Point))]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [dyadicKernel, stepKernel, ENNReal.toReal_ofReal (gaussian_pos hs _).le]
    · filter_upwards [ae_zero_of_mem_physical u.2] with y hy hyU
      rw [hy hyU, mul_zero]
  | succ i ih =>
    have hpow : (killedHeat U s hs ^ (2 ^ (i + 1))) u =
        (killedHeat U s hs ^ (2 ^ i)) ((killedHeat U s hs ^ (2 ^ i)) u) := by
      rw [← mul_apply_eq_comp, ← pow_add, pow_succ, mul_two]
    rw [hpow]
    filter_upwards [ih ((killedHeat U s hs ^ (2 ^ i)) u)] with x hx
    have hb (x y : Point) : dyadicKernel U s i x y ≤
        ENNReal.ofReal ((4 * Real.pi * (2 ^ i * s)) ^ (-(3 / 2) : ℝ)) :=
      (dyadicKernel_le U hs i x y).trans
        (ENNReal.ofReal_le_ofReal (gaussian_le (by positivity) _))
    rw [hx, kernelAction_congr _ (ih u), kernelAction_kernelAction hU.measure_lt_top.ne
      (measurable_dyadicKernel U s i) (measurable_dyadicKernel U s i) hb hb (by positivity)
      (integrable_of_mem_physical hU u).integrableOn]
    rfl

/-- The refined kernels act on a physical function with convergence at every point. -/
theorem tendsto_kernelAction_refinedKernel {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {τ : ℝ} (hτ : 0 < τ) (u : Physical U) (x : Point) :
    Tendsto (fun j => kernelAction U (refinedKernel U τ j) u x) atTop
      (𝓝 (kernelAction U (limitKernel U τ) u x)) := by
  set C : ℝ := (4 * Real.pi * τ) ^ (-(3 / 2) : ℝ) with hCdef
  have hC : 0 ≤ C := by positivity
  have hb (j : ℕ) (y : Point) : refinedKernel U τ j x y ≤ ENNReal.ofReal C :=
    (refinedKernel_le U hτ j x y).trans (ENNReal.ofReal_le_ofReal (gaussian_le hτ _))
  have hint := (integrable_of_mem_physical hU u).integrableOn (s := (U : Set Point))
  apply tendsto_integral_of_dominated_convergence fun y => C * ‖(u : Ambient ℂ) y‖
  · intro j
    have hm : Measurable fun y : Point => (refinedKernel U τ j x y).toReal :=
      ((measurable_dyadicKernel U _ j).comp
        (measurable_const.prodMk measurable_id)).ennreal_toReal
    exact (Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul hint.1
  · exact hint.norm.const_mul C
  · intro j
    filter_upwards with y
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hC (hb j y)) (norm_nonneg _)
  · filter_upwards with y
    apply Tendsto.mul_const
    apply (Complex.continuous_ofReal.tendsto _).comp
    refine (ENNReal.tendsto_toReal ?_).comp (tendsto_refinedKernel U hτ x y)
    exact ((iInf_le _ 0).trans_lt ((hb 0 y).trans_lt ENNReal.ofReal_lt_top)).ne

/-- On a bounded convex open set, the limit kernel multiplies a Dirichlet eigenvector by the
exponential of its eigenvalue. -/
theorem kernelAction_limitKernel_basis {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) (hconv : Convex ℝ (U : Set Point))
    (hne : (U : Set Point).Nonempty) (B : DirichletEigenbasis U) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ∀ᵐ x ∂((volume : Measure Point).restrict U),
      kernelAction U (limitKernel U τ) (B.basis n) x =
        (Real.exp (-τ * B.value n) : ℂ) * (B.basis n : Ambient ℂ) x := by
  have hlim := ((continuous_subtype_val.tendsto _).comp
    (tendsto_killedHeat_pow_basis hU hconv hne B hτ n))
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂((volume : Measure Point).restrict U), ∀ j : ℕ,
      ((killedHeat U (τ / 2 ^ j) (dyadicStep_pos hτ j) ^ (2 ^ j)) (B.basis n) : Point → ℂ) x =
        kernelAction U (refinedKernel U τ j) (B.basis n) x :=
    ae_all_iff.mpr fun j => killedHeat_pow_coeFn hU (dyadicStep_pos hτ j) j (B.basis n)
  have hsmul := Lp.coeFn_smul (Real.exp (-τ * B.value n) : ℂ) (B.basis n : Ambient ℂ)
  filter_upwards [ae_restrict_of_ae hae, hrep, ae_restrict_of_ae hsmul] with x h1 h2 h3
  have h4 := (tendsto_kernelAction_refinedKernel hU hτ (B.basis n) x).comp hns.tendsto_atTop
  have h5 : Tendsto (fun i => kernelAction U (refinedKernel U τ (ns i)) (B.basis n) x) atTop
      (𝓝 (((Real.exp (-τ * B.value n) : ℂ) • (B.basis n : Ambient ℂ) : Ambient ℂ) x)) :=
    h1.congr fun i => h2 (ns i)
  rw [h3] at h5
  exact tendsto_nhds_unique h4 h5

/-- Parseval's identity at a point: the squared integral of a bounded kernel in its second
variable is the sum of the squared moduli of its action on a Hilbert basis. -/
theorem tsum_enorm_kernelAction_sq {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (b : HilbertBasis ℕ ℂ (Physical U)) {K : Point → Point → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {C : ℝ} (hC : 0 ≤ C)
    (hKC : ∀ x y, K x y ≤ ENNReal.ofReal C) (x : Point) :
    ∑' n, ‖kernelAction U K (b n) x‖ₑ ^ 2 = ∫⁻ y in U, K x y ^ 2 := by
  have hfin : IsFiniteMeasure ((volume : Measure Point).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
  let g : Point → ℂ := fun y => ((K x y).toReal : ℂ)
  have hg : Measurable g := Complex.measurable_ofReal.comp
    (hK.comp (measurable_const.prodMk measurable_id)).ennreal_toReal
  have hg2 : MemLp g 2 ((volume : Measure Point).restrict U) := by
    apply MemLp.of_bound hg.aestronglyMeasurable C
    filter_upwards with y
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal hC (hKC x y)
  have hG : MemLp ((U : Set Point).indicator g) 2 (volume : Measure Point) :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet).mpr hg2
  let k : Physical U := ⟨hG.toLp, mem_physical_iff.mpr (by
    filter_upwards [hG.coeFn_toLp] with y hy hyU
    rw [hy]
    exact Set.indicator_of_notMem hyU _)⟩
  have hinner (n : ℕ) : inner ℂ k (b n) = kernelAction U K (b n) x := by
    change inner ℂ hG.toLp (b n : Ambient ℂ) = _
    rw [L2.inner_def, kernelAction, ← integral_indicator U.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply']
    by_cases hyU : y ∈ (U : Set Point)
    · rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hyU, Complex.conj_ofReal]
    · rw [Set.indicator_of_notMem hyU, Set.indicator_of_notMem hyU, map_zero, zero_mul]
  have hsum : HasSum (fun n => ‖kernelAction U K (b n) x‖ ^ 2) (‖k‖ ^ 2) := by
    have h := (b.hasSum_inner_mul_inner k k).mapL Complex.reCLM
    simp only [Complex.reCLM_apply, re_inner_self] at h
    refine h.congr_fun fun n => ?_
    rw [← hinner, ← inner_conj_symm (b n) k, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have h1 : ∑' n, ‖kernelAction U K (b n) x‖ₑ ^ 2 = ENNReal.ofReal (‖k‖ ^ 2) := by
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hsum.summable]
    refine tsum_congr fun n => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h2 : ENNReal.ofReal (‖k‖ ^ 2) = eLpNorm ((U : Set Point).indicator g) 2 volume ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), Submodule.coe_norm, Lp.norm_toLp,
      ENNReal.ofReal_toReal hG.eLpNorm_ne_top]
  have h3 : eLpNorm g 2 ((volume : Measure Point).restrict U) ^ 2 =
      ∫⁻ y in U, ‖g y‖ₑ ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure Point).restrict U) (f := g)
      (p := 2) two_ne_zero
    norm_num at h
    exact h
  rw [h1, h2, eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet, h3]
  refine lintegral_congr fun y => ?_
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((hKC x y).trans_lt ENNReal.ofReal_lt_top).ne]

/-- A unit vector of physical L² has squared integral one over the open set. -/
theorem lintegral_enorm_sq_eq_one {U : Opens Point} {u : Physical U} (hu : ‖u‖ = 1) :
    ∫⁻ x in U, ‖(u : Ambient ℂ) x‖ₑ ^ 2 = 1 := by
  have h1 : ∫⁻ x in U, ‖(u : Ambient ℂ) x‖ₑ ^ 2 = ∫⁻ x, ‖(u : Ambient ℂ) x‖ₑ ^ 2 := by
    rw [← lintegral_indicator U.isOpen.measurableSet]
    apply lintegral_congr_ae
    filter_upwards [ae_zero_of_mem_physical u.2] with x hx
    by_cases hxU : x ∈ (U : Set Point)
    · rw [Set.indicator_of_mem hxU]
    · rw [Set.indicator_of_notMem hxU, hx hxU, enorm_zero, zero_pow two_ne_zero]
  have h2 : eLpNorm (u : Ambient ℂ) 2 volume ^ 2 = ∫⁻ x, ‖(u : Ambient ℂ) x‖ₑ ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure Point))
      (f := (u : Ambient ℂ)) (p := 2) two_ne_zero
    norm_num at h
    exact h
  have h3 : eLpNorm (u : Ambient ℂ) 2 volume = 1 := by
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u : Ambient ℂ)), ← Lp.norm_def,
      ← Submodule.coe_norm, hu, ENNReal.ofReal_one]
  rw [h1, ← h2, h3, one_pow]

/-- On a nonempty bounded convex open set, the squared integral of the limit kernel at time `τ` is
the Dirichlet heat series at time `2 τ`. -/
theorem lintegral_limitKernel_sq {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (hconv : Convex ℝ (U : Set Point)) (hne : (U : Set Point).Nonempty)
    (B : DirichletEigenbasis U) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ x in U, ∫⁻ y in U, limitKernel U τ x y ^ 2 =
      ∑' n, ENNReal.ofReal (Real.exp (-(2 * τ) * B.value n)) := by
  have hb (x y : Point) : limitKernel U τ x y ≤
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(3 / 2) : ℝ)) :=
    (iInf_le _ 0).trans
      ((refinedKernel_le U hτ 0 x y).trans (ENNReal.ofReal_le_ofReal (gaussian_le hτ _)))
  have h1 : ∫⁻ x in U, ∫⁻ y in U, limitKernel U τ x y ^ 2 =
      ∫⁻ x in U, ∑' n, ENNReal.ofReal (Real.exp (-(2 * τ) * B.value n)) *
        ‖(B.basis n : Ambient ℂ) x‖ₑ ^ 2 := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr (kernelAction_limitKernel_basis hU hconv hne B hτ)] with x hx
    rw [← tsum_enorm_kernelAction_sq hU B.basis (measurable_limitKernel U τ) (by positivity) hb]
    refine tsum_congr fun n => ?_
    rw [hx n, enorm_mul, mul_pow, ← ofReal_norm (Real.exp (-τ * B.value n) : ℂ), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    congr 3
    push_cast
    ring
  rw [h1, lintegral_tsum fun n =>
    ((Lp.aestronglyMeasurable (B.basis n : Ambient ℂ)).restrict.enorm.pow_const 2).const_mul _]
  refine tsum_congr fun n => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_enorm_sq_eq_one (B.basis.orthonormal.1 n), mul_one]

end HearingTetrahedra.HeatTrace
