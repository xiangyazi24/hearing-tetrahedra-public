import HearingTetrahedra.HeatTrace.KilledHeat
import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# The generator of the free heat flow on smooth tests

For a smooth compactly supported function `φ`, the average of `φ` against the Gaussian kernel at
time `s` equals `φ + s Δφ` up to an error `O(s²)`, uniformly in space. The proof writes `φ` as the
inverse Fourier integral of its Fourier transform. Green's identity turns the pairing with `-Δφ`
into the gradient pairing of the Friedrichs energy space.
-/

noncomputable section
namespace HearingTetrahedra.HeatTrace

open TetraGram hiding volume
open MeasureTheory Dirichlet Filter TopologicalSpace
open scoped ENNReal Topology Distributions ContDiff FourierTransform SchwartzMap RealInnerProductSpace
  Laplacian LineDeriv

/-- The second-order remainder of the exponential function at a nonpositive argument. -/
theorem abs_exp_neg_sub_le {z : ℝ} (hz : 0 ≤ z) : |Real.exp (-z) - 1 + z| ≤ z ^ 2 := by
  have h1 := Real.add_one_le_exp (-z)
  have h2 := Real.add_one_le_exp z
  have h3 : Real.exp (-z) ≤ 1 / (z + 1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) h2
  have h4 : 1 / (z + 1) ≤ 1 - z + z ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hz 3]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg z]

/-- The plane wave of frequency `ξ`. -/
private def wave (ξ x : Point) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ⟪ξ, x⟫)

/-- Plane waves have modulus one. -/
private theorem norm_wave (ξ x : Point) : ‖wave ξ x‖ = 1 := by
  rw [wave, show (2 * Real.pi * Complex.I * ⟪ξ, x⟫ : ℂ) =
    ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Plane waves are jointly continuous. -/
private theorem continuous_wave : Continuous fun p : Point × Point => wave p.1 p.2 := by
  unfold wave
  fun_prop

/-- A Schwartz function is the inverse Fourier integral of its Fourier transform. -/
private theorem schwartz_eq_integral (g : 𝓢(Point, ℂ)) (x : Point) :
    (𝓕⁻ g) x = ∫ ξ, wave ξ x * g ξ := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [wave, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The Gaussian average of a Schwartz function, as a Fourier integral. -/
private theorem average_schwartz {s : ℝ} (hs : 0 < s) (f : 𝓢(Point, ℂ)) (x : Point) :
    average (gaussian s) f x =
      ∫ ξ, wave ξ x * (Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * s) : ℂ) * (𝓕 f) ξ := by
  have hf (y : Point) : f y = ∫ ξ, wave ξ y * (𝓕 f) ξ := by
    rw [← schwartz_eq_integral, FourierTransform.fourierInv_fourier_eq]
  let Φ : Point → Point → ℂ := fun y ξ => (gaussian s (x - y) : ℂ) * (wave ξ y * (𝓕 f) ξ)
  have hint : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    have h := ((integrable_gaussian hs).comp_sub_left x).norm.mul_prod
      ((𝓕 f : 𝓢(Point, ℂ)).integrable (μ := volume)).norm
    apply h.mono'
    · refine Continuous.aestronglyMeasurable ?_
      exact (Complex.continuous_ofReal.comp ((continuous_gaussian s).comp
        (continuous_const.sub continuous_fst))).mul ((continuous_wave.comp
          (continuous_snd.prodMk continuous_fst)).mul ((𝓕 f).continuous.comp continuous_snd))
    · filter_upwards with p
      simp only [Function.uncurry, Φ, norm_mul, norm_wave, one_mul, Complex.norm_real]
      exact le_rfl
  calc average (gaussian s) f x = ∫ y, ∫ ξ, Φ y ξ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Φ]
        rw [integral_const_mul, ← hf]
    _ = ∫ ξ, ∫ y, Φ y ξ := integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only [Φ, ← mul_assoc]
        rw [integral_mul_const]
        congr 1
        exact integral_gaussian_mul_planeWave hs x ξ

/-- The Laplacian of a Schwartz function, as a Fourier integral. -/
private theorem laplacian_schwartz (f : 𝓢(Point, ℂ)) (x : Point) :
    (Δ f) x = ∫ ξ, wave ξ x * ((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (𝓕 f) ξ := by
  have ht : (fun ξ : Point => ‖ξ‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, smul_apply,
    SchwartzMap.fourierMultiplierCLM_apply, schwartz_eq_integral, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply ht, Complex.real_smul]
  push_cast
  ring

/-- The Gaussian average of a Schwartz function is `f + s Δf` up to a uniform error `O(s²)`. -/
theorem exists_average_schwartz_bound (f : 𝓢(Point, ℂ)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s, 0 < s → ∀ x, ‖average (gaussian s) f x - f x - (s : ℂ) * (Δ f) x‖ ≤ C * s ^ 2 := by
  have hI := (𝓕 f : 𝓢(Point, ℂ)).integrable_pow_mul volume 4
  refine ⟨∫ ξ, (4 * Real.pi ^ 2) ^ 2 * (‖ξ‖ ^ 4 * ‖(𝓕 f) ξ‖),
    integral_nonneg fun ξ => by positivity, fun s hs x => ?_⟩
  have hwm : Continuous fun ξ : Point => wave ξ x :=
    continuous_wave.comp (continuous_id.prodMk continuous_const)
  have h0 := (𝓕 f : 𝓢(Point, ℂ)).integrable (μ := volume)
  have h2 := (𝓕 f : 𝓢(Point, ℂ)).integrable_pow_mul volume 2
  have i1 : Integrable fun ξ : Point =>
      wave ξ x * (Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * s) : ℂ) * (𝓕 f) ξ := by
    apply h0.norm.mono' (by fun_prop)
    filter_upwards with ξ
    rw [norm_mul, norm_mul, norm_wave, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * s := by positivity
    linarith
  have i2 : Integrable fun ξ : Point => wave ξ x * (𝓕 f) ξ := by
    apply h0.norm.mono' (by fun_prop)
    filter_upwards with ξ
    rw [norm_mul, norm_wave, one_mul]
  have i3 : Integrable fun ξ : Point =>
      wave ξ x * ((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (𝓕 f) ξ := by
    apply (h2.const_mul (4 * Real.pi ^ 2)).mono' (by fun_prop)
    filter_upwards with ξ
    rw [norm_mul, norm_mul, norm_wave, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity), mul_assoc]
  have hf : f x = ∫ ξ, wave ξ x * (𝓕 f) ξ := by
    rw [← schwartz_eq_integral, FourierTransform.fourierInv_fourier_eq]
  have i12 : Integrable fun ξ : Point =>
      wave ξ x * (Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * s) : ℂ) * (𝓕 f) ξ -
        wave ξ x * (𝓕 f) ξ := i1.sub i2
  rw [average_schwartz hs, laplacian_schwartz, hf, ← integral_const_mul,
    ← integral_sub i1 i2, ← integral_sub i12 (i3.const_mul _), ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hI.const_mul _).mul_const _)
  filter_upwards with ξ
  have hz : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * s := by positivity
  have he : wave ξ x * (Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * s) : ℂ) * (𝓕 f) ξ -
      wave ξ x * (𝓕 f) ξ -
      (s : ℂ) * (wave ξ x * ((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (𝓕 f) ξ) =
      wave ξ x * ((Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * s)) - 1 +
        4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * s : ℝ) : ℂ) * (𝓕 f) ξ := by
    rw [neg_mul]
    push_cast
    ring
  rw [he, norm_mul, norm_mul, norm_wave, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * s) ^ 2 * ‖(𝓕 f) ξ‖ := by
        gcongr
        exact abs_exp_neg_sub_le hz
    _ = _ := by ring

/-- The derivative of a complex test in a coordinate direction. -/
def coordDeriv (U : Opens Point) (i : Fin 3) : 𝓓(U, ℂ) →L[ℂ] 𝓓(U, ℂ) :=
  TestFunction.lineDerivCLM ℂ (frame i)

/-- Coordinate differentiation evaluates the Fréchet derivative on the coordinate frame. -/
theorem coordDeriv_apply {U : Opens Point} (i : Fin 3) (f : 𝓓(U, ℂ)) (x : Point) :
    coordDeriv U i f x = fderiv ℝ f x (frame i) := by
  change TestFunction.lineDerivCLM ℂ (frame i) f x = _
  rw [TestFunction.lineDerivCLM_eq_fderivCLM]
  have h := TestFunction.fderivCLM_apply_of_le (k := ⊤) (𝕜 := ℂ) f (by simp)
  exact congrArg (fun p : Point → Point →L[ℝ] ℂ => p x (frame i)) h

/-- The Laplacian of a complex test. -/
def testLaplacian (U : Opens Point) : 𝓓(U, ℂ) →ₗ[ℂ] 𝓓(U, ℂ) :=
  ∑ i, (coordDeriv U i).toLinearMap ∘ₗ (coordDeriv U i).toLinearMap

/-- The Laplacian of a test is the sum of its second coordinate derivatives. -/
theorem testLaplacian_eq {U : Opens Point} (f : 𝓓(U, ℂ)) :
    testLaplacian U f = ∑ i, coordDeriv U i (coordDeriv U i f) := by
  simp [testLaplacian, LinearMap.sum_apply]

/-- A complex test as a Schwartz function. -/
private def testSchwartz {U : Opens Point} (f : 𝓓(U, ℂ)) : 𝓢(Point, ℂ) :=
  f.hasCompactSupport.toSchwartzMap f.contDiff

/-- The test Laplacian agrees with the Laplacian of the Schwartz function. -/
private theorem laplacian_testSchwartz {U : Opens Point} (f : 𝓓(U, ℂ)) (x : Point) :
    (Δ (testSchwartz f)) x = testLaplacian U f x := by
  rw [SchwartzMap.laplacian_eq_sum frame, testLaplacian_eq]
  have h1 : (∑ i, coordDeriv U i (coordDeriv U i f)) x =
      ∑ i, coordDeriv U i (coordDeriv U i f) x := by simp
  have h2 : (∑ i, ∂_{frame i} (∂_{frame i} (testSchwartz f)) : 𝓢(Point, ℂ)) x =
      ∑ i, (∂_{frame i} (∂_{frame i} (testSchwartz f)) : 𝓢(Point, ℂ)) x := by simp
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDeriv_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h3 : ((∂_{frame i} (testSchwartz f) : 𝓢(Point, ℂ)) : Point → ℂ) = coordDeriv U i f := by
    funext y
    rw [coordDeriv_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rfl
  rw [h3]

/-- The Gaussian average of a test is `φ + s Δφ` up to a uniform error `O(s²)`. -/
theorem exists_average_test_bound {U : Opens Point} (f : 𝓓(U, ℂ)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s, 0 < s → ∀ x,
      ‖average (gaussian s) f x - f x - (s : ℂ) * testLaplacian U f x‖ ≤ C * s ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_average_schwartz_bound (testSchwartz f)
  refine ⟨C, hC, fun s hs x => ?_⟩
  have h1 := h s hs x
  rw [laplacian_testSchwartz] at h1
  exact h1

/-- The free heat flow of a test, projected to a bounded open set, is `φ + s Δφ` up to an error
`O(s²)` in norm. -/
theorem exists_norm_projection_generator_le {U V : Opens Point}
    (hV : Bornology.IsBounded (V : Set Point)) (f : 𝓓(U, ℂ)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ s (hs : 0 < s), ‖restrictTo V
        (freeHeat s hs (testLp U f) - testLp U f - (s : ℂ) • testLp U (testLaplacian U f))‖ ≤
          C * s ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_average_test_bound f
  let μ : Measure Point := volume.restrict V
  refine ⟨(μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal * C, by positivity, fun s hs => ?_⟩
  set h : Ambient ℂ :=
    freeHeat s hs (testLp U f) - testLp U f - (s : ℂ) • testLp U (testLaplacian U f)
  have hfin : μ Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hV.measure_lt_top.ne
  have hae : ∀ᵐ x ∂(volume : Measure Point), ‖h x‖ ≤ C * s ^ 2 := by
    have h1 : (freeHeat s hs (testLp U f) : Point → ℂ) =ᵐ[volume]
        average (gaussian s) (testLp U f) := averaging_coeFn (isAveragingDensity_gaussian hs) _
    rw [average_congr_ae (testLp_coeFn f)] at h1
    filter_upwards [h1, testLp_coeFn f, testLp_coeFn (testLaplacian U f),
      Lp.coeFn_sub (freeHeat s hs (testLp U f) - testLp U f)
        ((s : ℂ) • testLp U (testLaplacian U f)),
      Lp.coeFn_sub (freeHeat s hs (testLp U f)) (testLp U f),
      Lp.coeFn_smul (s : ℂ) (testLp U (testLaplacian U f))] with x a1 a2 a3 a4 a5 a6
    rw [a4, Pi.sub_apply, a5, Pi.sub_apply, a6, Pi.smul_apply, a1, a2, a3, smul_eq_mul]
    exact hbound s hs x
  rw [Submodule.coe_norm, Lp.norm_def, eLpNorm_congr_ae (restrictTo_coeFn V h),
    eLpNorm_indicator_eq_eLpNorm_restrict V.isOpen.measurableSet]
  have h2 := eLpNorm_le_of_ae_bound (p := 2) (μ := μ) (ae_restrict_of_ae hae)
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin) ENNReal.ofReal_ne_top) h2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_assoc] at h3

/-- The pairing of two tests in ambient L² is an integral of pointwise products. -/
theorem inner_testLp {U V : Opens Point} (f : 𝓓(U, ℂ)) (g : 𝓓(V, ℂ)) :
    inner ℂ (testLp U f) (testLp V g) = ∫ x, starRingEnd ℂ (f x) * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testLp_coeFn f, testLp_coeFn g] with x hx hy
  rw [hx, hy, RCLike.inner_apply']

/-- Integration by parts in a coordinate direction. -/
theorem inner_coordDeriv {U : Opens Point} (i : Fin 3) (f g : 𝓓(U, ℂ)) :
    inner ℂ (testLp U (coordDeriv U i f)) (testLp U g) =
      -inner ℂ (testLp U f) (testLp U (coordDeriv U i g)) := by
  have hint (a b : 𝓓(U, ℂ)) : Integrable (fun x => starRingEnd ℂ (a x) * b x) volume :=
    ((Complex.continuous_conj.comp a.continuous).mul b.continuous).integrable_of_hasCompactSupport
      b.hasCompactSupport.mul_left
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (B := B)
    (μ := volume) (v := frame i) (f := (f : Point → ℂ)) (g := (g : Point → ℂ))
    (f' := (coordDeriv U i f : Point → ℂ)) (g' := (coordDeriv U i g : Point → ℂ))
    (hint (coordDeriv U i f) g) (hint f (coordDeriv U i g)) (hint f g)
    (fun x _ => by
      rw [coordDeriv_apply]
      exact (f.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt _)
    (fun x _ => by
      rw [coordDeriv_apply]
      exact (g.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt _)
  rw [inner_testLp, inner_testLp]
  exact (neg_eq_iff_eq_neg.mpr h).symm

/-- The gradient pairing of tests is the sum of the pairings of their coordinate derivatives. -/
theorem inner_gradient {U : Opens Point} (f g : 𝓓(U, ℂ)) :
    inner ℂ (testEnergy U f) (testEnergy U g) =
      ∑ i, inner ℂ (testLp U (coordDeriv U i f)) (testLp U (coordDeriv U i g)) := by
  have hv (a : 𝓓(U, Jet)) : (testLp U a : Point → Jet) =ᵐ[volume] a :=
    MemLp.coeFn_toLp (a.continuous.memLp_of_hasCompactSupport a.hasCompactSupport)
  have hc (a : 𝓓(U, ℂ)) (x : Point) (i : Fin 3) : (smoothGradient U a x) i = coordDeriv U i a x := by
    rw [smoothGradient_apply, coordDeriv_apply]
    rfl
  change inner ℂ (testLp U (smoothGradient U f)) (testLp U (smoothGradient U g)) = _
  simp only [inner_testLp]
  rw [L2.inner_def, ← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [hv (smoothGradient U f), hv (smoothGradient U g)] with x hx hy
    rw [hx, hy, PiLp.inner_apply]
    simp only [hc, RCLike.inner_apply']
  · intro i _
    exact ((Complex.continuous_conj.comp (coordDeriv U i f).continuous).mul
      (coordDeriv U i g).continuous).integrable_of_hasCompactSupport
        (coordDeriv U i g).hasCompactSupport.mul_left

/-- Green's identity for tests. -/
theorem inner_gradient_eq_neg_laplacian {U : Opens Point} (f g : 𝓓(U, ℂ)) :
    inner ℂ (testEnergy U f) (testEnergy U g) =
      -inner ℂ (testLp U (testLaplacian U f)) (testLp U g) := by
  rw [inner_gradient, testLaplacian_eq, map_sum, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_coordDeriv i (coordDeriv U i f) g, neg_neg]

/-- The squared gradient norm of a test is its pairing with the negative Laplacian. -/
theorem norm_sq_testEnergy {U : Opens Point} (f : 𝓓(U, ℂ)) :
    ‖testEnergy U f‖ ^ 2 = -(inner ℂ (testLp U (testLaplacian U f)) (testLp U f)).re :=
  (re_inner_self (testEnergy U f)).symm.trans
    (congrArg Complex.re (inner_gradient_eq_neg_laplacian f f))

/-- Green's identity against an arbitrary element of the energy space. -/
theorem inner_testEnergy_eq_neg_laplacian {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) (f : 𝓓(U, ℂ)) (v : Energy U) :
    inner ℂ (testEnergy U f) v =
      -inner ℂ (testValue U (testLaplacian U f)) (inclusion U v) := by
  have hclosed : IsClosed {v : Energy U | inner ℂ (testEnergy U f) v =
      -inner ℂ (testValue U (testLaplacian U f)) (inclusion U v)} :=
    isClosed_eq (innerSL ℂ (testEnergy U f)).continuous
      ((innerSL ℂ (testValue U (testLaplacian U f))).comp (inclusion U)).continuous.neg
  refine DenseRange.induction_on (dense_toClosedRange (gradientLp U)) (p := fun v : Energy U =>
    inner ℂ (testEnergy U f) v =
      -inner ℂ (testValue U (testLaplacian U f)) (inclusion U v)) v hclosed ?_
  intro g
  exact (inner_gradient_eq_neg_laplacian f g).trans (congrArg
    (fun y : Physical U => -inner ℂ (testValue U (testLaplacian U f)) y)
    (inclusion_on_test hU g).symm)

end HearingTetrahedra.HeatTrace
