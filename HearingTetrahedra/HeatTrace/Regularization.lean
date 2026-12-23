import HearingTetrahedra.HeatTrace.Generator
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Contraction and mollification inside a convex open set

A square-integrable function supported in a bounded convex open set `U` is contracted towards an
interior point by `x ↦ c x + a` and then averaged against a smooth density of small support. The
result is a test function of `U`. The adjoint operation sends a test `f` to
`x ↦ (k * f) (c x + a)`, which is again a test, and it commutes with the Laplacian up to the
factor `c²`.
-/

noncomputable section
namespace HearingTetrahedra.HeatTrace

open TetraGram hiding volume
open MeasureTheory Dirichlet Filter TopologicalSpace
open scoped ENNReal Topology Distributions ContDiff Convolution

/-- The inverse `y ↦ c⁻¹ (y - a)` of the affine contraction `x ↦ c x + a`. -/
def unscale (c : ℝ) (a y : Point) : Point := c⁻¹ • (y - a)

/-- The affine map and its inverse cancel. -/
theorem scale_unscale {c : ℝ} (hc : 0 < c) (a y : Point) : c • unscale c a y + a = y := by
  rw [unscale, smul_inv_smul₀ hc.ne', sub_add_cancel]

/-- The inverse affine map multiplies volume by `c³`. -/
theorem measurePreserving_unscale {c : ℝ} (hc : 0 < c) (a : Point) :
    MeasurePreserving (unscale c a) volume (ENNReal.ofReal (c ^ 3) • volume) := by
  have h1 : MeasurePreserving (fun y : Point => y - a) volume volume :=
    measurePreserving_sub_right volume a
  have h2 : MeasurePreserving (fun y : Point => c⁻¹ • y) volume
      (ENNReal.ofReal (c ^ 3) • volume) := by
    refine ⟨measurable_const_smul _, ?_⟩
    rw [Measure.map_addHaar_smul _ (inv_ne_zero hc.ne'), finrank_euclideanSpace_fin, inv_pow,
      inv_inv, abs_of_pos (by positivity)]
  exact h2.comp h1

/-- Change of variables for the inverse affine map. -/
theorem integral_comp_unscale {c : ℝ} (hc : 0 < c) (a : Point) {F : Point → ℂ}
    (hF : AEStronglyMeasurable F volume) :
    ∫ y, F (unscale c a y) = ((c ^ 3 : ℝ) : ℂ) * ∫ x, F x := by
  have hB := measurePreserving_unscale hc a
  have h := integral_map (μ := volume) (φ := unscale c a) (f := F) hB.measurable.aemeasurable
    (by rw [hB.map_eq]; exact hF.smul_measure _)
  rw [← h, hB.map_eq, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul]

/-- The dilation of a square-integrable function is square-integrable. -/
theorem memLp_comp_unscale {c : ℝ} (hc : 0 < c) (a : Point) (u : Ambient ℂ) :
    MemLp (fun y => u (unscale c a y)) 2 volume :=
  ((Lp.memLp u).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    (measurePreserving_unscale hc a)

/-- The function `y ↦ u (c⁻¹ (y - a))` in ambient L². -/
def dilate {c : ℝ} (hc : 0 < c) (a : Point) (u : Ambient ℂ) : Ambient ℂ :=
  (memLp_comp_unscale hc a u).toLp

/-- An average is a convolution with the density on the left. -/
theorem average_eq_convolution (k : Point → ℝ) (f : Point → ℂ) :
    average k f = k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  funext x
  rw [average, convolution_def, ← integral_sub_left_eq_self _ (volume : Measure Point) x]
  simp only [sub_sub_cancel, ContinuousLinearMap.lsmul_apply, Complex.real_smul]

/-- An average is a convolution with the density on the right. -/
theorem average_eq_convolution_right (k : Point → ℝ) (f : Point → ℂ) :
    average k f = f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fun x => (k x : ℂ) := by
  funext x
  rw [average, convolution_def]
  simp only [ContinuousLinearMap.mul_apply', mul_comm]

/-- The average of a locally integrable function against a smooth density is smooth. -/
theorem contDiff_average {k : Point → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    {f : Point → ℂ} (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (average k f) := by
  rw [average_eq_convolution_right]
  exact (hkc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).contDiff_convolution_right
    (n := ⊤) _ hf (Complex.ofRealCLM.contDiff.comp hk)

/-- Differentiation in a direction commutes with averaging of a test. -/
theorem fderiv_average {k : Point → ℝ} (hk : IsAveragingDensity k) {U : Opens Point}
    (f : 𝓓(U, ℂ)) (i : Fin 3) (x : Point) :
    HasFDerivAt (average k f) (fderiv ℝ (average k f) x) x ∧
      fderiv ℝ (average k f) x (frame i) = average k (coordDeriv U i f) x := by
  have hf1 : ContDiff ℝ 1 (f : Point → ℂ) := f.contDiff.of_le (by simp)
  have h := f.hasCompactSupport.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hk.integrable.locallyIntegrable hf1 x
  rw [average_eq_convolution, h.fderiv]
  refine ⟨h, ?_⟩
  rw [convolution_precompR_apply _ hk.integrable.locallyIntegrable
    (f.hasCompactSupport.fderiv ℝ) (hf1.continuous_fderiv one_ne_zero), average_eq_convolution]
  simp only [← coordDeriv_apply]

/-- The test `x ↦ (k * f) (c x + a)` obtained from a test `f`. -/
def pullback {k : Point → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) {c : ℝ}
    (hc : 0 < c) (a : Point) {U : Opens Point} (f : 𝓓(U, ℂ)) : 𝓓((⊤ : Opens Point), ℂ) :=
  ⟨fun x => average k f (c • x + a),
    (contDiff_average hk hkc (f.continuous.locallyIntegrable)).comp (by fun_prop), by
      have h : HasCompactSupport (average k f) := by
        rw [average_eq_convolution]
        exact hkc.convolution _ f.hasCompactSupport
      exact h.comp_homeomorph ((Homeomorph.smulOfNeZero c hc.ne').trans (Homeomorph.addRight a)),
    fun _ _ => trivial⟩

section Pullback

variable {k : Point → ℝ} (hk : IsAveragingDensity k) (hks : ContDiff ℝ ∞ k)
  (hkc : HasCompactSupport k) {c : ℝ} (hc : 0 < c) (a : Point) {U : Opens Point}

/-- The pullback evaluates the average at the affine image. -/
theorem pullback_apply (f : 𝓓(U, ℂ)) (x : Point) :
    pullback hks hkc hc a f x = average k f (c • x + a) := rfl

include hk in
/-- Coordinate derivatives of a pullback. -/
theorem coordDeriv_pullback (f : 𝓓(U, ℂ)) (i : Fin 3) :
    coordDeriv ⊤ i (pullback hks hkc hc a f) =
      (c : ℂ) • pullback hks hkc hc a (coordDeriv U i f) := by
  apply TestFunction.ext
  intro x
  obtain ⟨h1, h2⟩ := fderiv_average hk f i (c • x + a)
  have hA : HasFDerivAt (fun x : Point => c • x + a) (c • ContinuousLinearMap.id ℝ Point) x :=
    ((hasFDerivAt_id x).const_smul c).add_const a
  have h3 := h1.comp x hA
  rw [coordDeriv_apply]
  change fderiv ℝ (average k f ∘ fun x : Point => c • x + a) x (frame i) = _
  rw [h3.fderiv]
  change fderiv ℝ (average k f) (c • x + a) (c • frame i) =
    (c : ℂ) * pullback hks hkc hc a (coordDeriv U i f) x
  rw [map_smul, h2, pullback_apply, Complex.real_smul]

include hk in
/-- The Laplacian of a pullback. -/
theorem testLaplacian_pullback (f : 𝓓(U, ℂ)) :
    testLaplacian ⊤ (pullback hks hkc hc a f) =
      ((c ^ 2 : ℝ) : ℂ) • pullback hks hkc hc a (testLaplacian U f) := by
  have hsum : pullback hks hkc hc a (testLaplacian U f) =
      ∑ i, pullback hks hkc hc a (coordDeriv U i (coordDeriv U i f)) := by
    apply TestFunction.ext
    intro x
    have h1 : (∑ i, pullback hks hkc hc a (coordDeriv U i (coordDeriv U i f))) x =
        ∑ i, pullback hks hkc hc a (coordDeriv U i (coordDeriv U i f)) x := by simp
    rw [h1]
    simp only [pullback_apply, average]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have h2 : testLaplacian U f y = ∑ i, coordDeriv U i (coordDeriv U i f) y := by
        rw [testLaplacian_eq]; simp
      simp only [h2, Finset.mul_sum]
    · intro i _
      exact integrable_average hk
        ((coordDeriv U i (coordDeriv U i f)).continuous.memLp_of_hasCompactSupport
          (coordDeriv U i (coordDeriv U i f)).hasCompactSupport) _
  rw [testLaplacian_eq, hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDeriv_pullback hk, map_smul, coordDeriv_pullback hk, smul_smul]
  congr 1
  push_cast
  ring

/-- The averaging operator applied to a test is represented by the average of the test. -/
theorem averaging_testLp_coeFn (f : 𝓓(U, ℂ)) :
    (averaging k hk (testLp U f) : Point → ℂ) =ᵐ[volume] average k f := by
  rw [← average_congr_ae (testLp_coeFn f)]
  exact averaging_coeFn hk _

/-- Averaging a test and pairing it with a dilation is pairing the pullback. -/
theorem inner_averaging_dilate (f : 𝓓(U, ℂ)) (u : Ambient ℂ) :
    inner ℂ (averaging k hk (testLp U f)) (dilate hc a u) =
      ((c ^ 3 : ℝ) : ℂ) * inner ℂ (testLp ⊤ (pullback hks hkc hc a f)) u := by
  let F : Point → ℂ := fun x => starRingEnd ℂ (pullback hks hkc hc a f x) * u x
  have hF : AEStronglyMeasurable F volume :=
    (Complex.continuous_conj.comp
      (pullback hks hkc hc a f).continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  have h1 : inner ℂ (testLp ⊤ (pullback hks hkc hc a f)) u = ∫ x, F x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [testLp_coeFn (pullback hks hkc hc a f)] with x hx
    rw [hx, RCLike.inner_apply']
  rw [h1, ← integral_comp_unscale hc a hF, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [averaging_testLp_coeFn hk f, (memLp_comp_unscale hc a u).coeFn_toLp]
    with y hy1 hy2
  have hy3 : dilate hc a u y = u (unscale c a y) := hy2
  rw [hy1, hy3, RCLike.inner_apply']
  simp only [F, pullback_apply, scale_unscale hc]

include hk in
/-- The norm of a pullback. -/
theorem norm_sq_pullback_le (f : 𝓓(U, ℂ)) :
    c ^ 3 * ‖testLp ⊤ (pullback hks hkc hc a f)‖ ^ 2 ≤ ‖testLp U f‖ ^ 2 := by
  let F : Point → ℂ := fun x =>
    starRingEnd ℂ (pullback hks hkc hc a f x) * pullback hks hkc hc a f x
  have hF : AEStronglyMeasurable F volume :=
    ((Complex.continuous_conj.comp (pullback hks hkc hc a f).continuous).mul
      (pullback hks hkc hc a f).continuous).aestronglyMeasurable
  have h1 : inner ℂ (averaging k hk (testLp U f)) (averaging k hk (testLp U f)) =
      ((c ^ 3 : ℝ) : ℂ) * inner ℂ (testLp ⊤ (pullback hks hkc hc a f))
        (testLp ⊤ (pullback hks hkc hc a f)) := by
    rw [inner_testLp, ← integral_comp_unscale hc a hF, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [averaging_testLp_coeFn hk f] with y hy
    rw [hy, RCLike.inner_apply']
    simp only [F, pullback_apply, scale_unscale hc]
  have h2 := congrArg Complex.re h1
  rw [re_inner_self, Complex.re_ofReal_mul, re_inner_self] at h2
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((averaging k hk).le_of_opNorm_le (norm_averaging_le hk) _).trans_eq (one_mul _)) 2

include hk in
/-- The gradient norm of a pullback. -/
theorem norm_sq_gradient_pullback_le (f : 𝓓(U, ℂ)) :
    c * ‖testEnergy ⊤ (pullback hks hkc hc a f)‖ ^ 2 ≤ ‖testEnergy U f‖ ^ 2 := by
  have h (V : Opens Point) (g : 𝓓(V, ℂ)) :
      ‖testEnergy V g‖ ^ 2 = ∑ i, ‖testLp V (coordDeriv V i g)‖ ^ 2 := by
    rw [← re_inner_self, inner_gradient, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => re_inner_self _
  rw [h, h, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coordDeriv_pullback hk, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc]
  calc _ = c ^ 3 * ‖testLp ⊤ (pullback hks hkc hc a (coordDeriv U i f))‖ ^ 2 := by ring
    _ ≤ _ := norm_sq_pullback_le hk hks hkc hc a _

end Pullback

/-- The contraction towards an interior point followed by averaging sends functions supported in a
bounded convex open set to tests of this set. -/
theorem exists_test_eq_averaging_dilate {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) (hconv : Convex ℝ (U : Set Point))
    {k : Point → ℝ} (hk : IsAveragingDensity k) (hks : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k) {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) {x₀ : Point}
    (hball : Metric.closedBall x₀ r ⊆ U) (hsupp : ∀ x, k x ≠ 0 → ‖x‖ ≤ (1 - c) * r)
    (u : Physical U) : ∃ φ : 𝓓(U, ℂ),
      testLp U φ = averaging k hk (dilate hc ((1 - c) • x₀) u) := by
  set a : Point := (1 - c) • x₀
  have hc2 : 0 < 1 - c := by linarith
  let v : Point → ℂ := fun y => (u : Ambient ℂ) (unscale c a y)
  have hv : MemLp v 2 volume := memLp_comp_unscale hc a u
  let K : Set Point := (fun p : Point × Point => c • p.1 + (1 - c) • p.2) ''
    (closure (U : Set Point) ×ˢ Metric.closedBall x₀ r)
  have hK : IsCompact K :=
    (hU.isCompact_closure.prod (isCompact_closedBall x₀ r)).image (by fun_prop)
  have hKU : K ⊆ U := by
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have h := hconv.combo_closure_interior_subset_interior hc.le hc2 (by ring)
      (Set.add_mem_add (Set.smul_mem_smul_set hp1)
        (Set.smul_mem_smul_set (by rw [U.isOpen.interior_eq]; exact hball hp2)))
    rwa [U.isOpen.interior_eq] at h
  have hzero : ∀ᵐ y ∂(volume : Measure Point), unscale c a y ∉ U → v y = 0 := by
    have h := ae_zero_of_mem_physical u.2
    exact (measurePreserving_unscale hc a).quasiMeasurePreserving.ae (Measure.ae_smul_measure h _)
  have hsub : Function.support (average k v) ⊆ K := by
    intro y hy
    by_contra hyK
    apply hy
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with z hz
    by_cases hzU : unscale c a z ∈ U
    · have hk0 : k (y - z) = 0 := by
        by_contra hne
        apply hyK
        refine ⟨(unscale c a z, x₀ + (1 - c)⁻¹ • (y - z)), ⟨subset_closure hzU, ?_⟩, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
            Real.norm_eq_abs, abs_of_pos hc2, inv_mul_le_iff₀ hc2]
          exact hsupp _ hne
        · change c • unscale c a z + (1 - c) • (x₀ + (1 - c)⁻¹ • (y - z)) = y
          rw [smul_add, smul_inv_smul₀ hc2.ne', ← add_assoc]
          change c • unscale c a z + a + (y - z) = y
          rw [scale_unscale hc, add_sub_cancel]
      rw [hk0, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
    · rw [hz hzU, mul_zero, Pi.zero_apply]
  have hts : tsupport (average k v) ⊆ K := closure_minimal hsub hK.isClosed
  let φ : 𝓓(U, ℂ) := ⟨average k v,
    contDiff_average hks hkc (hv.locallyIntegrable one_le_two),
    hK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hKU⟩
  refine ⟨φ, ?_⟩
  apply Lp.ext
  have h1 : (averaging k hk (dilate hc a u) : Point → ℂ) =ᵐ[volume] average k v := by
    rw [← average_congr_ae hv.coeFn_toLp]
    exact averaging_coeFn hk _
  exact (testLp_coeFn φ).trans h1.symm

end HearingTetrahedra.HeatTrace
