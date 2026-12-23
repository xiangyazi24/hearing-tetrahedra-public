import HearingTetrahedra.Wave.LocalModel.Comparison
import HearingTetrahedra.Wave.LocalModel.SolutionSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The transform of a mode family and its resolvent

A bounded operator into the square integrable functions of the mode which gives the coefficients
of test functions gives the coefficients of all square integrable functions of bounded support.
A mode family with such a transform `T` represents the Dirichlet form of `U` as soon as
`T* (ω² + l²)⁻¹ T` is the weak resolvent for a set of sources with dense span.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- Smooth functions of compact support are dense among the square integrable functions. -/
theorem denseRange_testLp : DenseRange (testLp (V := ℂ) (⊤ : Opens Point)) := by
  have h : Dense {f : Ambient ℂ | ∃ g : Point → ℂ, f =ᵐ[volume] g ∧ HasCompactSupport g ∧
      ContDiff ℝ ∞ g} := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (by norm_num)
  refine h.mono ?_
  rintro f ⟨g, hfg, hgc, hgs⟩
  let q : 𝓓((⊤ : Opens Point), ℂ) := ⟨g, hgs, hgc, subset_univ _⟩
  refine ⟨q, Lp.ext ?_⟩
  exact (coeFn_testLp q).trans hfg.symm

/-- The space of square integrable functions of the mode. -/
abbrev Spectral (F : GapModes) := Lp ℂ 2 F.measure

/-- A bounded operator that gives the coefficients of test functions. -/
def IsTransform (F : GapModes) (T : Ambient ℂ →L[ℂ] Spectral F) : Prop :=
  ∀ f : 𝓓((⊤ : Opens Point), ℂ), T (testLp ⊤ f) =ᵐ[F.measure] F.coefficient f

/-- Coefficients of functions supported in a ball are inner products with the mode cut to
the ball. -/
private theorem coefficient_eq_inner (F : GapModes) {a : ModeIndex} {R : ℝ}
    (hm : MemLp ((Metric.closedBall (0 : Point) R).indicator (F.mode a)) 2 volume)
    {u : Point → ℂ} (hu : MemLp u 2 volume)
    (hR : Function.support u ⊆ Metric.closedBall 0 R) :
    F.coefficient u a = ⟪hm.toLp _, hu.toLp u⟫_ℂ := by
  rw [L2.inner_def, GapModes.coefficient]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp, hu.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
  by_cases hx : x ∈ Metric.closedBall (0 : Point) R
  · rw [indicator_of_mem hx]
  · rw [Function.notMem_support.mp fun h => hx (hR h), zero_mul, zero_mul]

/-- The transform gives the coefficients of every square integrable function of bounded
support. -/
theorem IsTransform.coeFn {F : GapModes} {T : Ambient ℂ →L[ℂ] Spectral F}
    (hT : IsTransform F T)
    (hloc : ∀ a R, IntegrableOn (fun x => ‖F.mode a x‖ ^ 2) (Metric.closedBall (0 : Point) R))
    {u : Point → ℂ} (hu : MemLp u 2 volume)
    (hu' : ∃ R, Function.support u ⊆ Metric.closedBall 0 R) :
    T (hu.toLp u) =ᵐ[F.measure] F.coefficient u := by
  obtain ⟨R, hR⟩ := hu'
  let χ : ContDiffBump (0 : Point) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let b : Weight := cutoffWeight χ χ.contDiff χ.hasCompactSupport
  have hb1 (x : Point) (hx : u x ≠ 0) : b x = 1 := by
    apply χ.one_of_mem_closedBall
    exact Metric.closedBall_subset_closedBall ((le_abs_self R).trans (by simp [χ])) (hR hx)
  have hb0 (x : Point) (hx : x ∉ Metric.closedBall (0 : Point) (|R| + 2)) : b x = 0 := by
    apply χ.zero_of_le_dist
    exact (not_le.mp fun h => hx (Metric.mem_closedBall.mpr h)).le
  have hbu : b.mul ℂ (hu.toLp u) = hu.toLp u := by
    apply Lp.ext
    filter_upwards [b.coeFn_mul (hu.toLp u), hu.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    by_cases hx : u x = 0
    · rw [hx, smul_zero]
    · rw [hb1 x hx, Complex.ofReal_one, one_smul]
  have hseq : ∃ g : ℕ → 𝓓((⊤ : Opens Point), ℂ),
      Tendsto (fun n => testLp ⊤ (g n)) atTop (𝓝 (hu.toLp u)) := by
    obtain ⟨s, hs, hs'⟩ := mem_closure_iff_seq_limit.mp (denseRange_testLp (hu.toLp u))
    choose g hg using hs
    exact ⟨g, by simpa only [hg] using hs'⟩
  obtain ⟨g, hg⟩ := hseq
  have hsub : tsupport b ∩ ((⊤ : Opens Point) : Set Point) ⊆ (⊤ : Opens Point) :=
    inter_subset_right
  let f : ℕ → 𝓓((⊤ : Opens Point), ℂ) := fun n => b.test hsub (g n)
  have hf : Tendsto (fun n => testLp ⊤ (f n)) atTop (𝓝 (hu.toLp u)) := by
    have h1 := ((b.mul ℂ).continuous.tendsto _).comp hg
    rw [hbu] at h1
    exact h1.congr fun n => (b.testLp_test hsub (g n)).symm
  have hfR (n : ℕ) : Function.support (f n) ⊆ Metric.closedBall 0 (|R| + 2) := by
    intro x hx
    by_contra h
    apply hx
    change (b x : ℂ) * g n x = 0
    rw [hb0 x h, Complex.ofReal_zero, zero_mul]
  have huR : Function.support u ⊆ Metric.closedBall 0 (|R| + 2) :=
    hR.trans (Metric.closedBall_subset_closedBall (by linarith [le_abs_self R]))
  have hlim (a : ModeIndex) :
      Tendsto (fun n => F.coefficient (f n) a) atTop (𝓝 (F.coefficient u a)) := by
    have hm : MemLp ((Metric.closedBall (0 : Point) (|R| + 2)).indicator (F.mode a)) 2
        volume := by
      rw [memLp_indicator_iff_restrict Metric.isClosed_closedBall.measurableSet]
      have h1 : Measurable (F.mode a) := F.measurable_mode.comp measurable_prodMk_left
      exact (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mpr (hloc a _)
    rw [coefficient_eq_inner F hm hu huR]
    have h2 (n : ℕ) : F.coefficient (f n) a = ⟪hm.toLp _, testLp ⊤ (f n)⟫_ℂ :=
      coefficient_eq_inner F hm
        ((f n).continuous.memLp_of_hasCompactSupport (f n).hasCompactSupport) (hfR n)
    simp only [h2]
    exact tendsto_const_nhds.inner hf
  have h1 : Tendsto (fun n => T (testLp ⊤ (f n))) atTop (𝓝 (T (hu.toLp u))) :=
    (T.continuous.tendsto _).comp hf
  obtain ⟨ns, hns, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h3 : ∀ᵐ a ∂F.measure, ∀ n, T (testLp ⊤ (f n)) a = F.coefficient (f n) a :=
    ae_all_iff.mpr fun n => hT (f n)
  filter_upwards [h2, h3] with a h4 h5
  refine tendsto_nhds_unique (h4.congr fun n => h5 (ns n)) ((hlim a).comp hns.tendsto_atTop)

section Multiplier

variable (F : GapModes) (l : ℝ)

/-- The resolvent factor of a mode. -/
def resolventFactor (a : ModeIndex) : ℝ := (F.frequency a ^ 2 + l ^ 2)⁻¹

private theorem factor_le (hl : 1 ≤ l) (a : ModeIndex) : ‖(resolventFactor F l a : ℂ)‖ ≤ 1 := by
  have h1 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have h2 : 1 ≤ F.frequency a ^ 2 + l ^ 2 := by nlinarith [sq_nonneg (F.frequency a)]
  rw [Complex.norm_real, resolventFactor, norm_inv, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ h2

private theorem factor_measurable : Measurable fun a => (resolventFactor F l a : ℂ) :=
  Complex.measurable_ofReal.comp ((F.measurable_frequency.pow_const 2).add_const _).inv

private theorem factor_memLp (hl : 1 ≤ l) (p : Spectral F) :
    MemLp (fun a => (resolventFactor F l a : ℂ) * p a) 2 F.measure := by
  refine (Lp.memLp p).of_le
    ((factor_measurable F l).aestronglyMeasurable.mul (Lp.aestronglyMeasurable p))
    (.of_forall fun a => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_le F l hl a)

/-- Multiplication by the resolvent factor. -/
def resolventMultiplier (hl : 1 ≤ l) : Spectral F →L[ℂ] Spectral F :=
  LinearMap.mkContinuous
    { toFun := fun p => (factor_memLp F l hl p).toLp _
      map_add' := fun p q => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add p q] with a ha
        rw [ha, Pi.add_apply, mul_add, Pi.add_apply]
      map_smul' := fun c p => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c p] with a ha
        rw [ha, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    1 fun p => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(factor_memLp F l hl p).coeFn_toLp] with a ha
      rw [LinearMap.coe_mk, AddHom.coe_mk, ha, norm_mul]
      exact mul_le_mul_of_nonneg_right (factor_le F l hl a) (norm_nonneg _)

/-- The multiplication by the resolvent factor, pointwise. -/
theorem coeFn_resolventMultiplier (hl : 1 ≤ l) (p : Spectral F) :
    resolventMultiplier F l hl p =ᵐ[F.measure] fun a => (resolventFactor F l a : ℂ) * p a :=
  (factor_memLp F l hl p).coeFn_toLp

/-- Multiplying `(ω² + l²) p` by the resolvent factor gives `p`. -/
theorem resolventMultiplier_eq (hl : 1 ≤ l) {p q : Spectral F}
    (h : ∀ᵐ a ∂F.measure, q a = ((F.frequency a ^ 2 + l ^ 2 : ℝ) : ℂ) * p a) :
    resolventMultiplier F l hl q = p := by
  apply Lp.ext
  filter_upwards [coeFn_resolventMultiplier F l hl q, h] with a h1 h2
  have h3 : F.frequency a ^ 2 + l ^ 2 ≠ 0 := by
    have : 1 ≤ l ^ 2 := one_le_pow₀ hl
    nlinarith [sq_nonneg (F.frequency a)]
  rw [h1, h2, ← mul_assoc, resolventFactor, ← Complex.ofReal_mul, inv_mul_cancel₀ h3,
    Complex.ofReal_one, one_mul]

end Multiplier

/-- The spectral resolvent of a transform. -/
def spectralResolvent {F : GapModes} (T : Ambient ℂ →L[ℂ] Spectral F) (l : ℝ) (hl : 1 ≤ l) :
    Ambient ℂ →L[ℂ] Ambient ℂ :=
  T.adjoint.comp ((resolventMultiplier F l hl).comp T)

/-- A family with a bounded transform whose spectral resolvent is the weak resolvent
represents the Dirichlet form. -/
theorem represents_of_transform {F : GapModes} {U : Opens Point}
    (T : Ambient ℂ →L[ℂ] Spectral F)
    (hT : ∀ (u : Point → ℂ) (hu : MemLp u 2 volume),
      (∃ R, Function.support u ⊆ Metric.closedBall 0 R) →
      T (hu.toLp u) =ᵐ[F.measure] F.coefficient u)
    (h : ∀ (l : ℝ) (hl : 1 ≤ l) (u : Ambient ℂ),
      ∃ G, Resolves U l u (spectralResolvent T l hl u) G) : Represents F U := by
  refine ⟨fun u hu hu' => ?_, fun l hl u v hu hv hu' hv' => ?_⟩
  · have h1 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (T (hu.toLp u)))
    refine h1.congr ?_
    filter_upwards [hT u hu hu'] with a ha
    rw [ha]
  · obtain ⟨G, hG⟩ := h l hl (hu.toLp u)
    refine ⟨_, G, hG, ?_⟩
    rw [spectralResolvent, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hT u hu hu', hT v hv hv',
      coeFn_resolventMultiplier F l hl (T (hu.toLp u))] with a h1 h2 h3
    rw [h3, h1, h2, RCLike.inner_apply, mul_assoc]
    rfl

end HearingTetrahedra.Wave.LocalModel
