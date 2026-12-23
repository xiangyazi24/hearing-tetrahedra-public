import HearingTetrahedra.Wave.LocalModel.EigenfunctionFamilies
import HearingTetrahedra.Wave.LocalModel.Restriction
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Parseval identity on test functions

If the coefficients of the smooth functions of compact support satisfy the Parseval identity on
an open set `U`, the coefficients extend to a bounded operator on the square integrable
functions which preserves inner products of functions on `U`. A family of generalized
eigenfunctions with this property represents the Dirichlet form of `U`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- The Parseval identity on `U` for smooth functions of compact support in space. -/
def ParsevalOn (F : GapModes) (U : Opens Point) : Prop :=
  ∀ f : 𝓓((⊤ : Opens Point), ℂ),
    Integrable (fun a => ‖F.coefficient f a‖ ^ 2) F.measure ∧
      ∫ a, ‖F.coefficient f a‖ ^ 2 ∂F.measure = ∫ x in (U : Set Point), ‖f x‖ ^ 2

variable {F : GapModes} {U : Opens Point}

private theorem sq_norm_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (p : Lp ℂ 2 μ) :
    ‖p‖ ^ 2 = ∫ a, ‖p a‖ ^ 2 ∂μ := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) p
  rw [L2.inner_def] at h1
  have h2 : ∫ a, ⟪p a, p a⟫_ℂ ∂μ = ((∫ a, ‖p a‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext a
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h2] at h1
  have h3 : ((∫ a, ‖p a‖ ^ 2 ∂μ : ℝ) : ℂ) = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1]
    push_cast
    rfl
  exact (Complex.ofReal_injective h3).symm

private theorem coefficient_memLp (hP : ParsevalOn F U) (f : 𝓓((⊤ : Opens Point), ℂ)) :
    MemLp (F.coefficient f) 2 F.measure :=
  (memLp_two_iff_integrable_sq_norm (measurable_coefficient F
    (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport))).mpr (hP f).1

/-- The coefficients of test functions as a linear map. -/
private def testTransform (hP : ParsevalOn F U) (hc : ∀ a, Continuous (F.mode a)) :
    𝓓((⊤ : Opens Point), ℂ) →ₗ[ℂ] Spectral F where
  toFun f := (coefficient_memLp hP f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun a => ?_)
    have hi (h : 𝓓((⊤ : Opens Point), ℂ)) : Integrable fun x => conj (F.mode a x) * h x :=
      ((Complex.continuous_conj.comp (hc a)).mul h.continuous).integrable_of_hasCompactSupport
        h.hasCompactSupport.mul_left
    change ∫ x, conj (F.mode a x) * (f x + g x) = _
    simp only [mul_add]
    exact integral_add (hi f) (hi g)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun a => ?_)
    change ∫ x, conj (F.mode a x) * (c * f x) = c * ∫ x, conj (F.mode a x) * f x
    rw [← integral_const_mul]
    congr 1
    funext x
    ring

private theorem sq_norm_testTransform (hP : ParsevalOn F U) (hc : ∀ a, Continuous (F.mode a))
    (f : 𝓓((⊤ : Opens Point), ℂ)) :
    ‖testTransform hP hc f‖ ^ 2 = ∫ x in (U : Set Point), ‖f x‖ ^ 2 := by
  rw [sq_norm_eq, ← (hP f).2]
  apply integral_congr_ae
  filter_upwards [(coefficient_memLp hP f).coeFn_toLp] with a ha
  change ‖(coefficient_memLp hP f).toLp _ a‖ ^ 2 = _
  rw [ha]

private theorem norm_testTransform_le (hP : ParsevalOn F U) (hc : ∀ a, Continuous (F.mode a))
    (f : 𝓓((⊤ : Opens Point), ℂ)) : ‖testTransform hP hc f‖ ≤ 1 * ‖testLp ⊤ f‖ := by
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h1 : MemLp f 2 volume := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have h2 : ‖testLp ⊤ f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    rw [sq_norm_eq]
    apply integral_congr_ae
    filter_upwards [coeFn_testLp f] with x hx
    rw [hx]
  rw [sq_norm_testTransform, h2]
  exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm h1.1).mp h1)
    (.of_forall fun x => sq_nonneg _)

/-- The bounded operator that gives the coefficients. -/
def parsevalTransform (hP : ParsevalOn F U) (hc : ∀ a, Continuous (F.mode a)) :
    Ambient ℂ →L[ℂ] Spectral F :=
  (testTransform hP hc).extendOfNorm (testLp (V := ℂ) (⊤ : Opens Point))

private theorem parsevalTransform_test (hP : ParsevalOn F U) (hc : ∀ a, Continuous (F.mode a))
    (f : 𝓓((⊤ : Opens Point), ℂ)) :
    parsevalTransform hP hc (testLp ⊤ f) = testTransform hP hc f :=
  LinearMap.extendOfNorm_eq denseRange_testLp ⟨1, norm_testTransform_le hP hc⟩ f

/-- The operator gives the coefficients of test functions. -/
theorem isTransform_parseval (hP : ParsevalOn F U) (hc : ∀ a, Continuous (F.mode a)) :
    IsTransform F (parsevalTransform hP hc) := by
  intro f
  rw [parsevalTransform_test]
  exact (coefficient_memLp hP f).coeFn_toLp

/-- The norm of the image is the norm of the restriction to `U`. -/
private theorem norm_eq_restrict (hP : ParsevalOn F U) (hc : ∀ a, Continuous (F.mode a))
    (v : Ambient ℂ) : ‖parsevalTransform hP hc v‖ =
      ‖LpToLpRestrictCLM Point ℂ ℂ (volume : Measure Point) 2 (U : Set Point) v‖ := by
  let R := LpToLpRestrictCLM Point ℂ ℂ (volume : Measure Point) 2 (U : Set Point)
  refine denseRange_testLp.induction_on (p := fun v => ‖parsevalTransform hP hc v‖ = ‖R v‖) v
    (isClosed_eq (parsevalTransform hP hc).continuous.norm R.continuous.norm) fun f => ?_
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [parsevalTransform_test, sq_norm_testTransform, sq_norm_eq]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (U : Set Point) (testLp ⊤ f),
    ae_restrict_of_ae (coeFn_testLp f)] with x h2 h3
  rw [h2, h3]

/-- The operator preserves the norm of functions on `U`. -/
private theorem norm_parsevalTransform (hP : ParsevalOn F U) (hc : ∀ a, Continuous (F.mode a))
    {w : Ambient ℂ} (hw : ∀ᵐ x, x ∉ (U : Set Point) → w x = 0) :
    ‖parsevalTransform hP hc w‖ = ‖w‖ := by
  rw [norm_eq_restrict]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq_norm_eq, sq_norm_eq]
  have h2 : ∫ x, ‖w x‖ ^ 2 = ∫ x in (U : Set Point), ‖w x‖ ^ 2 := by
    rw [← integral_indicator U.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    by_cases h : x ∈ (U : Set Point)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hx h, norm_zero]
      norm_num
  rw [h2]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (U : Set Point) w] with x h3
  rw [h3]

/-- The operator annihilates functions that vanish on `U`. -/
private theorem parsevalTransform_zero (hP : ParsevalOn F U) (hc : ∀ a, Continuous (F.mode a))
    {w : Ambient ℂ} (hw : ∀ᵐ x, x ∈ (U : Set Point) → w x = 0) :
    parsevalTransform hP hc w = 0 := by
  have h2 : LpToLpRestrictCLM Point ℂ ℂ (volume : Measure Point) 2 (U : Set Point) w = 0 := by
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ (U : Set Point) w,
      (ae_restrict_iff' U.isOpen.measurableSet).mpr hw, Lp.coeFn_zero (E := ℂ) (p := 2)
        (μ := volume.restrict (U : Set Point))] with x h3 h4 h5
    exact h3.trans (h4.trans h5.symm)
  rw [← norm_eq_zero, norm_eq_restrict, h2, norm_zero]

/-- A family of generalized eigenfunctions with the Parseval identity on test functions
represents the Dirichlet form. -/
theorem represents_of_parseval (hF : ∀ a, IsEigenfunction U (F.frequency a) (F.mode a))
    (hP : ParsevalOn F U) : Represents F U := by
  have hc (a : ModeIndex) : Continuous (F.mode a) := (hF a).continuous
  let T := parsevalTransform hP hc
  have hT : IsTransform F T := isTransform_parseval hP hc
  have hloc (a : ModeIndex) (R : ℝ) :
      IntegrableOn (fun x => ‖F.mode a x‖ ^ 2) (Metric.closedBall (0 : Point) R) :=
    ((hc a).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  apply represents_of_eigenfunctions hF T fun u hu hu' => hT.coeFn hloc hu hu'
  intro v w hw
  let S := cut U U.isOpen.measurableSet
  have hcut (z : Ambient ℂ) : ∀ᵐ x, x ∉ (U : Set Point) → S z x = 0 := by
    filter_upwards [coeFn_cut U U.isOpen.measurableSet z] with x hx hxU
    rw [hx, indicator_of_notMem hxU]
  have hSw : S w = w := by
    apply Lp.ext
    filter_upwards [coeFn_cut U U.isOpen.measurableSet w, hw] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ (U : Set Point)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, h2 hx]
  have hTv : T v = T (S v) := by
    rw [← sub_eq_zero, ← map_sub]
    apply parsevalTransform_zero
    filter_upwards [Lp.coeFn_sub v (S v), coeFn_cut U U.isOpen.measurableSet v] with x h1 h2 hx
    rw [h1, Pi.sub_apply, h2, indicator_of_mem hx, sub_self]
  have hnorm (z : Ambient ℂ) : ‖T (S z)‖ = ‖S z‖ := norm_parsevalTransform hP hc (hcut z)
  have h1 : ⟪T (S v), T (S w)⟫_ℂ = ⟪S v, S w⟫_ℂ := by
    rw [inner_eq_sum_norm_sq_div_four (T (S v)), inner_eq_sum_norm_sq_div_four (S v)]
    simp only [← map_add, ← map_sub, ← map_smul, hnorm]
  calc
    ⟪T v, T w⟫_ℂ = ⟪T (S v), T (S w)⟫_ℂ := by rw [← hTv, hSw]
    _ = ⟪S v, S w⟫_ℂ := h1
    _ = ⟪v, w⟫_ℂ := by rw [inner_cut_left, hSw, hSw]

end HearingTetrahedra.Wave.LocalModel
