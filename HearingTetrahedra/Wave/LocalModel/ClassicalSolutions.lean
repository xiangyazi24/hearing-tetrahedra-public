import HearingTetrahedra.Wave.LocalModel.SolutionSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Classical solutions which vanish on the boundary

A continuous function which vanishes off an open set `U`, is smooth in `U` and is square
integrable together with its gradient lies in the Dirichlet form domain of `U`; no regularity of
the boundary is needed. It is approximated by smooth functions of its values which vanish for
small values, cut off at infinity. If its Laplacian in `U` is square integrable as well, the
function solves the weak equation.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

variable {U : Opens Point}

section Truncation

/-- A smooth function equal to the identity for large arguments and to zero for small
ones. -/
def truncation (t : ℝ) : ℝ := t * Real.smoothTransition (t ^ 2 - 1)

/-- The derivative of the truncation. -/
def truncationDeriv (t : ℝ) : ℝ :=
  Real.smoothTransition (t ^ 2 - 1) + t * (deriv Real.smoothTransition (t ^ 2 - 1) * (2 * t))

/-- The truncation is smooth. -/
theorem contDiff_truncation : ContDiff ℝ ∞ truncation :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.pow 2).sub contDiff_const))

/-- The derivative of the truncation. -/
theorem hasDerivAt_truncation (t : ℝ) : HasDerivAt truncation (truncationDeriv t) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const 1
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by simp) (t ^ 2 - 1)).hasDerivAt
  have h3 := (hasDerivAt_id t).mul (h2.comp t h1)
  rw [one_mul] at h3
  exact h3

/-- Small values are cut to zero. -/
theorem truncation_eq_zero {t : ℝ} (ht : |t| ≤ 1) : truncation t = 0 := by
  have h1 : t ^ 2 - 1 ≤ 0 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  rw [truncation, Real.smoothTransition.zero_of_nonpos h1, mul_zero]

/-- Large values are unchanged. -/
theorem truncation_eq_self {t : ℝ} (ht : 2 ≤ |t|) : truncation t = t := by
  have h1 : 1 ≤ t ^ 2 - 1 := by
    rw [← sq_abs]
    nlinarith
  rw [truncation, Real.smoothTransition.one_of_one_le h1, mul_one]

/-- The derivative is one at large arguments. -/
theorem truncationDeriv_eq_one {t : ℝ} (ht : 2 < |t|) : truncationDeriv t = 1 := by
  have h1 : truncation =ᶠ[𝓝 t] fun t => t := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
    exact truncation_eq_self (le_of_lt hs)
  exact (hasDerivAt_truncation t).unique ((hasDerivAt_id t).congr_of_eventuallyEq h1)

/-- The truncation does not increase absolute values. -/
theorem abs_truncation_le (t : ℝ) : |truncation t| ≤ |t| := by
  rw [truncation, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg t) (Real.smoothTransition.le_one _)

/-- The derivative of the truncation is bounded. -/
theorem exists_truncationDeriv_bound : ∃ c, ∀ t, |truncationDeriv t| ≤ c := by
  have hc : Continuous truncationDeriv := by
    have h1 : truncationDeriv = deriv truncation :=
      funext fun t => (hasDerivAt_truncation t).deriv.symm
    rw [h1]
    exact contDiff_truncation.continuous_deriv (by simp)
  obtain ⟨c, hcb⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max c 1, fun t => ?_⟩
  by_cases ht : |t| ≤ 2
  · exact (hcb t (abs_le.mp ht)).trans (le_max_left _ _)
  · rw [truncationDeriv_eq_one (not_le.mp ht), abs_one]
    exact le_max_right _ _

end Truncation

/-- The differential of a real function vanishes almost everywhere on its zero set. -/
theorem ae_fderiv_eq_zero {h : Point → ℝ} (hc : Continuous h)
    (hd : ∀ x ∈ (U : Set Point), DifferentiableAt ℝ h x) :
    ∀ᵐ x, x ∈ (U : Set Point) → h x = 0 → fderiv ℝ h x = 0 := by
  let v : Point := frame 0
  have hv : v ≠ 0 := frame.orthonormal.ne_zero 0
  let S : Set Point := U ∩ {x | h x = 0}
  have hS : MeasurableSet S :=
    U.isOpen.measurableSet.inter (isClosed_eq hc continuous_const).measurableSet
  have h1 : ApproximatesLinearOn (fun x => h x • v) (0 : Point →L[ℝ] Point) S 0 := by
    intro x hx y hy
    have hx0 : h x = 0 := hx.2
    have hy0 : h y = 0 := hy.2
    simp [hx0, hy0]
  have h2 := h1.norm_fderiv_sub_le volume hS (fun x => (fderiv ℝ h x).smulRight v)
    fun x hx => ((hd x hx.1).hasFDerivAt.smul_const v).hasFDerivWithinAt
  rw [ae_restrict_iff' hS] at h2
  filter_upwards [h2] with x hx hxU hx0
  have h3 := hx ⟨hxU, hx0⟩
  rw [sub_zero, nonpos_iff_eq_zero, nnnorm_eq_zero] at h3
  ext y
  have h4 := congrArg (fun L : Point →L[ℝ] Point => L y) h3
  exact (smul_eq_zero.mp h4).resolve_right hv

/-- Dominated convergence in square mean. -/
theorem tendsto_toLp_of_dominated {V : Type*} [NormedAddCommGroup V] {f : ℕ → Point → V}
    {g : Point → V} (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume) {b : Point → ℝ}
    (hb : MemLp b 2 volume) (hbd : ∀ n, ∀ᵐ x, ‖f n x - g x‖ ≤ b x)
    (hlim : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ^ 2) atTop (𝓝 0) := by
    have h0 : ∫ _ : Point, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    apply tendsto_integral_of_dominated_convergence fun x => b x ^ 2
    · exact fun n => ((hf n).sub hg).aestronglyMeasurable.norm.pow 2
    · simpa using hb.integrable_sq
    · intro n
      filter_upwards [hbd n] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    · filter_upwards [hlim] with x hx
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hx).pow 2
      simpa using h1
  have hnorm (n : ℕ) : ‖(hf n).toLp (f n) - hg.toLp g‖ =
      Real.sqrt (∫ x, ‖f n x - g x‖ ^ 2) := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp,
      ((hf n).sub hg).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    norm_num
  simp only [hnorm]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hsq
  rwa [Real.sqrt_zero] at h2

/-- The complex gradient of a real differential. -/
def realSamples : (Point →L[ℝ] ℝ) →L[ℝ] Jet :=
  (samples.restrictScalars ℝ).comp (ContinuousLinearMap.compL ℝ Point ℝ ℂ Complex.ofRealCLM)

/-- The approximating test functions of a real function vanishing off `U`. -/
private theorem exists_test {h : Point → ℝ} (hc : Continuous h)
    (h0 : ∀ x ∉ (U : Set Point), h x = 0)
    (hs : ContDiffOn ℝ ∞ h U) {χ : Point → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {m : ℝ} (hm : 0 < m) : ∃ f : 𝓓(U, ℂ),
      (∀ x, f x = ((χ x * (m⁻¹ * truncation (m * h x)) : ℝ) : ℂ)) ∧
      ∀ x, samples (fderiv ℝ f x) = (U : Set Point).indicator (fun x =>
        realSamples ((χ x * truncationDeriv (m * h x)) • fderiv ℝ h x +
          (m⁻¹ * truncation (m * h x)) • fderiv ℝ χ x)) x := by
  let q : Point → ℝ := fun x => χ x * (m⁻¹ * truncation (m * h x))
  have hzero (x : Point) (hx : |h x| < m⁻¹) : q =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt hc.abs continuous_const).mem_nhds hx] with y hy
    have h1 : |m * h y| ≤ 1 := by
      rw [abs_mul, abs_of_pos hm]
      calc
        _ ≤ m * m⁻¹ := mul_le_mul_of_nonneg_left (le_of_lt hy) hm.le
        _ = 1 := mul_inv_cancel₀ hm.ne'
    simp only [q, truncation_eq_zero h1, mul_zero, Pi.zero_apply]
  have hoff (x : Point) (hx : x ∉ (U : Set Point)) : |h x| < m⁻¹ := by
    rw [h0 x hx, abs_zero]
    exact inv_pos.mpr hm
  have hat (x : Point) (hx : x ∈ (U : Set Point)) : ContDiffAt ℝ ∞ h x :=
    hs.contDiffAt (U.isOpen.mem_nhds hx)
  have hq : ContDiff ℝ ∞ q := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ (U : Set Point)
    · exact hχ.contDiffAt.mul (contDiffAt_const.mul
        (contDiff_truncation.contDiffAt.comp x (contDiffAt_const.mul (hat x hx))))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero x (hoff x hx))
  have hqU : tsupport q ⊆ U := by
    intro x hx
    by_contra hxU
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hzero x (hoff x hxU))) hx
  have hqd (x : Point) (hx : x ∈ (U : Set Point)) :
      HasFDerivAt q ((χ x * truncationDeriv (m * h x)) • fderiv ℝ h x +
        (m⁻¹ * truncation (m * h x)) • fderiv ℝ χ x) x := by
    have h1 := ((hat x hx).differentiableAt (by simp)).hasFDerivAt.const_mul m
    have h2 := ((hasDerivAt_truncation (m * h x)).comp_hasFDerivAt x h1).const_mul m⁻¹
    have h3 := (hχ.differentiable (by simp) x).hasFDerivAt.mul h2
    refine h3.congr_fderiv ?_
    ext y
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    field_simp
  let f : 𝓓(U, ℂ) := ⟨fun x => (q x : ℂ), Complex.ofRealCLM.contDiff.comp hq,
    (hχc.mul_right (f' := fun x => m⁻¹ * truncation (m * h x))).comp_left Complex.ofReal_zero,
    (closure_mono (Function.support_comp_subset Complex.ofReal_zero q)).trans hqU⟩
  refine ⟨f, fun x => rfl, fun x => ?_⟩
  by_cases hx : x ∈ (U : Set Point)
  · rw [indicator_of_mem hx]
    have h1 : HasFDerivAt f (Complex.ofRealCLM.comp _) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hqd x hx)
    rw [h1.fderiv]
    rfl
  · rw [indicator_of_notMem hx]
    have h1 : (f : Point → ℂ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hzero x (hoff x hx)] with y hy
      change ((q y : ℝ) : ℂ) = 0
      rw [hy, Pi.zero_apply, Complex.ofReal_zero]
    rw [h1.fderiv_eq, fderiv_const_apply, map_zero]

/-- A continuous real function that vanishes off `U` and is smooth in `U` lies in the form
domain if the function and its gradient are square integrable. -/
theorem inForm_real {h : Point → ℝ} (hc : Continuous h) (h0 : ∀ x ∉ (U : Set Point), h x = 0)
    (hs : ContDiffOn ℝ ∞ h U) (h2 : MemLp (fun x => (h x : ℂ)) 2 volume)
    (hG : MemLp ((U : Set Point).indicator fun x => realSamples (fderiv ℝ h x)) 2 volume) :
    InForm U (h2.toLp _) (hG.toLp _) := by
  let χ : ContDiffBump (0 : Point) := ⟨1, 2, one_pos, one_lt_two⟩
  let c (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hcpos (n : ℕ) : 0 < c n := by positivity
  have hc1 (n : ℕ) : c n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  let η (n : ℕ) (x : Point) : ℝ := χ (c n • x)
  have hη (n : ℕ) : ContDiff ℝ ∞ (η n) := χ.contDiff.comp (contDiff_const_smul (c n))
  have hηc (n : ℕ) : HasCompactSupport (η n) :=
    χ.hasCompactSupport.comp_smul (hcpos n).ne'
  have hη1 (n : ℕ) (x : Point) : |η n x| ≤ 1 := by
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  obtain ⟨K, hK⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((χ.contDiff : ContDiff ℝ ∞ χ).continuous_fderiv (by simp))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hηd (n : ℕ) (x : Point) : ‖fderiv ℝ (η n) x‖ ≤ c n * K := by
    have h1 : fderiv ℝ (η n) x = c n • fderiv ℝ χ (c n • x) :=
      fderiv_comp_smul (f := (χ : Point → ℝ)) (c n)
    rw [h1, norm_smul, Real.norm_of_nonneg (hcpos n).le]
    exact mul_le_mul_of_nonneg_left (hK _) (hcpos n).le
  have hcl : Tendsto c atTop (𝓝 0) := by
    simpa [c, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hηl (x : Point) : ∀ᶠ n in atTop, η n x = 1 := by
    have h1 : Tendsto (fun n => c n • x) atTop (𝓝 0) := by
      simpa using hcl.smul_const x
    filter_upwards [h1 (Metric.closedBall_mem_nhds 0 one_pos)] with n hn
    exact χ.one_of_mem_closedBall hn
  have hlarge {t : ℝ} (ht : t ≠ 0) : ∀ᶠ n in atTop, 2 < |(c n)⁻¹ * t| := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * |t|) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
        (abs_pos.mpr ht)
    filter_upwards [h1.eventually_gt_atTop 2] with n hn
    rwa [abs_mul, abs_of_pos (inv_pos.mpr (hcpos n)), inv_inv]
  choose f hf hfd using fun n => exists_test hc h0 hs (hη n) (hηc n) (inv_pos.mpr (hcpos n))
  obtain ⟨κ, hκ⟩ := exists_truncationDeriv_bound
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0)
  have hτ (n : ℕ) (x : Point) : |((c n)⁻¹)⁻¹ * truncation ((c n)⁻¹ * h x)| ≤ |h x| := by
    rw [inv_inv, abs_mul, abs_of_pos (hcpos n)]
    calc
      _ ≤ c n * |(c n)⁻¹ * h x| := mul_le_mul_of_nonneg_left (abs_truncation_le _) (hcpos n).le
      _ = |h x| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hcpos n)), ← mul_assoc,
          mul_inv_cancel₀ (hcpos n).ne', one_mul]
  have hfm (n : ℕ) : MemLp (f n) 2 volume :=
    (f n).continuous.memLp_of_hasCompactSupport (f n).hasCompactSupport
  have hgm (n : ℕ) : MemLp (smoothGradient U (f n)) 2 volume :=
    (smoothGradient U (f n)).continuous.memLp_of_hasCompactSupport
      (smoothGradient U (f n)).hasCompactSupport
  have hval : Tendsto (fun n => testLp U (f n)) atTop (𝓝 (h2.toLp _)) := by
    refine tendsto_toLp_of_dominated hfm h2 (h2.norm.const_mul 2) (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · rw [hf, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have h1 : |η n x * (((c n)⁻¹)⁻¹ * truncation ((c n)⁻¹ * h x))| ≤ |h x| := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hη1 n x)).trans (hτ n x)
      calc
        _ ≤ _ := abs_sub _ _
        _ ≤ |h x| + |h x| := add_le_add h1 le_rfl
        _ = _ := by ring
    · apply tendsto_const_nhds.congr'
      rcases eq_or_ne (h x) 0 with hx | hx
      · refine .of_forall fun n => ?_
        have h3 : truncation 0 = 0 := truncation_eq_zero (by simp)
        change ((h x : ℝ) : ℂ) = f n x
        rw [hf, hx, mul_zero, h3, mul_zero, mul_zero]
      · filter_upwards [hηl x, hlarge hx] with n h3 h4
        rw [hf, h3, truncation_eq_self h4.le, one_mul, inv_mul_cancel_left₀
          (inv_ne_zero (hcpos n).ne')]
  have hgrad : Tendsto (fun n => gradientLp U (f n)) atTop (𝓝 (hG.toLp _)) := by
    let L : ℝ := ‖realSamples‖
    have hb : MemLp (fun x => (κ + 1) * ‖(U : Set Point).indicator
        (fun x => realSamples (fderiv ℝ h x)) x‖ + L * K * ‖(h x : ℂ)‖) 2 volume :=
      (hG.norm.const_mul _).add (h2.norm.const_mul _)
    refine tendsto_toLp_of_dominated hgm hG hb (fun n => .of_forall fun x => ?_) ?_
    · rw [smoothGradient_apply, hfd]
      by_cases hx : x ∈ (U : Set Point)
      · simp only [indicator_of_mem hx]
        rw [map_add, map_smul, map_smul, Complex.norm_real, Real.norm_eq_abs]
        have h3 : |η n x * truncationDeriv ((c n)⁻¹ * h x)| ≤ κ := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hη1 n x)).trans (hκ _)
        have h4 : ‖realSamples (fderiv ℝ (η n) x)‖ ≤ L * K := by
          refine (realSamples.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          exact (hηd n x).trans (mul_le_of_le_one_left hK0 (hc1 n))
        set z := realSamples (fderiv ℝ h x)
        set y := realSamples (fderiv ℝ (η n) x)
        calc
          _ ≤ ‖(η n x * truncationDeriv ((c n)⁻¹ * h x)) • z +
                (((c n)⁻¹)⁻¹ * truncation ((c n)⁻¹ * h x)) • y‖ + ‖z‖ := norm_sub_le _ _
          _ ≤ |η n x * truncationDeriv ((c n)⁻¹ * h x)| * ‖z‖ +
                |((c n)⁻¹)⁻¹ * truncation ((c n)⁻¹ * h x)| * ‖y‖ + ‖z‖ := by
            apply add_le_add _ le_rfl
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ κ * ‖z‖ + |h x| * (L * K) + ‖z‖ :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
              (mul_le_mul (hτ n x) h4 (norm_nonneg _) (abs_nonneg _))) le_rfl
          _ = _ := by ring
      · simp only [indicator_of_notMem hx, sub_zero, norm_zero, mul_zero, zero_add]
        positivity
    · have hdiff : ∀ x ∈ (U : Set Point), DifferentiableAt ℝ h x := fun x hx =>
        (hs.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
      filter_upwards [ae_fderiv_eq_zero hc hdiff] with x hx
      simp only [smoothGradient_apply, hfd]
      by_cases hxU : x ∈ (U : Set Point)
      · simp only [indicator_of_mem hxU]
        have h3 : Tendsto (fun n => (((c n)⁻¹)⁻¹ * truncation ((c n)⁻¹ * h x)) •
            realSamples (fderiv ℝ (η n) x)) atTop (𝓝 0) := by
          apply squeeze_zero_norm (a := fun n => |h x| * (L * (c n * K)))
          · intro n
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hτ n x) ((realSamples.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hηd n x) (norm_nonneg _))) (norm_nonneg _)
              (abs_nonneg _)
          · have h4 := (((hcl.mul_const K).const_mul L).const_mul |h x|)
            simpa using h4
        have h5 : Tendsto (fun n => (η n x * truncationDeriv ((c n)⁻¹ * h x)) •
            realSamples (fderiv ℝ h x)) atTop (𝓝 (realSamples (fderiv ℝ h x))) := by
          apply tendsto_const_nhds.congr'
          rcases eq_or_ne (h x) 0 with hx0 | hx0
          · refine .of_forall fun n => ?_
            change realSamples (fderiv ℝ h x) = _ • realSamples (fderiv ℝ h x)
            rw [hx hxU hx0, map_zero, smul_zero]
          · filter_upwards [hηl x, hlarge hx0] with n h6 h7
            rw [h6, truncationDeriv_eq_one h7, one_mul, one_smul]
        have h8 := h5.add h3
        rw [add_zero] at h8
        refine h8.congr fun n => ?_
        rw [map_add, map_smul, map_smul]
      · simp only [indicator_of_notMem hxU]
        exact tendsto_const_nhds
  exact InForm.of_tendsto (fun n => inForm_test (f n)) hval hgrad

end HearingTetrahedra.Wave.LocalModel
