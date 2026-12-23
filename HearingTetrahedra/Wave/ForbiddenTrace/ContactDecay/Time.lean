import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Wave
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Tested velocity waves

For a smooth time function `β` of compact support, the operator with symbol
`∫ β t * (sin (ω t) / ω)` is the tested solution with zero initial value. The tested wave
cosine is minus the same operator for the derivative of `β`. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate ContDiff

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open ForbiddenArc

/-- A smooth complex function of time with compact support. -/
structure TimeTest where
  /-- The function. -/
  toFun : ℝ → ℂ
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- Compact support. -/
  compact : HasCompactSupport toFun

namespace TimeTest

instance : CoeFun TimeTest fun _ => ℝ → ℂ := ⟨TimeTest.toFun⟩

variable (β : TimeTest)

/-- The product with a smooth function. -/
def times (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) : TimeTest :=
  ⟨fun t => φ t * β t, hφ.mul β.smooth, β.compact.mul_left⟩

/-- The derivative. -/
def der : TimeTest :=
  ⟨fun t => fderiv ℝ β t 1, (β.smooth.fderiv_right (m := ∞)
    (by rw [ENat.coe_top_add_one])).clm_apply contDiff_const, β.compact.fderiv_apply ℝ 1⟩

theorem hasDerivAt (t : ℝ) : HasDerivAt β (β.der t) t :=
  ((β.smooth.differentiable (by simp)) t).hasFDerivAt.hasDerivAt

/-- The product with time. -/
def time : TimeTest := β.times (fun t => (t : ℂ)) Complex.ofRealCLM.contDiff

/-- The product with the square of time. -/
def timeSq : TimeTest := β.times (fun t => (t : ℂ) ^ 2) (Complex.ofRealCLM.contDiff.pow 2)

@[simp] theorem time_apply (t : ℝ) : β.time t = (t : ℂ) * β t := rfl

@[simp] theorem timeSq_apply (t : ℝ) : β.timeSq t = (t : ℂ) ^ 2 * β t := rfl

/-- Products with continuous functions are integrable. -/
theorem integrable_mul {φ : ℝ → ℂ} (hφ : Continuous φ) : Integrable fun t => β t * φ t :=
  (β.smooth.continuous.mul hφ).integrable_of_hasCompactSupport β.compact.mul_right

/-- The first absolute moment. -/
def moment : ℝ := ∫ t, ‖β t‖ * |t|

theorem integrable_moment : Integrable fun t => ‖β t‖ * |t| :=
  (β.smooth.continuous.norm.mul continuous_abs).integrable_of_hasCompactSupport
    β.compact.norm.mul_right

/-- The symbol of the tested velocity wave. -/
def sinSymbol (w : ℝ) : ℂ := ∫ t, β t * ((Real.sin (w * t) / w : ℝ) : ℂ)

theorem sinSymbol_linear {β γ ρ : TimeTest} {c : ℂ} (h : ∀ t, β t = c * γ t + ρ t) (w : ℝ) :
    β.sinSymbol w = c * γ.sinSymbol w + ρ.sinSymbol w := by
  have hc : Continuous fun t : ℝ => ((Real.sin (w * t) / w : ℝ) : ℂ) := by fun_prop
  unfold sinSymbol
  rw [← integral_const_mul, ← integral_add ((γ.integrable_mul hc).const_mul c)
    (ρ.integrable_mul hc)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change β t * _ = _
  rw [h t]
  ring

/-- The symbol of the tested wave cosine. -/
def cosSymbol (w : ℝ) : ℂ := ∫ t, β t * ((Real.cos (w * t) : ℝ) : ℂ)

theorem norm_sinSymbol_le {w : ℝ} (hw : 0 < w) : ‖β.sinSymbol w‖ ≤ β.moment := by
  refine norm_integral_le_of_norm_le β.integrable_moment (.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hw]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [div_le_iff₀ hw]
  calc |Real.sin (w * t)| ≤ |w * t| := Real.abs_sin_le_abs
    _ = |t| * w := by rw [abs_mul, abs_of_pos hw, mul_comm]

/-- Integration by parts in time. -/
theorem cosSymbol_eq {w : ℝ} (hw : 0 < w) : β.cosSymbol w = -β.der.sinSymbol w := by
  have h1 (t : ℝ) : HasDerivAt (fun t => ((Real.sin (w * t) / w : ℝ) : ℂ))
      ((Real.cos (w * t) : ℝ) : ℂ) t := by
    refine HasDerivAt.ofReal_comp ?_
    refine (((hasDerivAt_id' t).const_mul w).sin.div_const w).congr_deriv ?_
    field_simp
  have hc1 : Continuous fun t : ℝ => ((Real.sin (w * t) / w : ℝ) : ℂ) := by fun_prop
  have hc2 : Continuous fun t : ℝ => ((Real.cos (w * t) : ℝ) : ℂ) := by fun_prop
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ => β.hasDerivAt t)
    (fun t _ => h1 t)
    (β.integrable_mul hc2) (β.der.integrable_mul hc1) (β.integrable_mul hc1)

/-- The complex conjugate. -/
def star : TimeTest :=
  ⟨fun t => conj (β t), Complex.conjCLE.toContinuousLinearMap.contDiff.comp β.smooth,
    β.compact.comp_left (g := fun z : ℂ => conj z) (map_zero _)⟩

@[simp] theorem star_apply (t : ℝ) : β.star t = conj (β t) := rfl

theorem ext_test {β γ : TimeTest} (h : ∀ t, β t = γ t) : β = γ := by
  cases β
  cases γ
  congr
  exact funext h

theorem star_der : β.star.der = β.der.star := ext_test fun t => by
  have h1 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (β.hasDerivAt t)
  exact (β.star.hasDerivAt t).unique h1

theorem star_time : β.star.time = β.time.star := ext_test fun t => by simp

theorem star_timeSq : β.star.timeSq = β.timeSq.star := ext_test fun t => by simp

theorem star_sinSymbol (w : ℝ) : conj (β.star.sinSymbol w) = β.sinSymbol w := by
  unfold sinSymbol
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [star_apply, map_mul, Complex.conj_conj, Complex.conj_ofReal]

end TimeTest

namespace DiscreteForm

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : DiscreteForm H E)

/-- The tested velocity wave. -/
def sinWave (β : TimeTest) : H →L[ℂ] H :=
  diagMultiplier M.basis (boundedSymbolOf (fun n => β.sinSymbol (M.freq n)) ⟨β.moment, by
    rintro _ ⟨n, rfl⟩
    exact β.norm_sinSymbol_le (M.freq_pos n)⟩)

theorem norm_sinWave_le (β : TimeTest) : ‖M.sinWave β‖ ≤ β.moment :=
  (norm_diagMultiplier_le _ _).trans (ciSup_le fun n => β.norm_sinSymbol_le (M.freq_pos n))

theorem inner_sinWave (β : TimeTest) (n : ℕ) (x : H) :
    ⟪M.basis n, M.sinWave β x⟫_ℂ = β.sinSymbol (M.freq n) * ⟪M.basis n, x⟫_ℂ := by
  rw [← M.basis.repr_apply_apply, ← M.basis.repr_apply_apply]
  exact repr_diagMultiplier M.basis _ x n

/-- Eigenvectors stay eigenvectors. -/
theorem sinWave_basis (β : TimeTest) (n : ℕ) :
    M.sinWave β (M.basis n) = β.sinSymbol (M.freq n) • M.basis n := by
  apply M.basis.repr.injective
  ext m
  rw [M.basis.repr_apply_apply, M.basis.repr_apply_apply, inner_sinWave, inner_smul_right,
    orthonormal_iff_ite.mp M.basis.orthonormal m n]
  split
  · next h => rw [h]
  · simp

/-- The adjoint of the tested velocity wave. -/
theorem inner_sinWave_star (β : TimeTest) (x y : H) :
    ⟪M.sinWave β.star x, y⟫_ℂ = ⟪x, M.sinWave β y⟫_ℂ := by
  rw [← M.basis.tsum_inner_mul_inner, ← M.basis.tsum_inner_mul_inner x]
  refine tsum_congr fun n => ?_
  rw [← conj_inner, inner_sinWave, inner_sinWave, map_mul, β.star_sinSymbol, conj_inner]
  ring

/-- The tested pairing with the wave cosine. -/
theorem integral_inner_cosWave (β : TimeTest) (x y : H) :
    ∫ t, β t * ⟪M.cosWave t x, y⟫_ℂ = -⟪x, M.sinWave β.der y⟫_ℂ := by
  let p : ℕ → ℂ := fun n => ⟪x, M.basis n⟫_ℂ * ⟪M.basis n, y⟫_ℂ
  have hp : Summable p := M.basis.summable_inner_mul_inner x y
  let F : ℕ → ℝ → ℂ := fun n t => β t * ((Real.cos (M.freq n * t) : ℝ) : ℂ) * p n
  have hc (n : ℕ) : Continuous fun t : ℝ => ((Real.cos (M.freq n * t) : ℝ) : ℂ) := by fun_prop
  have hF (n : ℕ) : Integrable (F n) := (β.integrable_mul (hc n)).mul_const _
  have hβ : Integrable fun t => ‖β t‖ :=
    β.smooth.continuous.norm.integrable_of_hasCompactSupport β.compact.norm
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (hp.norm.mul_left (∫ t, ‖β t‖))
    rw [← integral_mul_const]
    refine integral_mono (hF n).norm (hβ.mul_const _) fun t => ?_
    simp only [F, norm_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) ?_) (norm_nonneg _)
    rw [Complex.norm_real]
    exact Real.abs_cos_le_one _
  have h1 : ∫ t, β t * ⟪M.cosWave t x, y⟫_ℂ = ∫ t, ∑' n, F n t := by
    refine integral_congr_ae (.of_forall fun t => ?_)
    change β t * ⟪M.cosWave t x, y⟫_ℂ = ∑' n, F n t
    rw [inner_cosWave_eq_tsum, ← tsum_mul_left]
    exact tsum_congr fun n => (mul_assoc _ _ _).symm
  rw [h1, ← integral_tsum_of_summable_integral_norm hF hsum,
    ← M.basis.tsum_inner_mul_inner, ← tsum_neg]
  refine tsum_congr fun n => ?_
  have h2 : ∫ t, F n t = β.cosSymbol (M.freq n) * p n := integral_mul_const _ _
  rw [h2, β.cosSymbol_eq (M.freq_pos n), inner_sinWave]
  simp only [p]
  ring

/-- An operator with vanishing matrix elements vanishes. -/
theorem eq_of_matrix {X Y : H →L[ℂ] H}
    (h : ∀ m n, ⟪M.basis m, X (M.basis n)⟫_ℂ = ⟪M.basis m, Y (M.basis n)⟫_ℂ) : X = Y := by
  have h1 (n : ℕ) : X (M.basis n) = Y (M.basis n) := by
    apply M.basis.repr.injective
    ext m
    rw [M.basis.repr_apply_apply, M.basis.repr_apply_apply]
    exact h m n
  refine ContinuousLinearMap.ext_on (s := range M.basis) ?_ ?_
  · rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact M.basis.dense_span
  · rintro _ ⟨n, rfl⟩
    exact h1 n

/-- The tested wave depends linearly on the time function. -/
theorem sinWave_linear {β γ ρ : TimeTest} {c : ℂ} (h : ∀ t, β t = c * γ t + ρ t) :
    M.sinWave β = c • M.sinWave γ + M.sinWave ρ := by
  refine M.eq_of_matrix fun m n => ?_
  change ⟪M.basis m, M.sinWave β (M.basis n)⟫_ℂ =
    ⟪M.basis m, c • M.sinWave γ (M.basis n) + M.sinWave ρ (M.basis n)⟫_ℂ
  rw [inner_add_right, inner_smul_right, inner_sinWave, inner_sinWave, inner_sinWave,
    TimeTest.sinSymbol_linear h]
  ring

end DiscreteForm

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
