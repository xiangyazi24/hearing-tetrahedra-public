import HearingTetrahedra.Wave.RowEvaluation.ChainForm
import HearingTetrahedra.Wave.RowEvaluation.TotalDelay

/-!
# Splitting a law of the delays

A law of the delays that is a product of laws of the single delays and a smooth function of one
delay and the total delay is a superposition of products. The trace of a chain with this law is
an integral, over the frequency dual to the total delay, of chains with separate functions of
the frequencies.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ}

/-- The function of the frequency of a gap that is tested in time at the frequency `k`. -/
def timeTest (κ : ℝ → ℂ) (k q : ℝ) : ℂ := ∫ s, κ s * wave 1 ((k - q) * s)

/-- The transform of a joint law in the total delay. -/
def lawTransform (g : ℝ × ℝ → ℂ) (s τ : ℝ) : ℂ := timeTransform (fun S => g (s, S)) τ

/-- The factors of the superposition: the laws of the single delays, and the transform of the
joint law at the delay `p`. -/
def splitLaw (g : ℝ × ℝ → ℂ) (κ : Fin (m + 1) → ℝ → ℂ) (p : Fin (m + 1)) (τ : ℝ)
    (j : Fin (m + 1)) (s : ℝ) : ℂ :=
  κ j s * if j = p then lawTransform g s τ else 1

/-- The transform of the joint law is jointly continuous. -/
theorem continuous_lawTransform {g : ℝ × ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Continuous fun z : ℝ × ℝ => lawTransform g z.1 z.2 := by
  have hK := hc.isCompact.image continuous_snd
  have he : (fun z : ℝ × ℝ => lawTransform g z.1 z.2) = fun z : ℝ × ℝ =>
      ∫ S in Prod.snd '' tsupport g, wave 1 (-(z.2 * S)) * g (z.1, S) := by
    funext z
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun S hS => ?_).symm
    have h1 : g (z.1, S) = 0 := image_eq_zero_of_notMem_tsupport fun h => hS ⟨_, h, rfl⟩
    change _ * g (z.1, S) = 0
    rw [h1, mul_zero]
  rw [he]
  refine continuous_parametric_integral_of_continuous ?_ hK
  exact ((contDiff_wave 1).continuous.comp (by fun_prop)).mul (hg.comp (by fun_prop))

/-- The function of the frequency is the transform of the law at a shifted frequency. -/
theorem timeTest_eq (κ : ℝ → ℂ) (k q : ℝ) : timeTest κ k q = timeTransform κ (q - k) := by
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  beta_reduce
  rw [mul_comm]
  congr 2
  ring

/-- The function of the frequency is measurable. -/
theorem measurable_timeTest {κ : ℝ → ℂ} (hκ : Continuous κ) (hc : HasCompactSupport κ) (k : ℝ) :
    Measurable (timeTest κ k) := by
  have h : timeTest κ k = fun q => timeTransform κ (q - k) := funext (timeTest_eq κ k)
  rw [h]
  exact ((continuous_timeTransform hκ hc).comp (by fun_prop)).measurable

/-- A single law is tested with rapid decay. -/
theorem exists_timeTest_bound {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k q : ℝ, ‖timeTest κ k q‖ ≤ A * ((1 + (k - q) ^ 2) ^ 3)⁻¹ := by
  obtain ⟨A, hA, h⟩ := exists_timeTransform_decay hκ hc 6
  refine ⟨A, hA, fun k q => ?_⟩
  rw [timeTest_eq]
  refine (h (q - k)).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hA
  calc (1 + (k - q) ^ 2) ^ 3 ≤ ((1 + |q - k|) ^ 2) ^ 3 := by
        gcongr
        nlinarith [sq_abs (q - k), abs_nonneg (q - k)]
    _ = _ := by ring

/-- At fixed positions a joint test times the oscillation is integrable. -/
theorem integrable_weight_slice {w : MarkedPoint m → ℂ} (h : JointTest w)
    (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point) :
    Integrable fun s => w (x, s) * delayPhase l s := by
  have h1 : Continuous fun s => w (x, s) :=
    h.1.continuous.comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous fun s => delayPhase l s :=
    continuous_delayPhase.comp (continuous_const.prodMk continuous_id)
  exact (h1.mul h2).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_right (hasCompactSupport_slice h.2 x))

/-- A joint weight of two marks and two delays that carries a law. -/
private def lawWeight (B : ContDiffBump (0 : Fin 2 → Point)) (χ : ℝ → ℂ) (g : ℝ × ℝ → ℂ) :
    MarkedPoint 1 → ℂ := fun z => (B z.1 : ℂ) * (χ (z.2 0) * g (z.2 0, z.2 1))

private theorem lawWeight_test (B : ContDiffBump (0 : Fin 2 → Point)) {g : ℝ × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    JointTest (lawWeight B χ g) := by
  have h0 : ContDiff ℝ ∞ fun z : MarkedPoint 1 => z.2 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun z : MarkedPoint 1 => z.2 1 := by fun_prop
  constructor
  · exact ((Complex.ofRealCLM.contDiff.comp B.contDiff).comp contDiff_fst).mul
      ((hχ.comp h0).mul (hg.comp (h0.prodMk h1)))
  · have hproj : Topology.IsClosedEmbedding fun s : Fin 2 → ℝ => (s 0, s 1) :=
      (Homeomorph.finTwoArrow (X := ℝ)).isClosedEmbedding
    refine HasCompactSupport.intro (B.hasCompactSupport.isCompact.prod
      (hproj.isCompact_preimage hc.isCompact)) fun z hz => ?_
    by_cases h2 : z.1 ∈ tsupport B
    · have h4 : g (z.2 0, z.2 1) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hz ⟨h2, h⟩
      rw [lawWeight, h4, mul_zero, mul_zero]
    · rw [lawWeight, image_eq_zero_of_notMem_tsupport h2, Complex.ofReal_zero, zero_mul]

private theorem lawWeight_transform (B : ContDiffBump (0 : Fin 2 → Point)) {g : ℝ × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (a τ : ℝ) : delayTransform (lawWeight B χ g) ![a, -τ] 0 =
      ∫ s, (χ s * lawTransform g s τ) * wave 1 (a * s) := by
  have hmp := (volume_preserving_finTwoArrow ℝ).symm
  let f : (Fin 2 → ℝ) → ℂ := fun s => lawWeight B χ g (0, s) * delayPhase ![a, -τ] s
  have hi : Integrable f := integrable_weight_slice (lawWeight_test B hg hc hχ) _ _
  have h1 (s S : ℝ) : f ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm (s, S)) =
      χ s * wave 1 (a * s) * (wave 1 (-(τ * S)) * g (s, S)) := by
    have h3 : B 0 = 1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)
    have h4 : delayPhase ![a, -τ] ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm (s, S)) =
        wave 1 (a * s) * wave 1 (-(τ * S)) := by
      simp only [delayPhase, wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
      congr 3
      simp [Fin.sum_univ_two, MeasurableEquiv.finTwoArrow]
    have h5 : lawWeight B χ g (0, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (s, S)) =
        χ s * g (s, S) := by
      change (B 0 : ℂ) * (χ s * g (s, S)) = _
      rw [h3, Complex.ofReal_one, one_mul]
    simp only [f, h4, h5]
    ring
  change ∫ s, f s = _
  rw [← hmp.integral_comp' f]
  refine (integral_prod _ (hmp.integrable_comp_of_integrable hi)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [Function.comp_apply, h1]
  rw [integral_const_mul, lawTransform, timeTransform]
  ring

/-- A law of one delay times the transform of the joint law is tested with rapid decay in the
frequency and in the dual frequency. -/
theorem exists_lawTest_bound {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (P : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ τ k q : ℝ, ‖timeTest (fun s => χ s * lawTransform g s τ) k q‖ ≤
      A * ((1 + τ ^ 2) ^ (3 + P))⁻¹ * ((1 + (k - q) ^ 2) ^ 3)⁻¹ := by
  let B : ContDiffBump (0 : Fin 2 → Point) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨A, hA, h⟩ := delayTransform_decay (lawWeight_test B hg hc hχ) (3 + P)
  refine ⟨A, hA, fun τ k q => ?_⟩
  have h1 := h ![k - q, -τ] 0
  rw [lawWeight_transform B hg hc hχ, Fin.prod_univ_two] at h1
  refine h1.trans ?_
  have h5 : ((1 + (k - q) ^ 2) ^ (3 + P))⁻¹ ≤ ((1 + (k - q) ^ 2) ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by nlinarith [sq_nonneg (k - q)]) (by omega))
  have h6 : ((1 + (![k - q, -τ] 1) ^ 2) ^ (3 + P))⁻¹ = ((1 + τ ^ 2) ^ (3 + P))⁻¹ := by simp
  have h7 : ((1 + (![k - q, -τ] 0) ^ 2) ^ (3 + P))⁻¹ = ((1 + (k - q) ^ 2) ^ (3 + P))⁻¹ := by simp
  rw [h6, h7, mul_assoc, mul_comm (((1 + (k - q) ^ 2) ^ (3 + P))⁻¹)]
  gcongr

/-- The factors of the superposition are tested with rapid decay. -/
theorem exists_splitLaw_bound {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {κ : Fin (m + 1) → ℝ → ℂ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j)) (hκc : ∀ j, HasCompactSupport (κ j))
    (p : Fin (m + 1)) (P : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (τ k q : ℝ) (j : Fin (m + 1)),
      ‖timeTest (splitLaw g κ p τ j) k q‖ ≤
        (A * if j = p then ((1 + τ ^ 2) ^ (3 + P))⁻¹ else 1) * ((1 + (k - q) ^ 2) ^ 3)⁻¹ := by
  choose A hA h using fun j => exists_timeTest_bound (hκ j) (hκc j)
  obtain ⟨A', hA', h'⟩ := exists_lawTest_bound hg hc (hκ p) P
  refine ⟨A' + ∑ j, A j, add_nonneg hA' (Finset.sum_nonneg fun j _ => hA j), fun τ k q j => ?_⟩
  have h1 : A j ≤ ∑ j, A j := Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ j)
  have h2 := (hA j).trans h1
  by_cases hj : j = p
  · subst hj
    have h3 : splitLaw g κ j τ j = fun s => κ j s * lawTransform g s τ := by
      funext s
      simp [splitLaw]
    rw [h3, if_pos rfl]
    refine (h' τ k q).trans ?_
    gcongr
    linarith
  · have h3 : splitLaw g κ p τ j = κ j := by
      funext s
      simp [splitLaw, hj]
    rw [h3, if_neg hj, mul_one]
    refine (h j k q).trans ?_
    gcongr
    linarith

end HearingTetrahedra.Wave.RowEvaluation
