import HearingTetrahedra.Wave.RowEvaluation.LocalNonstationary
import HearingTetrahedra.Wave.RowEvaluation.PlateauMatching
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Matching with an amplitude that is linear in the position

A superposition of plane waves multiplied by a linear function of the position is again a
superposition of plane waves: the linear function becomes a derivative in the frequency. On an
aperture plateau the integral over the positions localizes exactly at frequency difference zero,
where the linear function takes its value at the stationary position.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

section Derivative

variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U]
  [NormedSpace ℝ U]

/-- The derivative of a function on a product in a direction of the first factor. -/
def firstDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : V × U → G) (e : V)
    (z : V × U) : G := fderiv ℝ f z (e, 0)

/-- The derivative in a direction of the first factor is smooth. -/
theorem contDiff_firstDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : V × U → G}
    (hf : ContDiff ℝ ∞ f) (e : V) : ContDiff ℝ ∞ (firstDeriv f e) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- The derivative in a direction of the first factor vanishes outside the support. -/
theorem tsupport_firstDeriv_subset {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : V × U → G) (e : V) : tsupport (firstDeriv f e) ⊆ tsupport f := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport f)
  refine support_fderiv_subset ℝ fun h => hz ?_
  rw [firstDeriv, h, zero_apply]

/-- The derivative along a line in the first factor. -/
theorem hasDerivAt_line {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : V × U → G} (hf : ContDiff ℝ ∞ f) (e w : V) (u : U) :
    HasDerivAt (fun t : ℝ => f (w + t • e, u)) (firstDeriv f e (w, u)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (w + t • e, u)) (e, (0 : U)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => w + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add w
    exact h2.prodMk (hasDerivAt_const _ _)
  have h3 : HasFDerivAt f (fderiv ℝ f (w, u)) (w + (0 : ℝ) • e, u) := by
    rw [zero_smul, add_zero]
    exact (hf.differentiable (by simp) (w, u)).hasFDerivAt
  exact h3.comp_hasDerivAt 0 h1

end Derivative

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The integral of a derivative of a smooth function with compact support vanishes. -/
private theorem integral_lineDeriv_eq_zero {F : V → ℂ} (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (e : V) : ∫ w, lineDeriv ℝ F w e = 0 := by
  have h1 : Continuous fun w => lineDeriv ℝ F w e := by
    have h2 : (fun w => lineDeriv ℝ F w e) = fun w => fderiv ℝ F w e :=
      funext fun w => (hF.differentiable (by simp) w).lineDeriv_eq_fderiv
    rw [h2]
    exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have h3 : HasCompactSupport fun w => lineDeriv ℝ F w e := by
    have h2 : (fun w => lineDeriv ℝ F w e) = fun w => fderiv ℝ F w e :=
      funext fun w => (hF.differentiable (by simp) w).lineDeriv_eq_fderiv
    rw [h2]
    exact hc.fderiv_apply (𝕜 := ℝ) e
  have h4 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun _ : V => (1 : ℝ)) (f' := fun _ => (0 : ℝ)) (g := F) (g' := fun w => lineDeriv ℝ F w e)
    (v := e) (B := ContinuousLinearMap.lsmul ℝ ℝ) (by simp)
    (by simpa using h1.integrable_of_hasCompactSupport h3)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => hasDerivAt_const (0 : ℝ) (1 : ℝ))
    (fun x _ => ((hF.differentiable (by simp) x).lineDifferentiableAt).hasLineDerivAt)
  simpa using h4

/-- A linear function of the position acts on a superposition of plane waves as a derivative in the
frequency. -/
theorem inner_mul_planeSum {Φ : V × U → ℝ} {G : V × U → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (e : V) {k : ℝ} (hk : k ≠ 0) (y : V) (u : U) :
    ((⟪y, e⟫ : ℝ) : ℂ) * planeSum Φ G k y u =
      -planeSum Φ (fun z => ((firstDeriv Φ e z : ℝ) : ℂ) * G z) k y u -
        (Complex.I * k)⁻¹ * planeSum Φ (firstDeriv G e) k y u := by
  let F : V → ℂ := fun w => wave k (⟪y, w⟫ + Φ (w, u)) * G (w, u)
  have hGu : ContDiff ℝ ∞ fun w => G (w, u) := hG.comp (by fun_prop)
  have hGc : HasCompactSupport fun w => G (w, u) :=
    HasCompactSupport.intro (hc.isCompact.image continuous_fst) fun w hw =>
      image_eq_zero_of_notMem_tsupport fun h => hw ⟨_, h, rfl⟩
  have hφ : ContDiff ℝ ∞ fun w : V => ⟪y, w⟫ + Φ (w, u) :=
    (contDiff_const.inner ℝ contDiff_id).add (hΦ.comp (by fun_prop))
  have hw : ContDiff ℝ ∞ fun w : V => wave k (⟪y, w⟫ + Φ (w, u)) := (contDiff_wave k).comp hφ
  have hF : ContDiff ℝ ∞ F := hw.mul hGu
  have hFc : HasCompactSupport F := hGc.mul_left
  have hD : ContDiff ℝ ∞ (firstDeriv G e) := contDiff_firstDeriv hG e
  have hDΦ : ContDiff ℝ ∞ (firstDeriv Φ e) := contDiff_firstDeriv hΦ e
  have hDc : HasCompactSupport fun w => firstDeriv G e (w, u) :=
    HasCompactSupport.intro (hc.isCompact.image continuous_fst) fun w hw =>
      image_eq_zero_of_notMem_tsupport fun h =>
        hw ⟨_, tsupport_firstDeriv_subset G e h, rfl⟩
  have hline (w : V) : lineDeriv ℝ F w e = Complex.I * k * (((⟪y, e⟫ : ℝ) : ℂ) * F w) +
      Complex.I * k * (wave k (⟪y, w⟫ + Φ (w, u)) *
          (((firstDeriv Φ e (w, u) : ℝ) : ℂ) * G (w, u))) +
        wave k (⟪y, w⟫ + Φ (w, u)) * firstDeriv G e (w, u) := by
    refine HasLineDerivAt.lineDeriv ?_
    have h1 : HasDerivAt (fun t : ℝ => ⟪y, w + t • e⟫ + Φ (w + t • e, u))
        (⟪y, e⟫ + firstDeriv Φ e (w, u)) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => ⟪y, w⟫ + t * ⟪y, e⟫) ⟪y, e⟫ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪y, e⟫).const_add ⟪y, w⟫
      simp only [inner_add_right, real_inner_smul_right]
      exact h2.add (hasDerivAt_line hΦ e w u)
    have h3 : HasDerivAt (fun t : ℝ => wave k (⟪y, w + t • e⟫ + Φ (w + t • e, u)))
        (wave k (⟪y, w⟫ + Φ (w, u)) *
          (Complex.I * ((k * (⟪y, e⟫ + firstDeriv Φ e (w, u)) : ℝ) : ℂ))) 0 := by
      have h4 := (((h1.const_mul k).ofReal_comp).const_mul Complex.I).cexp
      simpa only [wave, zero_smul, add_zero] using h4
    have h5 := h3.mul (hasDerivAt_line hG e w u)
    simp only [zero_smul, add_zero] at h5
    refine h5.congr_deriv ?_
    simp only [F]
    push_cast
    ring
  have h6 := integral_lineDeriv_eq_zero hF hFc e
  simp only [hline] at h6
  have hi1 : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  have hi2 : Integrable fun w => wave k (⟪y, w⟫ + Φ (w, u)) *
      (((firstDeriv Φ e (w, u) : ℝ) : ℂ) * G (w, u)) :=
    (hw.continuous.mul ((Complex.continuous_ofReal.comp (hDΦ.continuous.comp
      (by fun_prop : Continuous fun w : V => (w, u)))).mul
        hGu.continuous)).integrable_of_hasCompactSupport hGc.mul_left.mul_left
  have hi3 : Integrable fun w => wave k (⟪y, w⟫ + Φ (w, u)) * firstDeriv G e (w, u) :=
    (hw.continuous.mul (hD.continuous.comp
      (by fun_prop : Continuous fun w : V => (w, u)))).integrable_of_hasCompactSupport hDc.mul_left
  have hi4 : Integrable fun w => Complex.I * k * (((⟪y, e⟫ : ℝ) : ℂ) * F w) :=
    (hi1.const_mul _).const_mul _
  have hi5 : Integrable fun w => Complex.I * k * (wave k (⟪y, w⟫ + Φ (w, u)) *
      (((firstDeriv Φ e (w, u) : ℝ) : ℂ) * G (w, u))) := hi2.const_mul _
  have hi6 : Integrable fun w => Complex.I * k * (((⟪y, e⟫ : ℝ) : ℂ) * F w) +
      Complex.I * k * (wave k (⟪y, w⟫ + Φ (w, u)) *
        (((firstDeriv Φ e (w, u) : ℝ) : ℂ) * G (w, u))) := hi4.add hi5
  rw [integral_add hi6 hi3, integral_add hi4 hi5, integral_const_mul,
    integral_const_mul, integral_const_mul] at h6
  have hI : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  change ((⟪y, e⟫ : ℝ) : ℂ) * (∫ w, F w) = -(∫ w, wave k (⟪y, w⟫ + Φ (w, u)) *
    (((firstDeriv Φ e (w, u) : ℝ) : ℂ) * G (w, u))) -
      (Complex.I * k)⁻¹ * ∫ w, wave k (⟪y, w⟫ + Φ (w, u)) * firstDeriv G e (w, u)
  refine mul_left_cancel₀ hI ?_
  rw [mul_sub, mul_inv_cancel_left₀ hI]
  linear_combination h6

/-- An amplitude `c + ⟪y, e⟫` in the position acts as an amplitude in the frequency. -/
theorem linear_mul_planeSum {Φ : V × U → ℝ} {G : V × U → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (c : ℝ) (e : V) {k : ℝ} (hk0 : k ≠ 0) (y : V)
    (u : U) : ((c + ⟪y, e⟫ : ℝ) : ℂ) * planeSum Φ G k y u =
      planeSum Φ (fun z => ((c - firstDeriv Φ e z : ℝ) : ℂ) * G z) k y u -
        (Complex.I * k)⁻¹ * planeSum Φ (firstDeriv G e) k y u := by
  have hDΦ := contDiff_firstDeriv hΦ e
  have hw : Continuous fun w : V => wave k (⟪y, w⟫ + Φ (w, u)) :=
    (contDiff_wave k).continuous.comp ((continuous_const.inner continuous_id).add
      (hΦ.continuous.comp (by fun_prop)))
  have hGu : Continuous fun w => G (w, u) := hG.continuous.comp (by fun_prop)
  have hGc : HasCompactSupport fun w => G (w, u) :=
    HasCompactSupport.intro (hc.isCompact.image continuous_fst) fun w hw =>
      image_eq_zero_of_notMem_tsupport fun h => hw ⟨_, h, rfl⟩
  have hd : Continuous fun w => ((firstDeriv Φ e (w, u) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hDΦ.continuous.comp (by fun_prop))
  have hi1 : Integrable fun w => wave k (⟪y, w⟫ + Φ (w, u)) * G (w, u) :=
    (hw.mul hGu).integrable_of_hasCompactSupport hGc.mul_left
  have hi2 : Integrable fun w => wave k (⟪y, w⟫ + Φ (w, u)) *
      (((firstDeriv Φ e (w, u) : ℝ) : ℂ) * G (w, u)) :=
    (hw.mul (hd.mul hGu)).integrable_of_hasCompactSupport hGc.mul_left.mul_left
  have h5 : planeSum Φ (fun z => ((c - firstDeriv Φ e z : ℝ) : ℂ) * G z) k y u =
      (c : ℂ) * planeSum Φ G k y u -
        planeSum Φ (fun z => ((firstDeriv Φ e z : ℝ) : ℂ) * G z) k y u := by
    simp only [planeSum]
    rw [← integral_const_mul, ← integral_sub (hi1.const_mul _) hi2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    push_cast
    ring
  rw [Complex.ofReal_add, add_mul, inner_mul_planeSum hΦ hG hc e hk0, h5]
  ring

variable [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] {μ : Measure U}
  [IsFiniteMeasureOnCompacts μ]

/-- Exact matching on a plateau with an amplitude `c + ⟪y, e⟫`. The amplitude in the frequency is
flat at frequency difference zero in the direction `e`. -/
theorem rapidDecay_linear_matching {Φ : V × U → ℝ} {G : V × U → ℂ} {a : V → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (ha : Continuous a) (hac : HasCompactSupport a) {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
    (hslope : ∀ z ∈ tsupport G, ∀ e : V, |fderiv ℝ Φ z (e, 0)| ≤ r * ‖e‖)
    (hone : ∀ y : V, ‖y‖ < R → a y = 1) (c : ℝ) (e : V) (hflat : ∀ u, firstDeriv G e (0, u) = 0) :
    RapidDecay fun k => (∫ u, (∫ y, a y * (((c + ⟪y, e⟫ : ℝ) : ℂ) * planeSum Φ G k y u)) ∂μ) -
      ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V * ∫ u, wave k (Φ (0, u)) *
        (((c - firstDeriv Φ e (0, u) : ℝ) : ℂ) * G (0, u)) ∂μ := by
  let G₁ : V × U → ℂ := fun z => ((c - firstDeriv Φ e z : ℝ) : ℂ) * G z
  have hDΦ := contDiff_firstDeriv hΦ e
  have hG₁ : ContDiff ℝ ∞ G₁ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hDΦ)).mul hG
  have hG₁c : HasCompactSupport G₁ := hc.mul_left
  have hs₁ : tsupport G₁ ⊆ tsupport G := tsupport_mul_subset_right
  have hD := contDiff_firstDeriv hG e
  have hs₂ := tsupport_firstDeriv_subset G e
  have hDc : HasCompactSupport (firstDeriv G e) := hc.of_isClosed_subset (isClosed_tsupport _) hs₂
  have h1 := rapidDecay_plateau_matching (μ := μ) hΦ hG₁ hG₁c ha hac hr hR
    (fun z hz => hslope z (hs₁ hz)) hone
  have h2 := rapidDecay_plateau_matching (μ := μ) hΦ hD hDc ha hac hr hR
    (fun z hz => hslope z (hs₂ hz)) hone
  have h3 : RapidDecay fun k => (Complex.I * k)⁻¹ *
      ∫ u, (∫ y, a y * planeSum Φ (firstDeriv G e) k y u) ∂μ := by
    intro N
    obtain ⟨D, hD'⟩ := h2 N
    refine ⟨D, ?_⟩
    filter_upwards [hD', eventually_ge_atTop 1] with k hk hk1
    simp only [hflat, mul_zero, integral_zero, sub_zero] at hk
    refine le_trans ?_ hk
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ hk1
  have h4 := h1.add (rapidDecay_const_mul (-1) h3)
  intro N
  obtain ⟨D, hD'⟩ := h4 N
  refine ⟨D, ?_⟩
  filter_upwards [hD', eventually_ge_atTop 1] with k hk hk1
  refine (congrArg norm ?_).trans_le hk
  have hk0 : k ≠ 0 := by linarith
  have hcont {H : V × U → ℂ} (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) :
      Continuous fun q : U × V => a q.2 * planeSum Φ H k q.2 q.1 :=
    (ha.comp continuous_snd).mul ((continuous_planeSum hΦ.continuous hH.continuous hHc k).comp
      (by fun_prop : Continuous fun q : U × V => (q.2, q.1)))
  have hslice {H : V × U → ℂ} (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (u : U) :
      Integrable fun y => a y * planeSum Φ H k y u :=
    ((hcont hH hHc).comp (by fun_prop :
      Continuous fun y : V => (u, y))).integrable_of_hasCompactSupport hac.mul_right
  have hout {H : V × U → ℂ} (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) :
      Integrable (fun u => ∫ y, a y * planeSum Φ H k y u) μ := by
    have h5 (u : U) : ∫ y, a y * planeSum Φ H k y u =
        ∫ y in tsupport a, a y * planeSum Φ H k y u :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]).symm
    simp only [h5]
    refine Continuous.integrable_of_hasCompactSupport
      (continuous_parametric_integral_of_continuous
        (f := fun (u : U) (y : V) => a y * planeSum Φ H k y u) (hcont hH hHc) hac.isCompact) ?_
    refine HasCompactSupport.intro (hHc.isCompact.image continuous_snd) fun u hu => ?_
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    have h6 : planeSum Φ H k y u = 0 := by
      rw [planeSum]
      refine integral_eq_zero_of_ae (ae_of_all _ fun w => ?_)
      have h7 : H (w, u) = 0 := image_eq_zero_of_notMem_tsupport fun h => hu ⟨_, h, rfl⟩
      simp [h7]
    simp [h6]
  have hmain : ∫ u, (∫ y, a y * (((c + ⟪y, e⟫ : ℝ) : ℂ) * planeSum Φ G k y u)) ∂μ =
      (∫ u, (∫ y, a y * planeSum Φ G₁ k y u) ∂μ) -
        (Complex.I * k)⁻¹ * ∫ u, (∫ y, a y * planeSum Φ (firstDeriv G e) k y u) ∂μ := by
    rw [← integral_const_mul, ← integral_sub (hout hG₁ hG₁c) ((hout hD hDc).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    beta_reduce
    rw [← integral_const_mul, ← integral_sub (hslice hG₁ hG₁c u) ((hslice hD hDc u).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [linear_mul_planeSum hΦ hG hc c e hk0]
    change a y * (planeSum Φ G₁ k y u - _) = _
    ring
  rw [hmain]
  ring

end HearingTetrahedra.Wave.ImageEvaluation
