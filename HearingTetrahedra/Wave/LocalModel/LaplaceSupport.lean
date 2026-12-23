import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential decay of a Laplace transform and support

A bounded continuous function whose Laplace transform at large real `l` is at most
`D l exp (-l ρ)` vanishes on `[0, ρ)`. Applied to matrix elements of a wave cosine, whose
Laplace transform is a resolvent, this turns weighted elliptic estimates into finite propagation
speed.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology FourierTransform Interval

namespace HearingTetrahedra.Wave.LocalModel

variable {f : ℝ → ℂ} {M : ℝ}

/-- The two-sided Laplace transform of the initial part of a function, seen from the
time `σ`. -/
def truncatedLaplace (f : ℝ → ℂ) (σ : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..σ, Complex.exp (z * t) * f (σ - t)

private theorem kernel_continuous (hf : Continuous f) (σ : ℝ) (z : ℂ) :
    Continuous fun t : ℝ => Complex.exp (z * t) * f (σ - t) := by
  fun_prop

private theorem truncated_differentiable (hf : Continuous f) (hM : ∀ s, ‖f s‖ ≤ M) {σ : ℝ}
    (hσ : 0 ≤ σ) : Differentiable ℂ (truncatedLaplace f σ) := by
  intro z
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc 0 σ)) (𝕜 := ℂ) (x₀ := z) (s := Metric.ball z 1)
    (F := fun (w : ℂ) (t : ℝ) => Complex.exp (w * t) * f (σ - t))
    (F' := fun (w : ℂ) (t : ℝ) => (Complex.exp (w * t) * t) * f (σ - t))
    (bound := fun _ => Real.exp ((‖z‖ + 1) * σ) * σ * M)
    (Metric.ball_mem_nhds z one_pos)
    (.of_forall fun w => (kernel_continuous hf σ w).aestronglyMeasurable)
    ((kernel_continuous hf σ z).integrableOn_Ioc)
    (by
      have : Continuous fun t : ℝ => (Complex.exp (z * t) * t) * f (σ - t) := by fun_prop
      exact this.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
      have hw1 : ‖w‖ ≤ ‖z‖ + 1 := by
        have h1 := norm_le_norm_add_norm_sub' w z
        rw [mem_ball_iff_norm] at hw
        linarith
      have h1 : ‖Complex.exp (w * t)‖ ≤ Real.exp ((‖z‖ + 1) * σ) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        calc
          (w * t).re ≤ ‖w * t‖ := Complex.re_le_norm _
          _ = ‖w‖ * t := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          _ ≤ _ := mul_le_mul hw1 ht.2 ht.1.le (by positivity)
      have h2 : ‖(t : ℂ)‖ ≤ σ := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        exact ht.2
      rw [norm_mul, norm_mul]
      gcongr
      exact hM _)
    (integrable_const _)
    (.of_forall fun t w _ => by
      have h1 : HasDerivAt (fun w : ℂ => w * t) (t : ℂ) w := by
        simpa using (hasDerivAt_id w).mul_const (t : ℂ)
      exact h1.cexp.mul_const _)
  have h2 := h.2.differentiableAt
  have h3 : truncatedLaplace f σ =
      fun w : ℂ => ∫ t in Ioc 0 σ, Complex.exp (w * t) * f (σ - t) :=
    funext fun w => intervalIntegral.integral_of_le hσ
  rw [h3]
  exact h2

private theorem truncated_bound (hM : ∀ s, ‖f s‖ ≤ M) {σ : ℝ} (hσ : 0 ≤ σ) (z : ℂ) {B : ℝ}
    (hB : ∀ t ∈ Ioc 0 σ, z.re * t ≤ B) : ‖truncatedLaplace f σ z‖ ≤ Real.exp B * M * σ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := σ)
    (f := fun t : ℝ => Complex.exp (z * t) * f (σ - t)) (C := Real.exp B * M) (by
      intro t ht
      rw [uIoc_of_le hσ] at ht
      rw [norm_mul, Complex.norm_exp]
      have h1 : (z * (t : ℂ)).re = z.re * t := by simp
      rw [h1]
      exact mul_le_mul (Real.exp_le_exp.mpr (hB t ht)) (hM _) (norm_nonneg _) (Real.exp_pos _).le)
  simpa [abs_of_nonneg hσ, truncatedLaplace] using h

private theorem laplace_integrable (hf : Continuous f) (hM : ∀ s, ‖f s‖ ≤ M) {l : ℝ}
    (hl : 0 < l) (c : ℝ) :
    IntegrableOn (fun s : ℝ => (Real.exp (-l * s) : ℂ) * f s) (Ioi c) := by
  have h := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) c).ofReal (𝕜 := ℂ)
  exact h.mul_bdd (c := M) hf.aestronglyMeasurable (.of_forall hM)

private theorem laplace_tail (hM : ∀ s, ‖f s‖ ≤ M) {l : ℝ} (hl : 0 < l) (c : ℝ) :
    ‖∫ s in Ioi c, (Real.exp (-l * s) : ℂ) * f s‖ ≤ M * (Real.exp (-l * c) / l) := by
  have h1 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) c
  have h2 : ∫ s in Ioi c, M * Real.exp (-l * s) = M * (Real.exp (-l * c) / l) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hl), neg_div_neg_eq]
  rw [← h2]
  refine norm_integral_le_of_norm_le (h1.const_mul M) (.of_forall fun s => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM s) (Real.exp_pos _).le

/-- On the positive axis the truncated transform is the Laplace transform without its
tail, times an exponential. -/
private theorem truncated_real (hf : Continuous f) (hM : ∀ s, ‖f s‖ ≤ M) {σ l : ℝ}
    (hσ : 0 ≤ σ) (hl : 0 < l) :
    truncatedLaplace f σ l = (Real.exp (l * σ) : ℂ) *
      ((∫ s in Ioi (0 : ℝ), (Real.exp (-l * s) : ℂ) * f s) -
        ∫ s in Ioi σ, (Real.exp (-l * s) : ℂ) * f s) := by
  have h1 : (∫ s in Ioi (0 : ℝ), (Real.exp (-l * s) : ℂ) * f s) -
      ∫ s in Ioi σ, (Real.exp (-l * s) : ℂ) * f s =
        ∫ s in (0 : ℝ)..σ, (Real.exp (-l * s) : ℂ) * f s := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi (laplace_integrable hf hM hl 0) hσ]
  rw [h1, ← intervalIntegral.integral_const_mul, truncatedLaplace]
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := σ)
    (fun s : ℝ => (Real.exp (l * σ) : ℂ) * ((Real.exp (-l * s) : ℂ) * f s)) σ
  rw [sub_self, sub_zero] at h2
  rw [← h2]
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  rw [← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A bounded continuous function vanishes on `[0, ρ)` if its Laplace transform is
bounded by `D l exp (-l ρ)` for large `l`. -/
theorem eq_zero_of_laplace_decay (hf : Continuous f) (hM : ∀ s, ‖f s‖ ≤ M) {ρ D : ℝ}
    (hD : ∀ l : ℝ, 1 ≤ l → ‖∫ s in Ioi (0 : ℝ), (Real.exp (-l * s) : ℂ) * f s‖ ≤
      D * l * Real.exp (-l * ρ)) : ∀ s ∈ Ico 0 ρ, f s = 0 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hopen : ∀ s ∈ Ioo 0 ρ, f s = 0 := by
    intro s hs
    obtain ⟨σ, hsσ, hσρ⟩ := exists_between hs.2
    have hσ : 0 < σ := hs.1.trans hsσ
    let G := truncatedLaplace f σ
    have hd : Differentiable ℂ G := truncated_differentiable hf hM hσ.le
    have hleft (z : ℂ) (hz : z.re ≤ 0) : ‖G z‖ ≤ M * σ := by
      have h := truncated_bound hM hσ.le z (B := 0)
        fun t ht => mul_nonpos_of_nonpos_of_nonneg hz ht.1.le
      simpa using h
    have hreal (l : ℝ) (hl : 1 ≤ l) : ‖G l‖ ≤ |D| / (ρ - σ) + M := by
      have hl0 : 0 < l := one_pos.trans_le hl
      have hgap : 0 < ρ - σ := sub_pos.mpr hσρ
      change ‖truncatedLaplace f σ l‖ ≤ _
      rw [truncated_real hf hM hσ.le hl0, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : Real.exp (l * σ) * (D * l * Real.exp (-l * ρ)) ≤ |D| / (ρ - σ) := by
        have h2 : Real.exp (l * σ) * Real.exp (-l * ρ) = Real.exp (-(l * (ρ - σ))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h3 : l * (ρ - σ) * Real.exp (-(l * (ρ - σ))) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          linarith [Real.add_one_le_exp (l * (ρ - σ))]
        rw [le_div_iff₀ hgap]
        calc
          _ = D * (l * (ρ - σ) * (Real.exp (l * σ) * Real.exp (-l * ρ))) := by ring
          _ = D * (l * (ρ - σ) * Real.exp (-(l * (ρ - σ)))) := by rw [h2]
          _ ≤ |D| * 1 := mul_le_mul (le_abs_self D) h3 (by positivity) (abs_nonneg D)
          _ = _ := mul_one _
      have h4 : Real.exp (l * σ) * (M * (Real.exp (-l * σ) / l)) ≤ M := by
        have h5 : Real.exp (l * σ) * Real.exp (-l * σ) = 1 := by
          rw [← Real.exp_add, ← Real.exp_zero]
          congr 1
          ring
        calc
          _ = M * (Real.exp (l * σ) * Real.exp (-l * σ)) / l := by ring
          _ = M / l := by rw [h5, mul_one]
          _ ≤ M := div_le_self hM0 hl
      calc
        _ ≤ Real.exp (l * σ) * (D * l * Real.exp (-l * ρ) + M * (Real.exp (-l * σ) / l)) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
            (add_le_add (hD l hl) (laplace_tail hM hl0 σ))) (Real.exp_pos _).le
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add h1 h4
    have hright (z : ℂ) (hz : 0 ≤ z.re) : ‖G z‖ ≤ M * σ := by
      apply PhragmenLindelof.right_half_plane_of_bounded_on_real hd.diffContOnCl
        ⟨1, one_lt_two, σ, ?_⟩ ?_ (fun x => hleft _ (by simp)) hz
      · refine Asymptotics.IsBigO.of_bound (M * σ) (.of_forall fun w => ?_)
        have h := truncated_bound hM hσ.le w (B := σ * ‖w‖) fun t ht => by
          rw [mul_comm σ]
          exact mul_le_mul (Complex.re_le_norm w) ht.2 ht.1.le (norm_nonneg w)
        rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact h.trans (le_of_eq (by ring))
      · refine isBoundedUnder_of_eventually_le (a := |D| / (ρ - σ) + M) ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with l hl
        exact hreal l hl
    have hrange : Bornology.IsBounded (range G) := by
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := M * σ)).subset ?_
      rintro _ ⟨z, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (le_total z.re 0).elim (hleft z) (hright z)
    obtain ⟨c, hc⟩ := hd.exists_const_forall_eq_of_bounded hrange
    have hneg (n : ℕ) : ‖c‖ ≤ M * (1 / ((n : ℝ) + 1)) := by
      have hl : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [← hc (((-((n : ℝ) + 1) : ℝ)) : ℂ)]
      change ‖∫ t in (0 : ℝ)..σ, _‖ ≤ _
      rw [intervalIntegral.integral_of_le hσ.le]
      have h1 : IntegrableOn (fun t : ℝ => M * Real.exp (-((n : ℝ) + 1) * t)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) 0).const_mul M
      calc
        _ ≤ ∫ t in Ioc 0 σ, M * Real.exp (-((n : ℝ) + 1) * t) := by
          refine norm_integral_le_of_norm_le (h1.mono_set Ioc_subset_Ioi_self)
            (.of_forall fun t => ?_)
          rw [← Complex.ofReal_mul, norm_mul, Complex.norm_exp_ofReal, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
        _ ≤ ∫ t in Ioi (0 : ℝ), M * Real.exp (-((n : ℝ) + 1) * t) :=
          setIntegral_mono_set h1 (.of_forall fun t => by positivity)
            Ioc_subset_Ioi_self.eventuallyLE
        _ = _ := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hl), mul_zero,
            Real.exp_zero, neg_div_neg_eq]
    have hc0 : c = 0 := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M
      rw [mul_zero] at h1
      exact norm_le_zero_iff.mp (ge_of_tendsto' h1 hneg)
    let h : ℝ → ℂ := (Ioc 0 σ).indicator fun t => f (σ - t)
    have hi : Integrable h := (integrable_indicator_iff measurableSet_Ioc).mpr
      ((hf.comp (continuous_const.sub continuous_id)).integrableOn_Ioc)
    have hF : 𝓕 h = 0 := by
      funext w
      rw [Real.fourier_real_eq_integral_exp_smul]
      have h1 : (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * w : ℝ) : ℂ) * Complex.I) • h v) =
          (Ioc 0 σ).indicator fun v : ℝ =>
            Complex.exp (((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I * v) * f (σ - v) := by
        funext v
        by_cases hv : v ∈ Ioc 0 σ
        · simp only [h, indicator_of_mem hv, smul_eq_mul]
          congr 2
          push_cast
          ring
        · simp only [h, indicator_of_notMem hv, smul_zero]
      rw [h1, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hσ.le]
      exact (hc _).trans hc0
    have hv : σ - s ∈ Ioo 0 σ := ⟨sub_pos.mpr hsσ, by linarith [hs.1]⟩
    have hcont : ContinuousAt h (σ - s) := by
      have h1 : Continuous fun t : ℝ => f (σ - t) := by fun_prop
      refine h1.continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with t ht
      exact (indicator_of_mem (s := Ioc 0 σ) (Ioo_subset_Ioc_self ht)
        fun t => f (σ - t)).symm
    have hinv := hi.fourierInv_fourier_eq (by rw [hF]; exact integrable_zero _ _ _) hcont
    have hzero : 𝓕⁻ (0 : ℝ → ℂ) (σ - s) = 0 := by
      rw [Real.fourierInv_eq]
      simp
    rw [hF, hzero] at hinv
    simp only [h, indicator_of_mem (Ioo_subset_Ioc_self hv), sub_sub_cancel] at hinv
    exact hinv.symm
  intro s hs
  have hρ : 0 < ρ := hs.1.trans_lt hs.2
  have hcl : IsClosed {t | f t = 0} := isClosed_eq hf continuous_const
  have h := closure_minimal (s := Ioo 0 ρ) hopen hcl
  rw [closure_Ioo hρ.ne] at h
  exact h ⟨hs.1, hs.2.le⟩

end HearingTetrahedra.Wave.LocalModel
