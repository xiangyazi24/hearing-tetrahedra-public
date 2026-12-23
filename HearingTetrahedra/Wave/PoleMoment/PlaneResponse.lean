import HearingTetrahedra.Wave.RowEvaluation.BaseFlux
import HearingTetrahedra.Wave.RowEvaluation.PolePair

/-!
# The base integral of one plane wave

The integral over the two marks at the base point is taken for one plane wave of a front. It is
given by the kernel of the short gap up to every power of the frequency, uniformly in the
direction. As a function of the direction it has a Lipschitz constant of the size of a fixed
power of the frequency. Both bounds are linear in the integral of the law of the short time.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

/-- The transform of a smooth aperture is integrable, with a bound that does not depend on the
frequency. -/
theorem exists_transform_bound {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ k : ℝ, 1 ≤ k → Integrable (apertureTransform c k) ∧
      ∫ w, ‖apertureTransform c k w‖ ≤ I := by
  obtain ⟨D, hD, hdec⟩ := exists_aperture_decay hc hcc one_pos 4
  let A := ∫ y, ‖c y‖
  have hA : 0 ≤ A := integral_nonneg fun y => norm_nonneg _
  have hb : Integrable (fun w : Point => (1 + ‖w‖) ^ (-((4 : ℕ) : ℝ))) :=
    integrable_one_add_norm (by simp; norm_num)
  have hpt (k : ℝ) (hk : 1 ≤ k) (w : Point) : ‖apertureTransform c k w‖ ≤
      16 * (A + D) * (1 + ‖w‖) ^ (-((4 : ℕ) : ℝ)) := by
    have h0 : 0 < 1 + ‖w‖ := by positivity
    rw [Real.rpow_neg h0.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    by_cases hw : ‖w‖ ≤ 1
    · have h1 : ‖apertureTransform c k w‖ ≤ A := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp only [norm_mul, RowEvaluation.norm_wave, one_mul, A]
      have h2 : (1 + ‖w‖) ^ 4 ≤ 16 := by
        calc _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ h0.le (by linarith) 4
          _ = _ := by norm_num
      calc _ ≤ A * 16 := mul_le_mul h1 h2 (by positivity) hA
        _ ≤ _ := by linarith
    · have hw' : 1 ≤ ‖w‖ := (not_le.mp hw).le
      have h1 : ‖apertureTransform c k w‖ ≤ D / ‖w‖ ^ 4 := by
        refine (hdec w hw' k (one_pos.trans_le hk)).trans ?_
        exact div_le_div_of_nonneg_left hD (by positivity)
          (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hk) 4)
      have h2 : (1 + ‖w‖) ^ 4 ≤ 16 * ‖w‖ ^ 4 := by
        calc _ ≤ (2 * ‖w‖) ^ 4 := pow_le_pow_left₀ h0.le (by linarith) 4
          _ = _ := by ring
      calc _ ≤ D / ‖w‖ ^ 4 * (16 * ‖w‖ ^ 4) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 16 * D := by field_simp
        _ ≤ _ := by linarith
  refine ⟨∫ w : Point, 16 * (A + D) * (1 + ‖w‖) ^ (-((4 : ℕ) : ℝ)),
    integral_nonneg fun w => by positivity, fun k hk => ?_⟩
  have h1 : Integrable (apertureTransform c k) := (hb.const_mul _).mono'
    (continuous_apertureTransform hc.continuous hcc k).aestronglyMeasurable
      (ae_of_all _ (hpt k hk))
  exact ⟨h1, integral_mono h1.norm (hb.const_mul _) (hpt k hk)⟩

/-- The free half-wave of a plane wave with an aperture. It is bounded, and it has a Lipschitz
constant in the direction and in the phase, both of the size of a power of the frequency. -/
theorem freeWave_plane_bounds {c : Point → ℂ} {I k : ℝ} (hk : 1 ≤ k)
    (hi : Integrable (apertureTransform c k)) (hI : ∫ w, ‖apertureTransform c k w‖ ≤ I) (s : ℝ)
    (ν ν' x : Point) (θ θ' : ℝ) :
    ‖freeWave s (fun y => c y * wave k (⟪ν, y⟫ + θ)) x‖ ≤ I * k ^ 3 ∧
    ‖freeWave s (fun y => c y * wave k (⟪ν, y⟫ + θ)) x -
      freeWave s (fun y => c y * wave k (⟪ν', y⟫ + θ')) x‖ ≤
        I * k ^ 4 * ((‖x‖ + |s|) * ‖ν - ν'‖ + |θ - θ'|) := by
  have hk0 : 0 < k := one_pos.trans_le hk
  have hI0 : 0 ≤ I := (integral_nonneg fun w => norm_nonneg _).trans hI
  let a : ℂ := ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3
  have ha : ‖a‖ ≤ k ^ 3 := by
    simp only [a, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    rw [abs_of_pos (by positivity)]
    exact div_le_self hk0.le (by linarith [Real.pi_gt_three])
  let φ : Point → ℝ → Point → ℝ := fun ν θ w => ⟪ν, x⟫ + θ + (-⟪x, w⟫ - s * ‖ν - w‖)
  have he (ν : Point) (θ : ℝ) : freeWave s (fun y => c y * wave k (⟪ν, y⟫ + θ)) x =
      a * ∫ w, wave k (φ ν θ w) * apertureTransform c k w := by
    have h1 : (fun y => c y * wave k (⟪ν, y⟫ + θ)) = fun y => c y * wave k ⟪ν, y⟫ * wave k θ := by
      funext y
      rw [wave_add, mul_assoc]
    rw [h1, freeWave_mul_const, freeWave_plane c s ν x hk0, finrank_euclideanSpace_fin]
    have h2 : ∫ w, wave k (φ ν θ w) * apertureTransform c k w = wave k ⟪ν, x⟫ * wave k θ *
        ∫ w, wave k (-⟪x, w⟫ - s * ‖ν - w‖) * apertureTransform c k w := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [φ, wave_add]
      ring
    rw [h2]
    ring
  have hφ (ν : Point) (θ : ℝ) : Continuous (φ ν θ) := by fun_prop
  have hint (ν : Point) (θ : ℝ) :
      Integrable fun w => wave k (φ ν θ w) * apertureTransform c k w := by
    refine hi.bdd_mul (c := 1) ?_ (ae_of_all _ fun w => (RowEvaluation.norm_wave _ _).le)
    exact ((contDiff_wave k).continuous.comp (hφ ν θ)).aestronglyMeasurable
  constructor
  · rw [he, norm_mul, mul_comm]
    refine mul_le_mul ?_ ha (norm_nonneg _) hI0
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [norm_mul, RowEvaluation.norm_wave, one_mul] using hI
  · let E := (‖x‖ + |s|) * ‖ν - ν'‖ + |θ - θ'|
    have hE : 0 ≤ E := by positivity
    have h1 (w : Point) : |φ ν θ w - φ ν' θ' w| ≤ E := by
      have h2 : φ ν θ w - φ ν' θ' w = ⟪ν - ν', x⟫ + (θ - θ') - s * (‖ν - w‖ - ‖ν' - w‖) := by
        simp only [φ, inner_sub_left]
        ring
      have h3 := abs_real_inner_le_norm (ν - ν') x
      have h4 : |‖ν - w‖ - ‖ν' - w‖| ≤ ‖ν - ν'‖ := by
        refine (abs_norm_sub_norm_le _ _).trans_eq ?_
        rw [sub_sub_sub_cancel_right]
      have h5 : |s * (‖ν - w‖ - ‖ν' - w‖)| ≤ |s| * ‖ν - ν'‖ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      rw [h2]
      refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
        (add_le_add h3 le_rfl)) h5).trans_eq ?_)
      simp only [E]
      ring
    rw [he, he, ← mul_sub, ← integral_sub (hint ν θ) (hint ν' θ'), norm_mul]
    have h6 : ‖∫ w, (wave k (φ ν θ w) * apertureTransform c k w -
        wave k (φ ν' θ' w) * apertureTransform c k w)‖ ≤ k * E * I := by
      refine (norm_integral_le_of_norm_le (hi.norm.const_mul (k * E))
        (ae_of_all _ fun w => ?_)).trans ?_
      · rw [← sub_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right ((norm_wave_sub_le hk0.le _ _).trans
          (mul_le_mul_of_nonneg_left (h1 w) hk0.le)) (norm_nonneg _)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hI (by positivity)
    refine (mul_le_mul ha h6 (norm_nonneg _) (by positivity)).trans_eq ?_
    simp only [E]
    ring

/-- The integral over the two marks at the base point for the plane wave with the parameter
`d`. -/
def planeResponse (e : Point ≃ᵃⁱ[ℝ] Point) (c₀ : Point → ℝ) (c : Point → ℂ) (f : ℝ → ℝ)
    (p₀ p : Point) (ν : Dir → Point) (M : Point × Dir → ℝ) (κ : ℝ → ℂ) (k : ℝ) (d : Dir) : ℂ :=
  baseIntegral e c₀ c f p₀ p κ k fun x => wave k (dirPhase ν M x.2 x.1 d)

/-- The kernel of the short gap at the base point for the plane wave with the parameter `d`. -/
def kernelResponse (c₀ : Point → ℝ) (C : Point → ℂ) (f : ℝ → ℝ) (p₀ p : Point) (b : Point → ℂ)
    (ν : Dir → Point) (M : Point × Dir → ℝ) (κ : ℝ → ℂ) (k : ℝ) (d : Dir) : ℂ :=
  ∫ z, (c₀ z : ℂ) * ∫ s, κ s * (wave k (dirPhase ν M z z d + s) *
    stepKernel C f p b s k ⟪z - p₀, p⟫ (ν d))

/-- The weight of the second mark when the first mark is at `x`. -/
def stepAperture (c : Point → ℂ) (f : ℝ → ℝ) (p₀ p x y : Point) : ℂ :=
  c y * ((f ⟪x - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ)

section

variable {c : Point → ℂ} {f : ℝ → ℝ} {p₀ p : Point}

/-- The weight of the second mark is smooth. -/
theorem contDiff_stepAperture (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) (p₀ p x : Point) :
    ContDiff ℝ ∞ (stepAperture c f p₀ p x) :=
  hc.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
    (hf.comp ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const))))

/-- The transform of the weight of the second mark, uniformly for the first mark in a compact
set. -/
theorem exists_step_bound (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c) (hf : ContDiff ℝ ∞ f)
    (p₀ p : Point) {K : Set Point} (hK : IsCompact K) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ x ∈ K, ∀ k : ℝ, 1 ≤ k →
      Integrable (apertureTransform (stepAperture c f p₀ p x) k) ∧
        ∫ w, ‖apertureTransform (stepAperture c f p₀ p x) k w‖ ≤ I := by
  let g : Point → ℝ := fun x => f ⟪x - p₀, p⟫
  have hg : ContDiff ℝ ∞ g := hf.comp ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
  let c' : Point → ℂ := fun y => c y * (g y : ℂ)
  have hc' : ContDiff ℝ ∞ c' := hc.mul (Complex.ofRealCLM.contDiff.comp hg)
  have hcc' : HasCompactSupport c' := hcc.mul_right
  obtain ⟨I₁, hI₁, h1⟩ := exists_transform_bound hc hcc
  obtain ⟨I₂, hI₂, h2⟩ := exists_transform_bound hc' hcc'
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine ⟨|B| * I₁ + I₂, by positivity, fun x hx k hk => ?_⟩
  obtain ⟨i1, b1⟩ := h1 k hk
  obtain ⟨i2, b2⟩ := h2 k hk
  have hw (w : Point) : Continuous fun y : Point => wave k ⟪w, y⟫ :=
    (contDiff_wave k).continuous.comp (continuous_const.inner continuous_id)
  have he : apertureTransform (stepAperture c f p₀ p x) k = fun w =>
      (g x : ℂ) * apertureTransform c k w - apertureTransform c' k w := by
    funext w
    have j1 : Integrable fun y => wave k ⟪w, y⟫ * c y :=
      ((hw w).mul hc.continuous).integrable_of_hasCompactSupport hcc.mul_left
    have j2 : Integrable fun y => wave k ⟪w, y⟫ * c' y :=
      ((hw w).mul hc'.continuous).integrable_of_hasCompactSupport hcc'.mul_left
    simp only [apertureTransform]
    rw [← integral_const_mul, ← integral_sub (j1.const_mul _) j2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [stepAperture, c', g]
    push_cast
    ring
  rw [he]
  have i3 := (i1.const_mul (g x : ℂ)).sub i2
  refine ⟨i3, ?_⟩
  have h3 (w : Point) : ‖(g x : ℂ) * apertureTransform c k w - apertureTransform c' k w‖ ≤
      |B| * ‖apertureTransform c k w‖ + ‖apertureTransform c' k w‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_abs_self B)) (norm_nonneg _)
  refine (integral_mono i3.norm ((i1.norm.const_mul |B|).add i2.norm) h3).trans ?_
  change ∫ w, (|B| * ‖apertureTransform c k w‖ + ‖apertureTransform c' k w‖) ≤ _
  rw [integral_add (i1.norm.const_mul |B|) i2.norm, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left b1 (abs_nonneg _)) b2

end

end HearingTetrahedra.Wave.PoleMoment
