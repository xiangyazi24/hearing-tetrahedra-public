import HearingTetrahedra.GermFormula.PlanarAngularWeight
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Joint radial-angular saddle on a fixed product space

The variables are the first radius divided by duration, the rescaled sum of the radii, and the
two Gaussian angular coordinates. A single dominated convergence argument treats both moving
angular windows in the kernel calculation.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open MeasureTheory Real Filter Set
open scoped Topology

/-- The radial fraction, sheared radial coordinate, and two angular
Gaussian coordinates. -/
abbrev ShellPoint := ℝ × (ℝ × (ℝ × ℝ))

/-- Product Lebesgue measure of the four rescaled variables. -/
def shellMeasure : Measure ShellPoint :=
  (volume : Measure ℝ).prod (volume.prod (volume.prod volume))

/-- The fixed radial-fraction interval. -/
def shellInterval (c l : ℝ) : Prop := l ∈ Ioo (c/4) (3*c/4)

/-- Separated Gaussian envelope on the fixed radial interval. -/
def shellGaussian (c b : ℝ) (z : ShellPoint) : ℝ := by
  classical
  exact if shellInterval c z.1 then exp (-z.2.1^2) *
    (exp (-b*z.2.2.1^2) * exp (-b*z.2.2.2^2)) else 0

/-- The separated shell envelope is nonnegative. -/
theorem shellGaussian_nonneg (c b : ℝ) (z : ShellPoint) :
    0 ≤ shellGaussian c b z := by
  unfold shellGaussian
  split <;> positivity

/-- The separated Gaussian envelope is integrable for every positive
angular exponent. -/
theorem shellGaussian_integrable (c b : ℝ) (hb : 0 < b) :
    Integrable (shellGaussian c b) shellMeasure := by
  let I := Ioo (c/4) (3*c/4)
  have hI : IntegrableOn (fun _ : ℝ => (1:ℝ)) I :=
    integrableOn_const (by simp [I, Real.volume_Ioo])
  have hIi := hI.integrable_indicator measurableSet_Ioo
  have h₁ : Integrable (fun x : ℝ => exp (-x^2)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (b:=1) one_pos
  have h₂ : Integrable (fun x : ℝ => exp (-b*x^2)) := integrable_exp_neg_mul_sq hb
  have h := hIi.mul_prod (h₁.mul_prod (h₂.mul_prod h₂))
  convert h using 1
  funext z
  unfold shellGaussian shellInterval I
  by_cases hz : z.1 ∈ Ioo (c/4) (3*c/4) <;> simp [hz]
  rfl

/-- The limiting shell mass equals the interval length times three
unit Gaussian integrals. -/
theorem shellGaussian_integral (c : ℝ) (hc : 0 < c) :
    (∫ z, shellGaussian c 1 z ∂shellMeasure) =
      (c/2) * (sqrt π)^3 := by
  let I := Ioo (c/4) (3*c/4)
  have he : shellGaussian c 1 = fun z : ShellPoint =>
      I.indicator (fun _ => (1:ℝ)) z.1 *
       (exp (-z.2.1^2) * (exp (-z.2.2.1^2)*exp (-z.2.2.2^2))) := by
    funext z
    unfold shellGaussian shellInterval I
    by_cases hz : z.1 ∈ Ioo (c/4) (3*c/4) <;> simp [hz]
  have hI : (∫ l : ℝ, I.indicator (fun _ => (1:ℝ)) l) = c/2 := by
    rw [integral_indicator measurableSet_Ioo, integral_const]
    simp only [smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ioo]
    rw [show 3*c/4-c/4 = c/2 by ring,
      ENNReal.toReal_ofReal (show 0 ≤ c/2 by linarith)]
  have hg : (∫ x : ℝ, exp (-x^2)) = sqrt π := by
    simpa only [neg_one_mul, div_one] using integral_gaussian (1:ℝ)
  rw [he, shellMeasure]
  dsimp only
  change (∫ z : ℝ × (ℝ × (ℝ × ℝ)), I.indicator (fun _ => (1:ℝ)) z.1 *
    (exp (-z.2.1^2) * (exp (-z.2.2.1^2)*exp (-z.2.2.2^2)))
      ∂(volume : Measure ℝ).prod (volume.prod (volume.prod volume))) = _
  rw [integral_prod_mul (I.indicator fun _ => (1:ℝ))
      (fun z : ℝ × (ℝ × ℝ) => exp (-z.1^2) * (exp (-z.2.1^2)*exp (-z.2.2^2))),
    integral_prod_mul (fun x : ℝ => exp (-x^2))
      (fun z : ℝ × ℝ => exp (-z.1^2) * exp (-z.2^2)),
    integral_prod_mul (fun x : ℝ => exp (-x^2)) (fun x : ℝ => exp (-x^2)), hI, hg]
  ring

/-- Joint rescaled integrand, with the optical cutoff and the exact two
cosine weights kept together. -/
def shellIntegrand (window : ℕ → ShellPoint → Prop)
    [∀ n z, Decidable (window n z)] (R S A : ℕ → ShellPoint → ℝ)
    (n : ℕ) (z : ShellPoint) : ℝ :=
  if window n z then exp (-z.2.1^2) *
    (angularWeight (R n z) z.2.2.1 * angularWeight (S n z) z.2.2.2) * A n z
  else 0

/-- Joint dominated convergence with a moving optical window. The
amplitude is a normalized kernel value, not an already integrated
crossing. Uniform boundedness is needed only eventually in time. -/
theorem joint_shell_limit (c D : ℝ) (hc : 0 < c)
    (window : ℕ → ShellPoint → Prop) [∀ n z, Decidable (window n z)]
    (R S A : ℕ → ShellPoint → ℝ)
    (hguard : ∀ n z, window n z → shellInterval c z.1 ∧
      0 < R n z ∧ 0 < S n z ∧ |z.2.2.1 / R n z| ≤ π/2 ∧
      |z.2.2.2 / S n z| ≤ π/2)
    (hM : ∃ M : ℝ, 0 ≤ M ∧ ∃ n₀, ∀ n ≥ n₀, ∀ z, window n z → |A n z| ≤ M)
    (hmeas : ∀ n, Measurable (shellIntegrand window R S A n))
    (hpoint : ∀ z, shellInterval c z.1 →
      (∀ᶠ n in atTop, window n z) ∧ Tendsto (fun n => R n z) atTop atTop ∧
      Tendsto (fun n => S n z) atTop atTop ∧ Tendsto (fun n => A n z) atTop (𝓝 D)) :
    Tendsto (fun n => ∫ z, shellIntegrand window R S A n z ∂shellMeasure) atTop
      (𝓝 (D*(c/2)*(sqrt π)^3)) := by
  obtain ⟨M,hM,n₀,hbound⟩ := hM
  let F := fun n z => if n₀ ≤ n then shellIntegrand window R S A n z else 0
  let G := fun z => M * shellGaussian c (4/π^2) z
  let F₀ := fun z => D * shellGaussian c 1 z
  have hGi : Integrable G shellMeasure :=
    (shellGaussian_integrable c _ (by positivity)).const_mul M
  have hFa (n : ℕ) : AEStronglyMeasurable (F n) shellMeasure := by
    unfold F
    split <;> first | exact (hmeas n).aestronglyMeasurable | exact aestronglyMeasurable_const
  have hdom (n : ℕ) : ∀ᵐ z ∂shellMeasure, ‖F n z‖ ≤ G z := by
    apply Filter.Eventually.of_forall
    intro z
    by_cases hn : n₀ ≤ n
    · by_cases hw : window n z
      · obtain ⟨hl,hr,hs,hx,hy⟩ := hguard n z hw
        rw [show F n z = shellIntegrand window R S A n z by simp [F,hn],
          shellIntegrand, if_pos hw, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (exp_pos _).le, abs_of_nonneg (angularWeight_nonneg _ _),
          abs_of_nonneg (angularWeight_nonneg _ _)]
        unfold G shellGaussian
        rw [if_pos hl]
        have h₁ := angularWeight_bound hr hx
        have h₂ := angularWeight_bound hs hy
        have h₃ := hbound n hn z hw
        calc
          _ ≤ (exp (-z.2.1^2) * (exp (-(4/π^2)*z.2.2.1^2) *
              exp (-(4/π^2)*z.2.2.2^2))) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul h₁ h₂ (angularWeight_nonneg _ _) (exp_pos _).le)
              (exp_pos _).le) h₃ (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · simp [F,hn,shellIntegrand,hw,G,mul_nonneg hM (shellGaussian_nonneg _ _ _)]
    · simp [F,hn,G,mul_nonneg hM (shellGaussian_nonneg _ _ _)]
  have hconv : ∀ᵐ z ∂shellMeasure, Tendsto (fun n => F n z) atTop (𝓝 (F₀ z)) := by
    apply Filter.Eventually.of_forall
    intro z
    by_cases hl : shellInterval c z.1
    · obtain ⟨hw,hr,hs,ha⟩ := hpoint z hl
      have h₁ := angularWeight_tendsto hr z.2.2.1
      have h₂ := angularWeight_tendsto hs z.2.2.2
      have ht := ((tendsto_const_nhds.mul (h₁.mul h₂)).mul ha :
        Tendsto (fun n => exp (-z.2.1^2) *
          (angularWeight (R n z) z.2.2.1 * angularWeight (S n z) z.2.2.2) * A n z)
          atTop _)
      have ht' : Tendsto (fun n => exp (-z.2.1^2) *
          (angularWeight (R n z) z.2.2.1 * angularWeight (S n z) z.2.2.2) * A n z)
          atTop (𝓝 (F₀ z)) := by
        convert ht using 1 ; simp [F₀,shellGaussian,hl] ; ring
      refine ht'.congr' ?_
      filter_upwards [hw,eventually_ge_atTop n₀] with n hwin hn
      simp [F,shellIntegrand,hwin,hn]
    · have hw (n : ℕ) : ¬window n z := fun h => hl (hguard n z h).1
      have hzero : F₀ z = 0 := by simp [F₀,shellGaussian,hl]
      rw [hzero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with n
      simp [F,shellIntegrand,hw]
  have hd := tendsto_integral_of_dominated_convergence G hFa hGi hdom hconv
  have he : (∫ z, F₀ z ∂shellMeasure) = D*(c/2)*(sqrt π)^3 := by
    unfold F₀
    rw [integral_const_mul,shellGaussian_integral c hc]
    ring
  rw [he] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  simp [F,hn]

end HearingTetrahedra.GermFormula.BlockAmplitude
