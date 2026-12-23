import HearingTetrahedra.GermFormula.PlanarPolarChange

/-!
# From the polar crossing representation to the planar kernel limit

The only density-specific inputs are the equality of the endpoint integral with the polar
formula, measurability, and the uniform normalized kernel asymptotic. 
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set Filter
open scoped Topology

/-- Change the two radii and both angles in the iterated integral. -/
theorem nested_polar_rescale (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) {n : ℕ} (hn : 0<n) :
    nestedIntegral (polarDensity D U K n) / n =
      nestedIntegral (fun l w x y => rescaledPolarDensity D U K n (l,w,x,y)) := by
  let c := ‖D.q‖
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let ap := fun r s : ℝ => 2/safeAngularScale c r
  let aq := fun r s : ℝ => 2/safeAngularScale c s
  have h := nested_affine_rescale (polarDensity D U K n) (n:ℝ) (2*sqrt (n:ℝ))
    (fun r => c*n-r) ap aq D.phi D.psi hn' (by positivity)
    (fun r s => div_pos (by norm_num) (safeAngularScale_pos c r))
    (fun r s => div_pos (by norm_num) (safeAngularScale_pos c s))
  rw [h]
  unfold nestedIntegral
  simp_rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with l
  apply integral_congr_ae
  filter_upwards with w
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  have he := shellRightRadius_affine c hn (l,w,x,y)
  dsimp only [ap,aq] at *
  unfold rescaledPolarDensity
  dsimp only
  rw [← he]
  rfl

/-- Absolute integrability of the scaled kernel for every sufficiently
large time, since the uniform kernel asymptotic is bounded by a Gaussian. -/
theorem shellKernel_integrable_eventually (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hm : ∀ n, Measurable (fun z : ShellPoint => K n z.1 z.2.1 z.2.2.1 z.2.2.2))
    (hK : UniformCrossingAsymptotic K ‖D.q‖ D.nu
      (Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi))
      (Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi))) :
    ∀ᶠ n in atTop, Integrable (shellIntegrand (shellWindow D U)
      (shellLeftScale ‖D.q‖) (shellRightScale ‖D.q‖) (shellKernel D K) n) shellMeasure := by
  obtain ⟨M,hM,n₀,hbound⟩ := shellKernel_bound D U K hK
  filter_upwards [eventually_ge_atTop n₀] with n hn
  apply ((shellGaussian_integrable ‖D.q‖ (4/π^2) (by positivity)).const_mul M).mono'
    (shellKernel_measurable D U K hm n).aestronglyMeasurable
  filter_upwards with z
  by_cases hw : shellWindow D U n z
  · obtain ⟨hl,hr,hs,hx,hy⟩ := shellWindow_guard D U n z hw
    unfold shellIntegrand shellGaussian
    rw [if_pos hw, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (exp_pos _).le, abs_of_nonneg (angularWeight_nonneg _ _),
      abs_of_nonneg (angularWeight_nonneg _ _), if_pos hl]
    calc
      _ ≤ (exp (-z.2.1^2) *
        (exp (-(4/π^2)*z.2.2.1^2) * exp (-(4/π^2)*z.2.2.2^2))) * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul (angularWeight_bound hr hx) (angularWeight_bound hs hy)
            (angularWeight_nonneg _ _) (exp_pos _).le) (exp_pos _).le)
          (hbound n hn z hw) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · simp [shellIntegrand,hw,mul_nonneg hM (shellGaussian_nonneg _ _ _)]

/-- Iterated and product integrals agree for the absolutely integrable
four-coordinate density. -/
theorem nested_eq_shellIntegral (f : ShellPoint → ℝ) (hf : Integrable f shellMeasure) :
    nestedIntegral (fun l w x y => f (l,w,x,y)) = ∫ z, f z ∂shellMeasure := by
  unfold nestedIntegral shellMeasure at *
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with l hl
  rw [integral_prod _ hl]
  apply integral_congr_ae
  filter_upwards [hl.prod_right_ae] with w hw
  rw [integral_prod _ hw]

end HearingTetrahedra.GermFormula.BlockAmplitude
