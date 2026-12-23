import HearingTetrahedra.LowContactFormula.BlockGerm
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Gaussian means in the plane

The local Gaussian mean of a function in the plane is a radial integral of its circle
means.  If the circle mean is analytic at the origin, the local mean has a complete
expansion, with the Taylor coefficients of the circle mean multiplied by values of the
Gamma function.
-/

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeGerm

/-- The point of the plane with given polar coordinates. -/
def circlePoint (ρ θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[ρ * cos θ, ρ * sin θ]

theorem norm_circlePoint {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : ‖circlePoint ρ θ‖ = ρ := by
  refine (sq_eq_sq₀ (norm_nonneg _) hρ).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [circlePoint, Real.norm_eq_abs, sq_abs]
  change (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = ρ ^ 2
  linear_combination ρ ^ 2 * cos_sq_add_sin_sq θ

theorem smul_circlePoint (x ρ θ : ℝ) : x • circlePoint ρ θ = circlePoint (x * ρ) θ := by
  ext i
  fin_cases i <;> simp [circlePoint, mul_assoc]

theorem measurable_circlePoint : Measurable fun p : ℝ × ℝ => circlePoint p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun i => ?_)
  fin_cases i
  · exact (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 * cos p.2)
  · exact (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 * sin p.2)

/-- Integration in polar coordinates. -/
theorem integral_circlePoint (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ g, f g = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 * f (circlePoint p.1 p.2) := by
  have h1 := (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding f
  have h2 := (volume_preserving_finTwoArrow ℝ).symm.integral_comp
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
    fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x)
  rw [← h1, ← h2, ← integral_comp_polarCoord_symm]
  rfl

/-- The circle mean of a function in the plane, cut off at the radius `δ`. -/
def cutMean (δ : ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ) : ℝ :=
  if s ≤ δ then (2 * π)⁻¹ * ∫ θ in Ioo (-π) π, H (circlePoint s θ) else 0

private theorem moment_formula (j : ℕ) :
    IntegrableOn (fun ρ : ℝ => 2 * ρ * exp (-ρ ^ 2) * ρ ^ j) (Ioi 0) ∧
      ∫ ρ in Ioi (0 : ℝ), 2 * ρ * exp (-ρ ^ 2) * ρ ^ j = Gamma ((j : ℝ) / 2 + 1) := by
  have he : EqOn (fun ρ : ℝ => 2 * (ρ ^ ((j : ℝ) + 1) * exp (-ρ ^ (2 : ℝ))))
      (fun ρ : ℝ => 2 * ρ * exp (-ρ ^ 2) * ρ ^ j) (Ioi 0) := fun ρ hρ => by
    beta_reduce
    rw [rpow_add_one (ne_of_gt hρ), rpow_natCast, rpow_two]
    ring
  have hj : (-1 : ℝ) < (j : ℝ) + 1 := by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  constructor
  · exact IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_rpow hj two_pos).const_mul 2) he
      measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
      integral_rpow_mul_exp_neg_rpow two_pos hj]
    have : ((j : ℝ) + 1 + 1) / 2 = (j : ℝ) / 2 + 1 := by ring
    rw [this]
    ring

/-- **The local mean as a radial integral.** -/
theorem localMean_polar {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : Measurable H) {δ E : ℝ}
    (hE : 0 ≤ E) (hHb : ∀ g, ‖g‖ ≤ δ → |H g| ≤ E) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun ρ => 2 * ρ * exp (-ρ ^ 2) * cutMean δ H (x * ρ)) (Ioi 0) ∧
      localMean δ H x = ∫ ρ in Ioi (0 : ℝ), 2 * ρ * exp (-ρ ^ 2) * cutMean δ H (x * ρ) := by
  classical
  have hπ := pi_pos
  let F : ℝ × ℝ → ℝ := fun p => p.1 * (exp (-p.1 ^ 2) *
    if x * p.1 ≤ δ then H (circlePoint (x * p.1) p.2) else 0)
  have hFm : Measurable F := by
    have h1 : Measurable fun p : ℝ × ℝ => H (circlePoint (x * p.1) p.2) :=
      hH.comp (measurable_circlePoint.comp ((measurable_fst.const_mul x).prodMk measurable_snd))
    exact measurable_fst.mul ((by fun_prop : Measurable fun p : ℝ × ℝ => exp (-p.1 ^ 2)).mul
      (Measurable.ite (measurableSet_le (by fun_prop) measurable_const) h1 measurable_const))
  have hint : IntegrableOn F (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume) := by
    have h1 := ((moment_formula 0).1.integrable.const_mul (E / 2)).mul_prod
      (ν := volume.restrict (Ioo (-π) π)) (integrable_const (1 : ℝ))
    rw [IntegrableOn, ← Measure.prod_restrict]
    refine h1.mono' hFm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).mpr
      (Eventually.of_forall fun p hp => ?_)
    have hp0 : 0 < p.1 := hp.1
    have h2 : |if x * p.1 ≤ δ then H (circlePoint (x * p.1) p.2) else 0| ≤ E := by
      split_ifs with h
      · exact hHb _ (by rwa [norm_circlePoint (by positivity)])
      · rwa [abs_zero]
    simp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos (exp_pos _)]
    calc _ ≤ p.1 * (exp (-p.1 ^ 2) * E) := by gcongr
      _ = _ := by ring
  have hsec (ρ : ℝ) : π⁻¹ * ∫ θ in Ioo (-π) π, F (ρ, θ) =
      2 * ρ * exp (-ρ ^ 2) * cutMean δ H (x * ρ) := by
    simp only [F, cutMean]
    split_ifs with h
    · rw [integral_const_mul, integral_const_mul]
      field_simp
    · simp
  have hprod := hint
  rw [IntegrableOn, ← Measure.prod_restrict] at hprod
  refine ⟨(hprod.integral_prod_left.const_mul π⁻¹).congr
    (Eventually.of_forall fun ρ => hsec ρ), ?_⟩
  have h1 : ∫ g : EuclideanSpace ℝ (Fin 2), exp (-‖g‖ ^ 2) *
      (if ‖x • g‖ ≤ δ then H (x • g) else 0) = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, F p := by
    rw [integral_circlePoint]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hp0 : 0 < p.1 := hp.1
    simp only [F]
    rw [smul_circlePoint, norm_circlePoint hp0.le, norm_circlePoint (by positivity)]
  have h2 := setIntegral_prod F hint
  rw [localMean, h1]
  have h3 : (π ^ (((2 : ℕ) : ℝ) / 2))⁻¹ = π⁻¹ := by norm_num
  rw [h3]
  refine (congrArg (fun y => π⁻¹ * y) h2).trans ?_
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ => hsec ρ

/-- The Taylor expansion of a scaled analytic function. -/
theorem exists_scaled_taylor {M : ℝ → ℝ} (hM : AnalyticAt ℝ M 0) (C₀ : ℝ) {R : ℝ} (hR : 0 < R)
    (J : ℕ) : ∃ C r : ℝ, 0 < r ∧ ∀ s, |s| < r → |C₀ * M (s / R) - ∑ j ∈ Finset.range (J + 1),
      C₀ * (iteratedDeriv j M 0 / (Nat.factorial j : ℝ)) / R ^ j * s ^ j| ≤ C * |s| ^ (J + 1) := by
  have h1 := hM.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (J + 1)
  obtain ⟨C, hC⟩ := h1.bound
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨|C₀| * (C / R ^ (J + 1)), r * R, by positivity, fun s hs => ?_⟩
  have h3 := h2 (y := s / R) (by
    rwa [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hR, div_lt_iff₀ hR])
  simp only [zero_add, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Real.norm_eq_abs, abs_pow,
    abs_abs] at h3
  have h4 : C₀ * M (s / R) - ∑ j ∈ Finset.range (J + 1),
      C₀ * (iteratedDeriv j M 0 / (Nat.factorial j : ℝ)) / R ^ j * s ^ j = C₀ * (M (s / R) -
        ∑ j ∈ Finset.range (J + 1), iteratedDeriv j M 0 / (Nat.factorial j : ℝ) * (s / R) ^ j) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow]
    ring
  rw [h4, abs_mul]
  refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg C₀)).trans (le_of_eq ?_)
  rw [abs_div, abs_of_pos hR, div_pow]
  ring

/-- **Expansion of the local mean** from the Taylor expansion of the circle mean. -/
theorem expandsThrough_localMean {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : Measurable H) {δ E : ℝ}
    (hδ : 0 < δ) (hHb : ∀ g, ‖g‖ ≤ δ → |H g| ≤ E) {M : ℝ → ℝ} {c : ℕ → ℝ} {J : ℕ}
    (hM : ∃ C r : ℝ, 0 < r ∧ ∀ s, |s| < r →
      |M s - ∑ j ∈ Finset.range (J + 1), c j * s ^ j| ≤ C * |s| ^ (J + 1))
    (hmean : ∀ s, 0 ≤ s → s ≤ δ → (2 * π)⁻¹ * ∫ θ in Ioo (-π) π, H (circlePoint s θ) = M s)
    (κ : ℝ) : ExpandsThrough (fun N => κ * localMean δ H (mesh N))
      (fun j => κ * (Gamma ((j : ℝ) / 2 + 1) * c j)) J := by
  have hπ := pi_pos
  have hE : 0 ≤ E := (abs_nonneg _).trans (hHb 0 (by simpa using hδ.le))
  let P : ℝ → ℝ := fun s => ∑ j ∈ Finset.range (J + 1), c j * s ^ j
  obtain ⟨C, r, hr, hC⟩ : ∃ C r : ℝ, 0 < r ∧ ∀ s, |s| < r → |M s - P s| ≤ C * |s| ^ (J + 1) := hM
  set s₀ := min r δ / 2 with hs₀
  have hs0 : 0 < s₀ := by have := lt_min hr hδ; positivity
  have hs1 : s₀ < r := by
    have := lt_min hr hδ
    linarith [min_le_left r δ]
  have hs2 : s₀ ≤ δ := by
    have := lt_min hr hδ
    linarith [min_le_right r δ]
  have hcut (s : ℝ) (hs : 0 ≤ s) : |cutMean δ H s| ≤ E := by
    rw [cutMean]
    split_ifs with h
    · have h1 : ‖∫ θ in Ioo (-π) π, H (circlePoint s θ)‖ ≤ E * volume.real (Ioo (-π) π) :=
        norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
          fun θ _ => hHb _ (by rwa [norm_circlePoint hs])
      rw [Real.volume_real_Ioo_of_le (by linarith), Real.norm_eq_abs] at h1
      rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith
    · rwa [abs_zero]
  -- the bound on the whole half-line
  obtain ⟨D, hD, hDb⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ s, 0 ≤ s → |cutMean δ H s - P s| ≤ D * s ^ (J + 1) := by
    refine ⟨|C| + (E / s₀ ^ (J + 1) + ∑ j ∈ Finset.range (J + 1), |c j| / s₀ ^ (J + 1 - j)),
      by positivity, fun s hs => ?_⟩
    have hsJ : 0 ≤ s ^ (J + 1) := pow_nonneg hs _
    rcases lt_or_ge s s₀ with h | h
    · have h1 : cutMean δ H s = M s := by
        rw [cutMean, if_pos (h.le.trans hs2), hmean s hs (h.le.trans hs2)]
      have h2 := hC s (by rw [abs_of_nonneg hs]; linarith)
      rw [h1]
      refine h2.trans ?_
      rw [abs_of_nonneg hs, add_mul]
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self C) hsJ
      have h4 : 0 ≤ (E / s₀ ^ (J + 1) + ∑ j ∈ Finset.range (J + 1), |c j| / s₀ ^ (J + 1 - j)) *
        s ^ (J + 1) := by positivity
      linarith
    · have h1 : E ≤ E / s₀ ^ (J + 1) * s ^ (J + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le h _) hE
      have h2 : |P s| ≤ ∑ j ∈ Finset.range (J + 1), |c j| / s₀ ^ (J + 1 - j) * s ^ (J + 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj' : j ≤ J + 1 := (Finset.mem_range.mp hj).le
        rw [abs_mul, abs_of_nonneg (pow_nonneg hs j), div_mul_eq_mul_div,
          le_div_iff₀ (by positivity), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc s ^ j * s₀ ^ (J + 1 - j) ≤ s ^ j * s ^ (J + 1 - j) := by gcongr
          _ = s ^ (J + 1) := by rw [← pow_add, Nat.add_sub_cancel' hj']
      rw [← Finset.sum_mul] at h2
      have h3 : 0 ≤ |C| * s ^ (J + 1) := by positivity
      refine (abs_sub _ _).trans ?_
      rw [add_mul, add_mul]
      linarith [hcut s hs]
  refine expandsThrough_of_bound (C := |κ| * (D * Gamma (((J + 1 : ℕ) : ℝ) / 2 + 1))) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  set x := mesh N
  have hx : 0 < x := mesh_pos hN
  obtain ⟨hI, hval⟩ := localMean_polar hH hE hHb hx
  have hPI : IntegrableOn (fun ρ => 2 * ρ * exp (-ρ ^ 2) * P (x * ρ)) (Ioi 0) ∧
      ∫ ρ in Ioi (0 : ℝ), 2 * ρ * exp (-ρ ^ 2) * P (x * ρ) =
        ∑ j ∈ Finset.range (J + 1), Gamma ((j : ℝ) / 2 + 1) * c j * x ^ j := by
    have h1 (ρ : ℝ) : 2 * ρ * exp (-ρ ^ 2) * P (x * ρ) = ∑ j ∈ Finset.range (J + 1),
        c j * x ^ j * (2 * ρ * exp (-ρ ^ 2) * ρ ^ j) := by
      simp only [P]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
    simp only [h1]
    refine ⟨integrable_finsetSum _ fun j _ => (moment_formula j).1.const_mul _, ?_⟩
    rw [integral_finsetSum _ fun j _ => (moment_formula j).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (moment_formula j).2]
    ring
  have h1 : ∑ j ∈ Finset.range (J + 1), κ * (Gamma ((j : ℝ) / 2 + 1) * c j) * x ^ j =
      κ * ∫ ρ in Ioi (0 : ℝ), 2 * ρ * exp (-ρ ^ 2) * P (x * ρ) := by
    rw [hPI.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hval, ← mul_sub, ← integral_sub hI hPI.1, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
  have h2 := (moment_formula (J + 1)).1.const_mul (D * x ^ (J + 1))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h2 ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun ρ hρ => ?_))).trans (le_of_eq ?_)
  · have hρ0 : 0 < ρ := hρ
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    calc _ ≤ 2 * ρ * exp (-ρ ^ 2) * (D * (x * ρ) ^ (J + 1)) := by
          gcongr
          exact hDb _ (by positivity)
      _ = _ := by rw [mul_pow]; ring
  · rw [integral_const_mul, (moment_formula (J + 1)).2]
    ring

end HearingTetrahedra.LowContactFormula
