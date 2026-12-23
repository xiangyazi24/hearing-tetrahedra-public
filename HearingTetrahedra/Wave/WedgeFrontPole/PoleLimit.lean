import HearingTetrahedra.Wave.WedgeFrontPole.AbelMeans

/-!
# The limit of the Abel means at a pole

At an optical azimuth the Poisson part of the Abel density contributes one half of the value at
the pole. The conjugate part contributes the principal value, which is the absolutely convergent
integral of the mean of the integrand and of its reflection at the pole.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The mean of a function and its reflection. -/
def evenMean (f : ℝ → ℂ) (q : ℝ) : ℂ := (f q + f (-q)) / 2

/-- The cosine sum has mean zero. -/
theorem integral_cosSum {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∫ x in (-Real.pi)..Real.pi, cosSum a x = 0 := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let F : ℕ → ℝ → ℝ := fun j x => a ^ (j + 1) * Real.cos (((j : ℝ) + 1) * x)
  have hcont (j : ℕ) : Continuous (F j) := by fun_prop
  have hF (j : ℕ) : IntegrableOn (F j) (Ioc (-Real.pi) Real.pi) := (hcont j).integrableOn_Ioc
  have hn (j : ℕ) : ∫ x in Ioc (-Real.pi) Real.pi, ‖F j x‖ ≤ a ^ (j + 1) * (2 * Real.pi) := by
    have h1 : ∫ x in Ioc (-Real.pi) Real.pi, ‖F j x‖ ≤
        ∫ _ in Ioc (-Real.pi) Real.pi, a ^ (j + 1) := by
      refine setIntegral_mono (hF j).norm (by simp) fun x => ?_
      simp only [F]
      rw [norm_mul, Real.norm_of_nonneg (pow_pos ha _).le, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (pow_pos ha _).le (Real.abs_cos_le_one _)
    refine h1.trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hπ, smul_eq_mul]
    ring
  have hs : Summable fun j => ∫ x in Ioc (-Real.pi) Real.pi, ‖F j x‖ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun v => norm_nonneg _) hn ?_
    refine Summable.mul_right _ ?_
    simpa only [pow_succ] using (summable_geometric_of_lt_one ha.le ha1).mul_right a
  have h1 := (hasSum_integral_of_summable_integral_norm hF hs).tsum_eq
  have h2 (j : ℕ) : ∫ x in Ioc (-Real.pi) Real.pi, F j x = 0 := by
    rw [← intervalIntegral.integral_of_le hπ]
    simp only [F]
    have h3 : ((j : ℝ) + 1) ≠ 0 := by positivity
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ h3,
      integral_cos]
    have h4 : Real.sin (((j : ℝ) + 1) * Real.pi) = 0 := by
      exact_mod_cast Real.sin_nat_mul_pi (j + 1)
    rw [mul_neg, Real.sin_neg, h4]
    simp
  have h3 (x : ℝ) : ∑' j, F j x = cosSum a x := (hasSum_trigonometric ha.le ha1 x).1.tsum_eq
  simp only [h2, h3, tsum_zero] at h1
  rw [intervalIntegral.integral_of_le hπ]
  exact h1.symm

/-- The Poisson kernel has mass one half on a period. -/
theorem integral_poissonHalf {a ν : ℝ} (ha : 0 < a) (ha1 : a < 1) (hν : 0 < ν) :
    ∫ q in (-(Real.pi / ν))..(Real.pi / ν), ν / (2 * Real.pi) * poissonHalf a (ν * q) =
      1 / 2 := by
  have hπ := Real.pi_pos
  have e1 : ν * -(Real.pi / ν) = -Real.pi := by field_simp
  have e2 : ν * (Real.pi / ν) = Real.pi := by field_simp
  have c1 := (continuous_sums ha.le ha1).1
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hν.ne', e1, e2]
  simp only [poissonHalf_eq ha.le ha1]
  rw [intervalIntegral.integral_add (by simp) (c1.intervalIntegrable _ _), integral_cosSum ha ha1,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- The density of an Abel mean is continuous. -/
theorem continuous_abelDensity {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (ν : ℝ) :
    Continuous (abelDensity ν a) := by
  obtain ⟨c1, c2⟩ := continuous_sums ha.le ha1
  have l1 : Continuous fun y : ℝ => ν * (y - Real.pi) := by fun_prop
  have l2 : Continuous fun y : ℝ => ν * (y + Real.pi) := by fun_prop
  have c3 : Continuous (poissonHalf a) :=
    (continuous_const.add c1).congr fun x => (poissonHalf_eq ha.le ha1 x).symm
  exact continuous_const.mul ((Complex.continuous_ofReal.comp ((c3.comp l1).add (c3.comp l2))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp ((c2.comp l1).sub (c2.comp l2)))))

/-- The trigonometric sums only depend on the angle. -/
theorem sums_congr {a x y : ℝ} (hc : Real.cos x = Real.cos y) (hs : Real.sin x = Real.sin y) :
    poissonHalf a x = poissonHalf a y ∧ sinSum a x = sinSum a y := by
  simp only [poissonHalf, sinSum, sumDenominator, hc, hs, and_self]

/-- The density at an azimuth near an optical one. -/
theorem abelDensity_optical {ν s₀ : ℝ} {n : ℤ} (hn : ν * (s₀ - Real.pi) = n * (2 * Real.pi))
    (a q : ℝ) : abelDensity ν a (s₀ + q) = ((ν / (2 * Real.pi) : ℝ) : ℂ) *
      (((poissonHalf a (ν * q) + poissonHalf a (ν * (s₀ + q + Real.pi)) : ℝ) : ℂ) +
        Complex.I * ((sinSum a (ν * q) - sinSum a (ν * (s₀ + q + Real.pi)) : ℝ) : ℂ)) := by
  have e1 : ν * (s₀ + q - Real.pi) = ν * q + n * (2 * Real.pi) := by linear_combination hn
  obtain ⟨h1, h2⟩ := sums_congr (a := a) (x := ν * (s₀ + q - Real.pi)) (y := ν * q)
    (by rw [e1, Real.cos_add_int_mul_two_pi]) (by rw [e1, Real.sin_add_int_mul_two_pi])
  rw [abelDensity, h1, h2]

/-- The parity of the trigonometric sums. -/
theorem sums_neg (a x : ℝ) : poissonHalf a (-x) = poissonHalf a x ∧
    sinSum a (-x) = -sinSum a x := by
  simp only [poissonHalf, sinSum, sumDenominator, Real.cos_neg, Real.sin_neg, true_and]
  ring

/-- The bound for the integrand after the value at the pole is subtracted. -/
theorem norm_pole_combination (P P₁ P₂ S S₁ S₂ : ℝ) (h h' h₀ : ℂ) :
    ‖((((P + P₁ : ℝ) : ℂ) + Complex.I * ((S - S₁ : ℝ) : ℂ)) * h +
        (((P + P₂ : ℝ) : ℂ) + Complex.I * ((-S - S₂ : ℝ) : ℂ)) * h') / 2 - (P : ℂ) * h₀‖ ≤
      |P| * (‖h - h₀‖ + ‖h' - h₀‖) + |S| * ‖h - h'‖ +
        ((|P₁| + |S₁|) * ‖h‖ + (|P₂| + |S₂|) * ‖h'‖) := by
  have e : (((((P + P₁ : ℝ) : ℂ) + Complex.I * ((S - S₁ : ℝ) : ℂ)) * h +
      (((P + P₂ : ℝ) : ℂ) + Complex.I * ((-S - S₂ : ℝ) : ℂ)) * h') / 2 - (P : ℂ) * h₀) =
      1 / 2 * ((P : ℂ) * ((h - h₀) + (h' - h₀)) + Complex.I * ((S : ℂ) * (h - h')) +
        (((P₁ : ℂ) - Complex.I * S₁) * h + ((P₂ : ℂ) - Complex.I * S₂) * h')) := by
    push_cast
    ring
  have n0 (x : ℝ) : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have n1 (x y : ℝ) : ‖(x : ℂ) - Complex.I * y‖ ≤ |x| + |y| := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, one_mul, n0, n0]
  have a1 : ‖(P : ℂ) * ((h - h₀) + (h' - h₀))‖ ≤ |P| * (‖h - h₀‖ + ‖h' - h₀‖) := by
    rw [norm_mul, n0]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
  have a2 : ‖Complex.I * ((S : ℂ) * (h - h'))‖ = |S| * ‖h - h'‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, n0]
  have a3 : ‖((P₁ : ℂ) - Complex.I * S₁) * h + ((P₂ : ℂ) - Complex.I * S₂) * h'‖ ≤
      (|P₁| + |S₁|) * ‖h‖ + (|P₂| + |S₂|) * ‖h'‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;>
      exact mul_le_mul_of_nonneg_right (n1 _ _) (norm_nonneg _)
  rw [e, norm_mul]
  have n2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [n2]
  have b1 := norm_add_le ((P : ℂ) * ((h - h₀) + (h' - h₀)) + Complex.I * ((S : ℂ) * (h - h')))
    (((P₁ : ℂ) - Complex.I * S₁) * h + ((P₂ : ℂ) - Complex.I * S₂) * h')
  have b2 := norm_add_le ((P : ℂ) * ((h - h₀) + (h' - h₀))) (Complex.I * ((S : ℂ) * (h - h')))
  have b3 : 0 ≤ |P| * (‖h - h₀‖ + ‖h' - h₀‖) + |S| * ‖h - h'‖ +
      ((|P₁| + |S₁|) * ‖h‖ + (|P₂| + |S₂|) * ‖h'‖) := by positivity
  linarith

/-- The integrand of an Abel mean after the reflection at the pole and the subtraction of
the value at the pole. -/
def poleIntegrand (ν s₀ : ℝ) (H : ℝ → ℂ) (a q : ℝ) : ℂ :=
  evenMean (fun q => abelDensity ν a (s₀ + q) * H q) q -
    ((ν / (2 * Real.pi) * poissonHalf a (ν * q) : ℝ) : ℂ) * H 0

/-- The integrand is bounded uniformly in the ratio. -/
theorem norm_poleIntegrand_le {ν s₀ : ℝ} (hν : 0 < ν) {n : ℤ}
    (hn : ν * (s₀ - Real.pi) = n * (2 * Real.pi)) {H : ℝ → ℂ} {ℓ B M c : ℝ} (hc : 0 < c)
    (hB : ∀ q, ‖H q‖ ≤ B) (hM : ∀ q q', ‖H q - H q'‖ ≤ M * |q - q'|)
    (hs : ∀ q, ℓ < |q| → H q = 0)
    (hreg : ∀ q, |q| ≤ ℓ → c ≤ 1 - Real.cos (ν * (s₀ + q + Real.pi))) {a : ℝ} (ha : 1 / 2 ≤ a)
    (ha1 : a < 1) {q : ℝ} (hq : |ν * q| ≤ Real.pi) :
    ‖poleIntegrand ν s₀ H a q‖ ≤ ν / (2 * Real.pi) *
      (14 * M / ν + 2 * ((1 / 2 + 4 / c + 2 / c) * B)) := by
  have hπ := Real.pi_pos
  have ha0 : 0 ≤ a := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hM 1 0)
  -- The terms away from the pole.
  have far (t : ℝ) : (|poissonHalf a (ν * (s₀ + t + Real.pi))| +
      |sinSum a (ν * (s₀ + t + Real.pi))|) * ‖H t‖ ≤ (1 / 2 + 4 / c + 2 / c) * B := by
    by_cases ht : |t| ≤ ℓ
    · have h1 := hreg t ht
      have h2 := abs_cosSum_le ha0 ha1.le hc h1
      have h3 := abs_sinSum_le ha0 hc h1
      have h4 : |poissonHalf a (ν * (s₀ + t + Real.pi))| ≤ 1 / 2 + 4 / c := by
        rw [poissonHalf_eq ha0 ha1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      have h5 : 2 / c * a ≤ 2 / c := mul_le_of_le_one_right (by positivity) ha1.le
      exact mul_le_mul (by linarith) (hB t) (norm_nonneg _) (by positivity)
    · rw [hs t (not_le.mp ht), norm_zero, mul_zero]
      positivity
  have near {x : ℝ} {C : ℝ} (hx : |x| * |ν * q| ≤ C) {y : ℂ} {D : ℝ}
      (hy : ‖y‖ ≤ D * |q|) (hD : 0 ≤ D) : |x| * ‖y‖ ≤ C * D / ν := by
    rw [abs_mul, abs_of_pos hν] at hx
    rw [le_div_iff₀ hν]
    calc |x| * ‖y‖ * ν ≤ |x| * (D * |q|) * ν := by gcongr
      _ = |x| * (ν * |q|) * D := by ring
      _ ≤ C * D := mul_le_mul_of_nonneg_right hx hD
  have k1 := abs_poissonHalf_mul_le ha ha1 hq
  have k2 := abs_sinSum_mul_le ha ha1 hq
  have b1 : ‖H q - H 0‖ ≤ M * |q| := by simpa using hM q 0
  have b2 : ‖H (-q) - H 0‖ ≤ M * |q| := by simpa using hM (-q) 0
  have b3 : ‖H q - H (-q)‖ ≤ 2 * M * |q| := by
    refine (hM q (-q)).trans_eq ?_
    rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    ring
  have c1 := near k1 b1 hM0
  have c2 := near k1 b2 hM0
  have c3 := near k2 b3 (by positivity)
  have d1 := far q
  have d2 := far (-q)
  have e1 : ν * -q = -(ν * q) := by ring
  have e2 : poleIntegrand ν s₀ H a q = ((ν / (2 * Real.pi) : ℝ) : ℂ) *
      ((((((poissonHalf a (ν * q) + poissonHalf a (ν * (s₀ + q + Real.pi)) : ℝ) : ℂ) +
        Complex.I * ((sinSum a (ν * q) - sinSum a (ν * (s₀ + q + Real.pi)) : ℝ) : ℂ)) * H q +
        (((poissonHalf a (ν * q) + poissonHalf a (ν * (s₀ + -q + Real.pi)) : ℝ) : ℂ) +
          Complex.I * ((-sinSum a (ν * q) - sinSum a (ν * (s₀ + -q + Real.pi)) : ℝ) : ℂ)) *
            H (-q)) / 2 - (poissonHalf a (ν * q) : ℂ) * H 0)) := by
    rw [poleIntegrand, evenMean, abelDensity_optical hn, abelDensity_optical hn, e1,
      (sums_neg a (ν * q)).1, (sums_neg a (ν * q)).2]
    push_cast
    ring
  rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_pole_combination _ _ _ _ _ _ _ _ _).trans ?_)
    (by positivity)
  rw [mul_add]
  have e3 : 14 * M / ν = 2 * M / ν + 2 * M / ν + 5 * (2 * M) / ν := by ring
  rw [e3]
  linarith

/-- The pointwise limit of the integrand. -/
theorem tendsto_poleIntegrand {ν s₀ : ℝ} (hν : 0 < ν) {H : ℝ → ℂ} {ℓ : ℝ}
    (hs : ∀ q, ℓ < |q| → H q = 0) (hreg : ∀ q, q ≠ 0 → |q| ≤ ℓ → RegularAzimuth ν (s₀ + q))
    {q : ℝ} (hq : |ν * q| ≤ Real.pi) (hq0 : q ≠ 0) :
    Tendsto (fun a => poleIntegrand ν s₀ H a q) (𝓝[<] 1)
      (𝓝 (evenMean (fun q => Complex.I * ((angularKernel ν (s₀ + q) : ℂ) * H q)) q)) := by
  have h1 (t : ℝ) (ht : t ≠ 0) : Tendsto (fun a => abelDensity ν a (s₀ + t) * H t) (𝓝[<] 1)
      (𝓝 (Complex.I * ((angularKernel ν (s₀ + t) : ℂ) * H t))) := by
    by_cases h2 : |t| ≤ ℓ
    · rw [← mul_assoc]
      exact (tendsto_abelDensity (hreg t ht h2)).mul_const (H t)
    · simp only [hs t (not_le.mp h2), mul_zero]
      exact tendsto_const_nhds
  have h2 : 0 < 1 - Real.cos (ν * q) := by
    have h3 := Real.cos_le_one_sub_mul_cos_sq hq
    have h4 : 0 < 2 / Real.pi ^ 2 * (ν * q) ^ 2 := by
      have := Real.pi_pos
      have : ν * q ≠ 0 := mul_ne_zero hν.ne' hq0
      positivity
    linarith
  have h3 := (((h1 q hq0).add (h1 (-q) (neg_ne_zero.mpr hq0))).div_const 2).sub
    (((Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_poissonHalf h2).const_mul (ν / (2 * Real.pi)))).mul_const (H 0))
  rw [mul_zero, Complex.ofReal_zero, zero_mul, sub_zero] at h3
  exact h3

/-- An integral over a symmetric interval is unchanged by the reflection. -/
theorem integral_evenMean {f : ℝ → ℂ} {L : ℝ} (hf : Continuous f) :
    ∫ q in (-L)..L, evenMean f q = ∫ q in (-L)..L, f q := by
  have h1 : ∫ q in (-L)..L, f (-q) = ∫ q in (-L)..L, f q := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have h2 : Continuous fun q => f (-q) := hf.comp continuous_neg
  simp only [evenMean, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add
    (hf.intervalIntegrable _ _) (h2.intervalIntegrable _ _), h1]
  ring

/-- The limit of the Abel means of a function near an optical azimuth. -/
theorem tendsto_pole {ν s₀ : ℝ} (hν : 0 < ν) {n : ℤ}
    (hn : ν * (s₀ - Real.pi) = n * (2 * Real.pi)) {H : ℝ → ℂ} (hH : Continuous H) {ℓ B M c : ℝ}
    (hc : 0 < c) (hℓ : ν * ℓ < Real.pi) (hB : ∀ q, ‖H q‖ ≤ B)
    (hM : ∀ q q', ‖H q - H q'‖ ≤ M * |q - q'|) (hs : ∀ q, ℓ < |q| → H q = 0)
    (hreg : ∀ q, q ≠ 0 → |q| ≤ ℓ → RegularAzimuth ν (s₀ + q))
    (hreg' : ∀ q, |q| ≤ ℓ → c ≤ 1 - Real.cos (ν * (s₀ + q + Real.pi))) :
    Tendsto (fun a => ∫ q, abelDensity ν a (s₀ + q) * H q) (𝓝[<] 1)
      (𝓝 (1 / 2 * H 0 + ∫ q, evenMean (fun q => Complex.I *
        ((angularKernel ν (s₀ + q) : ℂ) * H q)) q)) := by
  have hπ := Real.pi_pos
  have hL : ℓ < Real.pi / ν := by rwa [lt_div_iff₀ hν, mul_comm]
  have hL0 : 0 < Real.pi / ν := by positivity
  have hout (q : ℝ) (hq : q ∉ Ioc (-(Real.pi / ν)) (Real.pi / ν)) : ℓ < |q| := by
    by_contra h
    obtain ⟨h1, h2⟩ := abs_le.mp (not_lt.mp h)
    exact hq ⟨by linarith, by linarith⟩
  have hin (q : ℝ) (hq : q ∈ uIoc (-(Real.pi / ν)) (Real.pi / ν)) : |ν * q| ≤ Real.pi := by
    rw [uIoc_of_le (by linarith)] at hq
    rw [abs_mul, abs_of_pos hν, ← le_div_iff₀' hν]
    exact abs_le.mpr ⟨hq.1.le, hq.2⟩
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hev : ∀ᶠ a : ℝ in 𝓝[<] 1, 1 / 2 ≤ a ∧ a < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds
      ((lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)).mono fun a ha => le_of_lt ha)).and
        self_mem_nhdsWithin
  have hcont {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a < 1) :
      Continuous fun q => abelDensity ν a (s₀ + q) * H q := by
    have h1 : Continuous fun q : ℝ => s₀ + q := by fun_prop
    exact ((continuous_abelDensity (by linarith) ha1 ν).comp h1).mul hH
  have hpc {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a < 1) :
      Continuous fun q => ((ν / (2 * Real.pi) * poissonHalf a (ν * q) : ℝ) : ℂ) := by
    have ha0 : 0 ≤ a := by linarith
    have h1 : Continuous fun q : ℝ => ν * q := by fun_prop
    have c3 : Continuous (poissonHalf a) :=
      (continuous_const.add (continuous_sums ha0 ha1).1).congr fun x =>
        (poissonHalf_eq ha0 ha1 x).symm
    exact Complex.continuous_ofReal.comp (continuous_const.mul (c3.comp h1))
  have hmean {f : ℝ → ℂ} (hf : Continuous f) : Continuous (evenMean f) :=
    (hf.add (hf.comp continuous_neg)).div_const 2
  have h1 : Tendsto (fun a => ∫ q in (-(Real.pi / ν))..(Real.pi / ν), poleIntegrand ν s₀ H a q)
      (𝓝[<] 1) (𝓝 (∫ q in (-(Real.pi / ν))..(Real.pi / ν), evenMean (fun q => Complex.I *
        ((angularKernel ν (s₀ + q) : ℂ) * H q)) q)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ν / (2 * Real.pi) * (14 * M / ν + 2 * ((1 / 2 + 4 / c + 2 / c) * B))) ?_ ?_
        (by simp) ?_
    · filter_upwards [hev] with a ha
      exact ((hmean (hcont ha.1 ha.2)).sub
        ((hpc ha.1 ha.2).mul continuous_const)).aestronglyMeasurable
    · filter_upwards [hev] with a ha
      exact ae_of_all _ fun q hq =>
        norm_poleIntegrand_le hν hn hc hB hM hs hreg' ha.1 ha.2 (hin q hq)
    · have h0 : ∀ᵐ q : ℝ, q ≠ 0 := by
        simp [ae_iff]
      filter_upwards [h0] with q hq0 hq
      exact tendsto_poleIntegrand hν hs hreg (hin q hq) hq0
  have h2 : ∫ q, evenMean (fun q => Complex.I * ((angularKernel ν (s₀ + q) : ℂ) * H q)) q =
      ∫ q in (-(Real.pi / ν))..(Real.pi / ν), evenMean (fun q => Complex.I *
        ((angularKernel ν (s₀ + q) : ℂ) * H q)) q := by
    refine integral_eq_interval (by linarith) fun q hq => ?_
    have h3 := hout q hq
    rw [evenMean, hs q h3, hs (-q) (by rwa [abs_neg])]
    simp
  rw [h2]
  refine (h1.const_add (1 / 2 * H 0)).congr' ?_
  filter_upwards [hev] with a ha
  have h3 : ∫ q, abelDensity ν a (s₀ + q) * H q =
      ∫ q in (-(Real.pi / ν))..(Real.pi / ν), abelDensity ν a (s₀ + q) * H q :=
    integral_eq_interval (by linarith) fun q hq => by rw [hs q (hout q hq), mul_zero]
  have h4 := integral_poissonHalf (by linarith [ha.1] : 0 < a) ha.2 hν
  have h5 : ∫ q in (-(Real.pi / ν))..(Real.pi / ν),
      ((ν / (2 * Real.pi) * poissonHalf a (ν * q) : ℝ) : ℂ) * H 0 = 1 / 2 * H 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, h4]
    norm_num
  have i2 : Continuous fun q => ((ν / (2 * Real.pi) * poissonHalf a (ν * q) : ℝ) : ℂ) * H 0 :=
    (hpc ha.1 ha.2).mul continuous_const
  simp only [poleIntegrand]
  rw [intervalIntegral.integral_sub ((hmean (hcont ha.1 ha.2)).intervalIntegrable _ _)
    (i2.intervalIntegrable _ _), h5,
    integral_evenMean (hcont ha.1 ha.2), h3]
  ring

end HearingTetrahedra.Wave.WedgeFrontPole
