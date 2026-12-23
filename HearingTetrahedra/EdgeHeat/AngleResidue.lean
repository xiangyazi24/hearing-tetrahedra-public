import HearingTetrahedra.EdgeHeat.AnglePole
import HearingTetrahedra.EdgeHeat.HigherSlope
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Second slopes of the cleared angular poles

The angle-contour calculation evaluates the second derivative slope of the cleared
angular numerator at each real interior pole. This module computes the value in terms
of the angle heat function and its first two iterated derivatives, on the right and
on the reflected left base point.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

open Complex MeasureTheory Real
open scoped Topology

/-- A complex differentiable function has a complex differentiable derivative slope. -/
theorem differentiable_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) := by
  have h : DifferentiableOn ℂ (dslope f a) Set.univ :=
    differentiableOn_dslope_of_isOpen isOpen_univ (Set.mem_univ a) hf.differentiableOn
  intro z
  exact differentiableWithinAt_univ.mp (h z (Set.mem_univ z))

/-- The second slope equals half the second iterated derivative on a closed ball of
holomorphy. -/
theorem secondSlope_eq_half_iteratedDeriv_two_of_differentiableOn
    {f : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall a R)) :
    secondSlope f a = iteratedDeriv 2 f a / 2 := by
  have hclosed_nhds : Metric.closedBall a R ∈ 𝓝 a :=
    Filter.mem_of_superset (Metric.ball_mem_nhds a hR) Metric.ball_subset_closedBall
  have hds_cont : ContinuousOn (dslope f a) (Metric.closedBall a R) :=
    (continuousOn_dslope hclosed_nhds).mpr
      ⟨hf.continuousOn, hf.differentiableAt hclosed_nhds⟩
  have hds_diff : ∀ z ∈ Metric.ball a R \ (∅ : Set ℂ), DifferentiableAt ℂ (dslope f a) z := by
    intro z hz
    have hzball : z ∈ Metric.ball a R := hz.1
    have hds_on_ball : DifferentiableOn ℂ (dslope f a) (Metric.ball a R) :=
      differentiableOn_dslope_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hR)
        (hf.mono Metric.ball_subset_closedBall)
    exact hds_on_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hzball)
  have h1 := Complex.differentiable_on_off_countable_deriv_eq_smul_circleIntegral
    (R := R) (c := a) (f := dslope f a) (s := (∅ : Set ℂ)) hR
    Set.countable_empty hds_cont hds_diff
  have h2 := Complex.circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
    (R := R) (c := a) (f := f) hR 2 Set.countable_empty hf.continuousOn
    (fun z hz => hf.differentiableAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz.1) Metric.ball_subset_closedBall))
  have hne : ∀ z ∈ Metric.sphere a R, z ≠ a := fun z hz =>
    Metric.sphere_disjoint_ball.ne_of_mem hz (Metric.mem_ball_self hR)
  have heq : (∮ z in C(a, R), (1 / (z - a) ^ 2) • dslope f a z) =
      ∮ z in C(a, R), (1 / (z - a) ^ 3) • (f z - f a) := by
    apply circleIntegral.integral_congr hR.le
    intro z hz
    dsimp only
    rw [dslope_of_ne _ (hne z hz), slope, vsub_eq_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    congr 1
    rw [one_div, one_div, ← mul_inv, ← pow_succ]
  have hsub : (∮ z in C(a, R), (1 / (z - a) ^ 3) • (f z - f a)) =
      ∮ z in C(a, R), (1 / (z - a) ^ 3) • f z := by
    have hpow3 : ContinuousOn (fun z : ℂ => 1 / (z - a) ^ 3) (Metric.sphere a R) :=
      ContinuousOn.div continuousOn_const ((continuousOn_id.sub continuousOn_const).pow 3)
        (fun z hz => pow_ne_zero 3 (sub_ne_zero.mpr (hne z hz)))
    have hF : CircleIntegrable (fun z : ℂ => (1 / (z - a) ^ 3) • f z) a R :=
      (hpow3.smul (hf.continuousOn.mono Metric.sphere_subset_closedBall)).circleIntegrable hR.le
    have hFA : CircleIntegrable (fun z : ℂ => (1 / (z - a) ^ 3) • f a) a R :=
      (hpow3.smul continuousOn_const).circleIntegrable hR.le
    have hcongr : (∮ z in C(a, R), (1 / (z - a) ^ 3) • (f z - f a)) =
        ∮ z in C(a, R), ((1 / (z - a) ^ 3) • f z - (1 / (z - a) ^ 3) • f a) :=
      circleIntegral.integral_congr hR.le (fun z _ => smul_sub _ _ _)
    have hA : (∮ z in C(a, R), (1 / (z - a) ^ 3) • f a) = 0 := by
      have hpow : (∮ z in C(a, R), (1 / (z - a) ^ 3) • f a) =
          ∮ z in C(a, R), f a * (z - a) ^ (-3 : ℤ) := by
        apply circleIntegral.integral_congr hR.le
        intro z _
        change 1 / (z - a) ^ 3 * f a = f a * (z - a) ^ (-3 : ℤ)
        rw [zpow_neg, zpow_ofNat, one_div, mul_comm]
      rw [hpow, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_zpow_of_ne (by decide : (-3 : ℤ) ≠ -1) a a R, mul_zero]
    rw [hcongr, circleIntegral.integral_sub hF hFA, hA, sub_zero]
  rw [heq, hsub, h2] at h1
  simp only [smul_eq_mul] at h1
  norm_num [Nat.factorial] at h1
  field_simp [Complex.two_pi_I_ne_zero] at h1
  rw [secondSlope, dslope_same]
  linear_combination -h1 / 2

/-- The second iterated derivative of a product of two complex functions. -/
lemma iteratedDeriv_two_mul {f g : ℂ → ℂ} {a : ℂ}
    (hf : ContDiffAt ℂ 2 f a) (hg : ContDiffAt ℂ 2 g a) :
    iteratedDeriv 2 (f * g) a =
      f a * iteratedDeriv 2 g a + 2 * deriv f a * deriv g a +
        iteratedDeriv 2 f a * g a := by
  rw [iteratedDeriv_mul (n := 2) (x := a) hf hg]
  simp [Finset.sum_range_succ]

/-- The second iterated derivative of the complex reciprocal at a nonzero point. -/
lemma iteratedDeriv_two_inv {x : ℂ} (hx : x ≠ 0) :
    iteratedDeriv 2 (fun y : ℂ => y⁻¹) x = 2 * x⁻¹ ^ 3 := by
  have h1 : HasDerivAt (fun y : ℂ => y ^ 2) ((2 : ℂ) * x ^ (2 - 1)) x :=
    hasDerivAt_pow 2 x
  have hval : -((2 : ℂ) * x ^ (2 - 1)) / (x ^ 2) ^ 2 =
      -(2 * x) / (x ^ 2) ^ 2 := by
    rw [show (2 - 1 : ℕ) = 1 by norm_num, pow_one]
  have hpow : HasDerivAt (fun y : ℂ => (y ^ 2)⁻¹) (-(2 * x) / (x ^ 2) ^ 2) x := by
    have h2 := h1.inv (pow_ne_zero 2 hx)
    rwa [hval] at h2
  have hneg : HasDerivAt (fun y : ℂ => -((y ^ 2)⁻¹)) (-(-(2 * x) / (x ^ 2) ^ 2)) x :=
    hpow.neg
  have hderiv : deriv (fun y : ℂ => -((y ^ 2)⁻¹)) x = 2 * x⁻¹ ^ 3 := by
    rw [hneg.deriv]
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
    field_simp [hx, hx2, hx3]
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_inv', hderiv]

/-- The second iterated derivative of a reciprocal composite. -/
lemma iteratedDeriv_two_comp_inv {B : ℂ → ℂ} {a : ℂ}
    (hB : ContDiffAt ℂ 2 B a) (hBa : B a ≠ 0) :
    iteratedDeriv 2 (fun z : ℂ => (B z)⁻¹) a =
      2 * (B a)⁻¹ ^ 3 * (deriv B a) ^ 2 -
        (B a ^ 2)⁻¹ * iteratedDeriv 2 B a := by
  have hI : ContDiffAt ℂ 2 (fun y : ℂ => y⁻¹) (B a) :=
    contDiffAt_inv (𝕜 := ℂ) hBa
  change iteratedDeriv 2 ((fun y : ℂ => y⁻¹) ∘ B) a =
    2 * (B a)⁻¹ ^ 3 * (deriv B a) ^ 2 -
      (B a ^ 2)⁻¹ * iteratedDeriv 2 B a
  rw [iteratedDeriv_comp_two (g := fun y : ℂ => y⁻¹) (f := B) (x := a) hI hB,
    iteratedDeriv_two_inv hBa, deriv_inv]
  ring

/-- The second iterated derivative of a quotient at a point where the denominator
is nonzero. -/
lemma iteratedDeriv_two_div {N B : ℂ → ℂ} {a : ℂ}
    (hN : ContDiffAt ℂ 2 N a) (hB : ContDiffAt ℂ 2 B a) (hBa : B a ≠ 0) :
    iteratedDeriv 2 (fun z : ℂ => N z / B z) a =
      iteratedDeriv 2 N a / B a
        - 2 * deriv N a * deriv B a / (B a) ^ 2
        + N a * (2 * (deriv B a) ^ 2 / (B a) ^ 3
            - iteratedDeriv 2 B a / (B a) ^ 2) := by
  have hInv : ContDiffAt ℂ 2 (fun z : ℂ => (B z)⁻¹) a := hB.inv hBa
  have hprod := iteratedDeriv_two_mul (f := N)
    (g := fun z : ℂ => (B z)⁻¹) (a := a) hN hInv
  have hdiv : (fun z : ℂ => N z / B z) = N * (fun z : ℂ => (B z)⁻¹) := by
    funext z
    simp [Pi.mul_apply, div_eq_mul_inv]
  rw [hdiv, hprod]
  rw [iteratedDeriv_two_comp_inv hB hBa,
    deriv_fun_inv'' (hB.differentiableAt two_ne_zero) hBa]
  field_simp [hBa]
  ring

/-- The derivative of a cube at a complex differentiable point. -/
lemma deriv_cube_comp {f : ℂ → ℂ} {a : ℂ} (hf : DifferentiableAt ℂ f a) :
    deriv (fun z : ℂ => (f z) ^ 3) a = 3 * (f a) ^ 2 * deriv f a := by
  change deriv ((fun y : ℂ => y ^ 3) ∘ f) a = 3 * (f a) ^ 2 * deriv f a
  rw [deriv_comp (h₂ := fun y : ℂ => y ^ 3) (h := f) (x := a)
    (differentiableAt_pow 3) hf]
  have hcube : deriv (fun y : ℂ => y ^ 3) (f a) = 3 * (f a) ^ 2 := by
    rw [deriv_pow_field 3]
    norm_num
  rw [hcube]

/-- The second iterated derivative of a cube at a complex differentiable point. -/
lemma iteratedDeriv_two_cube_comp {D : ℂ → ℂ} {a : ℂ}
    (hD : ContDiffAt ℂ 2 D a) :
    iteratedDeriv 2 (fun θ : ℂ => (D θ) ^ 3) a =
      3 * (D a) ^ 2 * iteratedDeriv 2 D a +
        6 * D a * (deriv D a) ^ 2 := by
  have hCube : ContDiffAt ℂ 2 (fun y : ℂ => y ^ 3) (D a) := by
    simpa using (contDiff_id (𝕜 := ℂ) (n := 2)).contDiffAt.pow 3
  change iteratedDeriv 2 ((fun y : ℂ => y ^ 3) ∘ D) a =
    3 * (D a) ^ 2 * iteratedDeriv 2 D a +
      6 * D a * (deriv D a) ^ 2
  rw [iteratedDeriv_comp_two (g := fun y : ℂ => y ^ 3) (f := D) (x := a) hCube hD]
  have hdcube : deriv (fun y : ℂ => y ^ 3) (D a) = 3 * (D a) ^ 2 := by
    rw [deriv_pow_field 3]
    norm_num
  have hidervcube : iteratedDeriv 2 (fun y : ℂ => y ^ 3) (D a) = 6 * D a := by
    rw [iteratedDeriv_pow (m := 3) (k := 2),
      show (3 - 2 : ℕ) = 1 by norm_num, pow_one]
    norm_num
  rw [hdcube, hidervcube]
  ring

/-- The first derivative of the cleared numerator at a complex point. -/
lemma deriv_angleNumerator (a : ℂ) :
    deriv (fun θ : ℂ => -angleHeat θ * Complex.sin θ) a =
      -(deriv angleHeat a * Complex.sin a + angleHeat a * Complex.cos a) := by
  have hneg : DifferentiableAt ℂ (fun θ : ℂ => -angleHeat θ) a :=
    differentiable_angleHeat.neg a
  have hsin : DifferentiableAt ℂ Complex.sin a := Complex.differentiable_sin a
  have hmul : deriv (fun θ : ℂ => -angleHeat θ * Complex.sin θ) a =
      deriv (fun θ : ℂ => -angleHeat θ) a * Complex.sin a +
        (-angleHeat a) * deriv Complex.sin a :=
    deriv_fun_mul (c := fun θ : ℂ => -angleHeat θ) (d := Complex.sin)
      (x := a) hneg hsin
  rw [hmul]
  have hnegderiv : deriv (fun θ : ℂ => -angleHeat θ) a = -deriv angleHeat a := by
    simp
  have hsin_deriv : deriv Complex.sin a = Complex.cos a := by
    simp
  rw [hnegderiv, hsin_deriv]
  ring

/-- The second iterated derivative of the cleared numerator at a complex point. -/
lemma iteratedDeriv_two_angleNumerator (a : ℂ) :
    iteratedDeriv 2 (fun θ : ℂ => -angleHeat θ * Complex.sin θ) a =
      -(iteratedDeriv 2 angleHeat a * Complex.sin a +
        2 * deriv angleHeat a * Complex.cos a -
        angleHeat a * Complex.sin a) := by
  have hH : ContDiffAt ℂ 2 (fun θ : ℂ => -angleHeat θ) a :=
    (differentiable_angleHeat.neg.contDiff (n := 2)).contDiffAt
  have hS : ContDiffAt ℂ 2 Complex.sin a :=
    (Complex.contDiff_sin (n := 2)).contDiffAt
  have hmul : iteratedDeriv 2 ((fun θ : ℂ => -angleHeat θ) * Complex.sin) a =
      (fun θ : ℂ => -angleHeat θ) a * iteratedDeriv 2 Complex.sin a +
        2 * deriv (fun θ : ℂ => -angleHeat θ) a * deriv Complex.sin a +
        iteratedDeriv 2 (fun θ : ℂ => -angleHeat θ) a * Complex.sin a :=
    iteratedDeriv_two_mul (f := fun θ : ℂ => -angleHeat θ) (g := Complex.sin)
      (a := a) hH hS
  have hfun : (fun θ : ℂ => -angleHeat θ * Complex.sin θ) =
      (fun θ : ℂ => -angleHeat θ) * Complex.sin := by
    funext θ
    rfl
  rw [hfun, hmul]
  have hsin2 : iteratedDeriv 2 Complex.sin a = -Complex.sin a := by
    have hfun_sin : iteratedDeriv 2 Complex.sin = -Complex.sin := by
      simpa using Complex.iteratedDeriv_even_sin 1
    exact congrFun hfun_sin a
  have hnegderiv : deriv (fun θ : ℂ => -angleHeat θ) a = -deriv angleHeat a := by
    simp
  have hsin_deriv : deriv Complex.sin a = Complex.cos a := by
    simp
  have hnegiter : iteratedDeriv 2 (fun θ : ℂ => -angleHeat θ) a =
      -iteratedDeriv 2 angleHeat a := by
    simp
  rw [hsin2, hnegderiv, hsin_deriv, hnegiter]
  dsimp only
  ring

/-- The derivative at the base of the cosine derivative slope. -/
theorem deriv_dslope_cos_at (a : ℂ) :
    deriv (dslope Complex.cos a) a = -Complex.cos a / 2 := by
  have hsec : secondSlope Complex.cos a = iteratedDeriv 2 Complex.cos a / 2 :=
    secondSlope_eq_half_iteratedDeriv_two Complex.differentiable_cos a
  have hcos2 : iteratedDeriv 2 Complex.cos a = -Complex.cos a := by
    have hfun : iteratedDeriv 2 Complex.cos = -Complex.cos := by
      simp
    exact congrFun hfun a
  have hds : deriv (dslope Complex.cos a) a = secondSlope Complex.cos a := by
    simp [secondSlope, dslope_same]
  rw [hds, hsec, hcos2]

/-- The second iterated derivative of the cosine derivative slope at its base. -/
theorem iteratedDeriv_two_dslope_cos_at (a : ℂ) :
    iteratedDeriv 2 (dslope Complex.cos a) a = Complex.sin a / 3 := by
  have hsecD : secondSlope (dslope Complex.cos a) a =
      iteratedDeriv 2 (dslope Complex.cos a) a / 2 :=
    secondSlope_eq_half_iteratedDeriv_two
      (differentiable_dslope Complex.differentiable_cos a) a
  have hcr : cubicRemainder Complex.cos a a = secondSlope (dslope Complex.cos a) a := rfl
  have h3cos : iteratedDeriv 3 Complex.cos a = Complex.sin a := by
    have hfun : iteratedDeriv 3 Complex.cos = Complex.sin := by
      simpa using Complex.iteratedDeriv_odd_cos 1
    exact congrFun hfun a
  have hhalf : iteratedDeriv 2 (dslope Complex.cos a) a / 2 = Complex.sin a / 6 := by
    rw [← hsecD, ← hcr]
    rw [cubicRemainder_self_eq_iteratedDeriv_three Complex.differentiable_cos a, h3cos]
  have htwo : iteratedDeriv 2 (dslope Complex.cos a) a =
      (Complex.sin a / 6) * 2 :=
    (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hhalf
  rw [htwo]
  ring

/-- Negating both the base and the argument negates a cosine derivative slope. -/
lemma dslope_cos_neg_neg (a z : ℂ) :
    dslope Complex.cos (-a) (-z) = -dslope Complex.cos a z := by
  by_cases hz : z = a
  · subst z
    simp [dslope_same]
  · rw [dslope_of_ne _ (neg_injective.ne hz), dslope_of_ne _ hz]
    simp only [slope, smul_eq_mul, vsub_eq_sub, Complex.cos_neg]
    rw [show -z - -a = -(z - a) by ring, inv_neg, neg_mul]

/-- The cleared numerator is invariant under reflection of its base and argument. -/
lemma anglePoleNumerator_neg (a z : ℂ) :
    anglePoleNumerator (-a) z = anglePoleNumerator a (-z) := by
  have h : dslope Complex.cos (-a) z = -dslope Complex.cos a (-z) := by
    rw [← dslope_cos_neg_neg, neg_neg]
  unfold anglePoleNumerator
  rw [angleHeat_neg, Complex.sin_neg, h, show (-dslope Complex.cos a (-z)) ^ 3 =
    -(dslope Complex.cos a (-z)) ^ 3 by ring, div_neg, mul_neg, neg_div]

/-- Reflecting a function in its argument preserves its second slope at the reflected
base. -/
lemma secondSlope_neg_comp (g : ℂ → ℂ) (a : ℂ) :
    secondSlope (fun z : ℂ => g (-z)) (-a) = secondSlope g a := by
  have hds : dslope (fun z : ℂ => g (-z)) (-a) =
      fun z : ℂ => -dslope g a (-z) := by
    funext z
    by_cases hz : z = -a
    · subst z
      rw [dslope_same, neg_neg, dslope_same, deriv_comp_neg, neg_neg]
    · have hz' : -z ≠ a := by
        intro h
        apply hz
        have := congrArg Neg.neg h
        simpa using this
      rw [dslope_of_ne _ hz, dslope_of_ne _ hz']
      simp only [slope, smul_eq_mul, vsub_eq_sub, neg_neg]
      rw [show (-z) - a = -(z - (-a)) by ring, inv_neg]
      ring
  have hderiv : deriv (fun z : ℂ => -dslope g a (-z)) (-a) =
      deriv (dslope g a) a := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg, neg_neg]
  unfold secondSlope
  rw [hds, dslope_same, hderiv, dslope_same]

/-- The second slope of the cleared angular numerator at a real interior angle. -/
theorem secondSlope_anglePoleNumerator {theta0 : ℝ}
    (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) :
    secondSlope (anglePoleNumerator (theta0 : ℂ)) (theta0 : ℂ) =
      ((Real.sin theta0 : ℂ) * iteratedDeriv 2 angleHeat (theta0 : ℂ) -
        (Real.cos theta0 : ℂ) * deriv angleHeat (theta0 : ℂ)) /
        (2 * (Real.sin theta0 : ℂ) ^ 3) := by
  have hsin_real : Real.sin theta0 ≠ 0 := (Real.sin_pos_of_mem_Ioo htheta0).ne'
  have hsin_complex : Complex.sin (theta0 : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin theta0]
    exact Complex.ofReal_ne_zero.mpr hsin_real
  have hDdiff : Differentiable ℂ (dslope Complex.cos (theta0 : ℂ)) :=
    differentiable_dslope Complex.differentiable_cos (theta0 : ℂ)
  have hDc : ContDiffAt ℂ 2 (dslope Complex.cos (theta0 : ℂ)) (theta0 : ℂ) :=
    (hDdiff.contDiff (n := 2)).contDiffAt
  have hDval : dslope Complex.cos (theta0 : ℂ) (theta0 : ℂ) =
      -Complex.sin (theta0 : ℂ) := by
    simp [dslope_same, Complex.deriv_cos]
  have hDa : dslope Complex.cos (theta0 : ℂ) (theta0 : ℂ) ≠ 0 := by
    rw [hDval, neg_ne_zero]
    exact hsin_complex
  have hHc : ContDiffAt ℂ 2 angleHeat (theta0 : ℂ) :=
    (differentiable_angleHeat.contDiff (n := 2)).contDiffAt
  have hSc : ContDiffAt ℂ 2 Complex.sin (theta0 : ℂ) :=
    (Complex.contDiff_sin (n := 2)).contDiffAt
  have hNc : ContDiffAt ℂ 2 (fun θ : ℂ => -angleHeat θ * Complex.sin θ)
      (theta0 : ℂ) :=
    hHc.neg.mul hSc
  have hBc : ContDiffAt ℂ 2
      (fun θ : ℂ => (dslope Complex.cos (theta0 : ℂ) θ) ^ 3) (theta0 : ℂ) :=
    hDc.pow 3
  have hBa : (dslope Complex.cos (theta0 : ℂ) (theta0 : ℂ)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 hDa
  have hQ : anglePoleNumerator (theta0 : ℂ) =
      fun θ : ℂ => -angleHeat θ * Complex.sin θ /
        ((dslope Complex.cos (theta0 : ℂ) θ) ^ 3) := by
    rfl
  have hDeventually : ∀ᶠ z in 𝓝 (theta0 : ℂ),
      dslope Complex.cos (theta0 : ℂ) z ≠ 0 :=
    (hDdiff (theta0 : ℂ)).continuousAt.eventually_ne hDa
  obtain ⟨ε, hε, hεD⟩ := Metric.eventually_nhds_iff.mp hDeventually
  have hDclosed : ∀ z ∈ Metric.closedBall (theta0 : ℂ) (ε / 2),
      dslope Complex.cos (theta0 : ℂ) z ≠ 0 := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    exact hεD (y := z) (by linarith)
  have hQdiff : DifferentiableOn ℂ
      (fun θ : ℂ => -angleHeat θ * Complex.sin θ /
        ((dslope Complex.cos (theta0 : ℂ) θ) ^ 3))
      (Metric.closedBall (theta0 : ℂ) (ε / 2)) := by
    have hnum : DifferentiableOn ℂ (fun θ : ℂ => -angleHeat θ * Complex.sin θ)
        (Metric.closedBall (theta0 : ℂ) (ε / 2)) :=
      (differentiable_angleHeat.neg.mul Complex.differentiable_sin).differentiableOn
    have hden : DifferentiableOn ℂ
        (fun θ : ℂ => (dslope Complex.cos (theta0 : ℂ) θ) ^ 3)
        (Metric.closedBall (theta0 : ℂ) (ε / 2)) :=
      hDdiff.differentiableOn.pow 3
    exact hnum.div hden (fun z hz => pow_ne_zero 3 (hDclosed z hz))
  have hQdiff' : DifferentiableOn ℂ (anglePoleNumerator (theta0 : ℂ))
      (Metric.closedBall (theta0 : ℂ) (ε / 2)) := by
    rwa [hQ]
  have hiterQ : iteratedDeriv 2 (anglePoleNumerator (theta0 : ℂ)) (theta0 : ℂ) =
      (Complex.sin (theta0 : ℂ) * iteratedDeriv 2 angleHeat (theta0 : ℂ) -
        Complex.cos (theta0 : ℂ) * deriv angleHeat (theta0 : ℂ)) /
        Complex.sin (theta0 : ℂ) ^ 3 := by
    rw [hQ]
    rw [iteratedDeriv_two_div
      (N := fun θ : ℂ => -angleHeat θ * Complex.sin θ)
      (B := fun θ : ℂ => (dslope Complex.cos (theta0 : ℂ) θ) ^ 3)
      (a := (theta0 : ℂ)) hNc hBc hBa]
    rw [deriv_cube_comp (f := fun θ : ℂ => dslope Complex.cos (theta0 : ℂ) θ)
        (a := (theta0 : ℂ)) (hDdiff (theta0 : ℂ)),
      iteratedDeriv_two_cube_comp (D := fun θ : ℂ => dslope Complex.cos (theta0 : ℂ) θ)
        (a := (theta0 : ℂ)) hDc,
      deriv_angleNumerator (theta0 : ℂ),
      iteratedDeriv_two_angleNumerator (theta0 : ℂ),
      deriv_dslope_cos_at (theta0 : ℂ),
      iteratedDeriv_two_dslope_cos_at (theta0 : ℂ),
      hDval]
    field_simp [hsin_complex]
    ring
  have hsecond : secondSlope (anglePoleNumerator (theta0 : ℂ)) (theta0 : ℂ) =
      iteratedDeriv 2 (anglePoleNumerator (theta0 : ℂ)) (theta0 : ℂ) / 2 :=
    secondSlope_eq_half_iteratedDeriv_two_of_differentiableOn (half_pos hε) hQdiff'
  rw [hsecond, hiterQ, Complex.ofReal_sin theta0, Complex.ofReal_cos theta0]
  field_simp [hsin_complex]

/-- The second slope of the cleared angular numerator at the reflected left base
point. -/
theorem secondSlope_anglePoleNumerator_neg {theta0 : ℝ}
    (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) :
    secondSlope (anglePoleNumerator (-(theta0 : ℂ))) (-(theta0 : ℂ)) =
      ((Real.sin theta0 : ℂ) * iteratedDeriv 2 angleHeat (theta0 : ℂ) -
        (Real.cos theta0 : ℂ) * deriv angleHeat (theta0 : ℂ)) /
        (2 * (Real.sin theta0 : ℂ) ^ 3) := by
  have hreflect : secondSlope (anglePoleNumerator (-(theta0 : ℂ))) (-(theta0 : ℂ)) =
      secondSlope (anglePoleNumerator (theta0 : ℂ)) (theta0 : ℂ) := by
    have hfun : anglePoleNumerator (-(theta0 : ℂ)) =
        fun z : ℂ => anglePoleNumerator (theta0 : ℂ) (-z) := by
      funext z
      exact anglePoleNumerator_neg (theta0 : ℂ) z
    rw [hfun]
    exact secondSlope_neg_comp (anglePoleNumerator (theta0 : ℂ)) (theta0 : ℂ)
  rw [hreflect]
  exact secondSlope_anglePoleNumerator htheta0

end HearingTetrahedra.EdgeHeat
