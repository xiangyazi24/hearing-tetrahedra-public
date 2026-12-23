import HearingTetrahedra.EdgeHeat.Pole

/-!
# Higher derivative slopes

The cubic remainder at its center is governed by the Cauchy integral formula for
third derivatives.  Differentiating the second derivative slope twice away from
the center and comparing its first-order circle integral with the third-order
circle integral of `f` isolates the factor `3!` in the cubic coefficient.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

open Complex Real

/-- At its center, the cubic remainder is one sixth of the third iterated
derivative. -/
theorem cubicRemainder_self_eq_iteratedDeriv_three {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (a : ℂ) :
    cubicRemainder f a a = iteratedDeriv 3 f a / 6 := by
  have hds1 : DifferentiableOn ℂ (dslope f a) Set.univ :=
    (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ a))).mpr
      hf.differentiableOn
  have hds2 : DifferentiableOn ℂ (dslope (dslope f a) a) Set.univ :=
    (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ a))).mpr hds1
  have hSphereNe : ∀ z ∈ Metric.sphere a 1, z - a ≠ 0 := by
    intro z hz
    exact sub_ne_zero.mpr
      (Metric.sphere_disjoint_ball.ne_of_mem hz (Metric.mem_ball_self (by norm_num)))
  have hpow4 : ContinuousOn (fun z : ℂ => 1 / (z - a) ^ 4)
      (Metric.sphere a 1) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (continuousOn_id.sub continuousOn_const).pow 4
    · intro z hz
      exact pow_ne_zero 4 (hSphereNe z hz)
  have h1 := Complex.differentiable_on_off_countable_deriv_eq_smul_circleIntegral
    (R := 1) (c := a) (f := dslope (dslope f a) a) (s := (∅ : Set ℂ)) (by norm_num)
    Set.countable_empty (hds2.continuousOn.mono (Set.subset_univ _))
    (fun z _ => hds2.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z)))
  have h2 := Complex.circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
    (R := 1) (c := a) (f := f) (s := (∅ : Set ℂ)) (by norm_num) 3 Set.countable_empty
    (hf.continuous.continuousOn.mono (Set.subset_univ _))
    (fun z _ => hf z)
  have heq : (∮ z in C(a, 1),
        (1 / (z - a) ^ 2) • dslope (dslope f a) a z) =
      ∮ z in C(a, 1),
        (1 / (z - a) ^ 4) • (f z - f a - (z - a) * dslope f a a) := by
    apply circleIntegral.integral_congr (by norm_num)
    intro z hz
    have hz_sub : z - a ≠ 0 := hSphereNe z hz
    have hz_ne : z ≠ a := sub_ne_zero.mp hz_sub
    dsimp only
    rw [dslope_of_ne (dslope f a) hz_ne, slope, dslope_of_ne f hz_ne]
    simp only [slope, smul_eq_mul, vsub_eq_sub]
    field_simp [hz_sub]
  have hsub : (∮ z in C(a, 1),
        (1 / (z - a) ^ 4) • (f z - f a - (z - a) * dslope f a a)) =
      ∮ z in C(a, 1), (1 / (z - a) ^ 4) • f z := by
    have hcongr : (∮ z in C(a, 1),
          (1 / (z - a) ^ 4) • (f z - f a - (z - a) * dslope f a a)) =
        ∮ z in C(a, 1),
          ((1 / (z - a) ^ 4) • f z -
            ((1 / (z - a) ^ 4) • f a +
              (1 / (z - a) ^ 4) • ((z - a) * dslope f a a))) := by
      apply circleIntegral.integral_congr (by norm_num)
      intro z _
      dsimp only
      generalize (1 / (z - a) ^ 4) = w
      simp only [smul_eq_mul]
      ring
    have hF : CircleIntegrable (fun z : ℂ => (1 / (z - a) ^ 4) • f z) a 1 := by
      refine (hpow4.smul ?_).circleIntegrable (by norm_num)
      exact hf.continuous.continuousOn.mono (Set.subset_univ _)
    have hFA : CircleIntegrable (fun z : ℂ => (1 / (z - a) ^ 4) • f a) a 1 := by
      refine (hpow4.smul ?_).circleIntegrable (by norm_num)
      exact continuousOn_const
    have hFB : CircleIntegrable
        (fun z : ℂ => (1 / (z - a) ^ 4) • ((z - a) * dslope f a a)) a 1 := by
      refine (hpow4.smul ?_).circleIntegrable (by norm_num)
      exact (continuousOn_id.sub continuousOn_const).mul continuousOn_const
    have hA : (∮ z in C(a, 1), (1 / (z - a) ^ 4) • f a) = 0 := by
      have hpow : (∮ z in C(a, 1), (1 / (z - a) ^ 4) • f a) =
          ∮ z in C(a, 1), f a * (z - a) ^ (-4 : ℤ) := by
        apply circleIntegral.integral_congr (by norm_num)
        intro z _
        change 1 / (z - a) ^ 4 * f a = f a * (z - a) ^ (-4 : ℤ)
        rw [zpow_neg, zpow_ofNat, one_div, mul_comm]
      rw [hpow, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_zpow_of_ne (by decide : (-4 : ℤ) ≠ -1) a a 1]
      simp
    have hB : (∮ z in C(a, 1),
          (1 / (z - a) ^ 4) • ((z - a) * dslope f a a)) = 0 := by
      have hpow : (∮ z in C(a, 1),
            (1 / (z - a) ^ 4) • ((z - a) * dslope f a a)) =
          ∮ z in C(a, 1), dslope f a a * (z - a) ^ (-3 : ℤ) := by
        apply circleIntegral.integral_congr (by norm_num)
        intro z hz
        have hz_sub : z - a ≠ 0 := hSphereNe z hz
        change 1 / (z - a) ^ 4 * ((z - a) * dslope f a a) =
          dslope f a a * (z - a) ^ (-3 : ℤ)
        rw [zpow_neg, zpow_ofNat]
        field_simp [hz_sub]
      rw [hpow, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_zpow_of_ne (by decide : (-3 : ℤ) ≠ -1) a a 1]
      simp
    have hFAB : CircleIntegrable (fun z : ℂ => (1 / (z - a) ^ 4) • f a +
        (1 / (z - a) ^ 4) • ((z - a) * dslope f a a)) a 1 := hFA.add hFB
    rw [hcongr, circleIntegral.integral_sub hF hFAB,
      circleIntegral.integral_add hFA hFB, hA, hB]
    simp
  have hcubic : deriv (dslope (dslope f a) a) a = cubicRemainder f a a :=
    (dslope_same (dslope (dslope f a) a) a).symm
  rw [heq, hsub, h2, hcubic] at h1
  have hfact : (Nat.factorial 3 : ℂ) = 6 := by
    norm_num [Nat.factorial]
  rw [hfact] at h1
  simp only [smul_eq_mul] at h1
  have hleft : ((2 * π * I) / 6) * iteratedDeriv 3 f a =
      (2 * π * I) * (iteratedDeriv 3 f a / 6) := by
    ring
  have hmain : (2 * π * I) * cubicRemainder f a a =
      (2 * π * I) * (iteratedDeriv 3 f a / 6) := by
    rw [← h1]
    exact hleft
  exact mul_left_cancel₀ Complex.two_pi_I_ne_zero hmain

end HearingTetrahedra.EdgeHeat
