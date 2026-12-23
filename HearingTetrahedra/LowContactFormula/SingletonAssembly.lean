import HearingTetrahedra.LowContactFormula.SingletonLimit

/-!
# Coefficients for a singleton diameter

The coefficients of the normalized moment are the Taylor coefficients of the circle mean of the
symmetric density of the three labels opposite the singleton.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open TetraGram CumulativeOrders ContactTypes LowContact LowContactGerm BridgeLaw BridgeGerm
  GermFormula.BlockAmplitude

variable {a : Fin 4 → Point} {e : Fin 2 → Point} {α : Fin 3 → ℝ}

/-- The point of the plane at given polar coordinates. -/
private def polarPoint (w θ : ℝ) : ℝ × ℝ := (w * Real.cos θ, w * Real.sin θ)

/-- A half turn changes the sign of the point. -/
private theorem polarPoint_add_pi (w θ : ℝ) : polarPoint w (θ + Real.pi) = -polarPoint w θ := by
  simp only [polarPoint, Real.cos_add_pi, Real.sin_add_pi, mul_neg, Prod.neg_mk]

/-- **The circle mean of the symmetric density.** -/
theorem densityMean_symmetric (F : TripleFrame a e α) (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) (κ : ℝ) {w : ℝ}
    (h : ∀ θ, Between a α (w * Real.cos θ, w * Real.sin θ)) :
    densityMean (symmetricDensity a e κ) w = 2 * κ * ((2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, planeDensity a e (w * Real.cos θ, w * Real.sin θ)) := by
  let f : ℝ → ℝ := fun θ => planeDensity a e (polarPoint w θ)
  have hf : Continuous f := by
    have h1 (θ : ℝ) : f θ = (planeExtension a e
        (((polarPoint w θ).1 : ℂ), ((polarPoint w θ).2 : ℂ))).re := by
      have h2 := (planeExtension_analytic F ha ha0 hm (h θ)).2
      change planeDensity a e (polarPoint w θ) = _
      rw [show planeExtension a e (((polarPoint w θ).1 : ℂ), ((polarPoint w θ).2 : ℂ)) =
        (planeDensity a e (polarPoint w θ) : ℂ) from h2, Complex.ofReal_re]
    rw [funext h1]
    refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun θ => ?_)
    have h3 : Continuous fun θ : ℝ => (((polarPoint w θ).1 : ℂ), ((polarPoint w θ).2 : ℂ)) := by
      simp only [polarPoint]
      fun_prop
    exact ContinuousAt.comp (f := fun θ : ℝ => (((polarPoint w θ).1 : ℂ),
      ((polarPoint w θ).2 : ℂ))) (planeExtension_analytic F ha ha0 hm (h θ)).1.continuousAt
        h3.continuousAt
  have hper : Function.Periodic f (2 * Real.pi) := fun θ => by
    simp only [f, polarPoint]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hval (θ : ℝ) : (symmetricDensity a e κ (w * Real.cos θ, w * Real.sin θ)).re =
      κ * (f θ + f (θ + Real.pi)) := by
    have h1 := (symmetricDensity_analytic F ha ha0 hm κ (h θ)).2
    beta_reduce at h1
    rw [Complex.ofReal_mul, Complex.ofReal_mul] at h1
    rw [h1, Complex.ofReal_re]
    simp only [f]
    rw [polarPoint_add_pi]
    rfl
  have hshift : ∫ θ in (0 : ℝ)..2 * Real.pi, f (θ + Real.pi) = ∫ θ in (0 : ℝ)..2 * Real.pi, f θ :=
      by
    rw [intervalIntegral.integral_comp_add_right f Real.pi]
    have h1 := hper.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at h1
    rw [zero_add, add_comm (2 * Real.pi) Real.pi, h1]
  rw [densityMean]
  simp only [hval]
  have hf2 : IntervalIntegrable (fun θ => f (θ + Real.pi)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf.comp (continuous_add_const Real.pi)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) hf2, hshift]
  change _ = 2 * κ * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f θ)
  ring

/-- **The circle mean is analytic at the origin.** -/
theorem densityMean_analytic (F : TripleFrame a e α) (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) (hd : ∀ i, 0 < tripleWall a i) (κ : ℝ) :
    AnalyticAt ℝ (densityMean (symmetricDensity a e κ)) 0 := by
  set H := symmetricDensity a e κ
  have h0 := (symmetricDensity_analytic F ha ha0 hm κ (z := (0, 0)) fun i => by
    simpa using hd i).1
  have htame (θ₀ : ℝ) : ∃ T, Tame T ((0 : ℝ) : ℂ) θ₀ ∧ ∀ᶠ p in 𝓝 (0 : ℝ) ×ˢ 𝓝 θ₀,
      H ((p.1 : ℂ) * Real.cos p.2, (p.1 : ℂ) * Real.sin p.2) = T p.1 p.2 := by
    refine ⟨_, tame_comp (g := H) (Φ := fun w θ => (w * Real.cos θ, w * Real.sin θ)) ?_
      (by fun_prop) fun θ => by fun_prop, Eventually.of_forall fun _ => rfl⟩
    rw [Complex.ofReal_zero, zero_mul, zero_mul]
    simpa using h0
  obtain ⟨A, hA, eA⟩ := good_of_tame (l := 𝓝 (0 : ℝ))
    (F := fun w θ => H ((w : ℂ) * Real.cos θ, (w : ℂ) * Real.sin θ)) le_rfl Real.two_pi_pos.le
    fun θ₀ _ => htame θ₀
  have h1 : AnalyticAt ℝ (fun w : ℝ => (2 * Real.pi)⁻¹ * (A w).re) 0 :=
    analyticAt_const.mul hA.re_ofReal
  refine h1.congr ?_
  filter_upwards [eA] with w hw
  unfold densityMean
  have h2 := Complex.reCLM.intervalIntegral_comp_comm hw.1
  simp only [Complex.reCLM_apply] at h2
  rw [h2, hw.2]

/-- **Coefficients for a singleton diameter.** -/
theorem single_coefficients (F : TripleFrame a e α) (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) (hE : ∀ i, tripleExcess a i < 0) {κ : ℝ}
    (hκ : 0 < κ) {c : ℕ → ℝ}
    (hc : ∀ J, ExpandsThrough (normalizedMoment a (‖a 0‖ / 2)) c J) :
    MeanGerm (‖a 0‖ / 2) c (densityMean (symmetricDensity a e κ)) := by
  have hL : 0 < ‖a 0‖ := norm_pos_iff.mpr (ha0 0)
  have hd (i : Fin 3) : 0 < tripleWall a i :=
    div_pos (neg_pos.mpr (hE i)) (Real.sqrt_pos.mpr (hm i))
  have hM := densityMean_analytic F ha ha0 hm hd κ
  set M := densityMean (symmetricDensity a e κ) with hMdef
  obtain ⟨δ, E, C, γ, hδ, hmar, hC, hγ, hmeas, hEb, hlim⟩ :=
    exists_single_limit ha ha0 hE F.orthonormal F.perp
  set C₀ := ‖a 0‖ ^ 2 / (2 * κ) with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  set R := ‖a 0‖ / 2 with hR
  have hR0 : 0 < R := half_pos hL
  set κ₀ := √Real.pi / |‖a 0‖| with hκ₀
  have hκ₀0 : 0 < κ₀ := by
    have := Real.sqrt_pos.mpr Real.pi_pos
    rw [hκ₀, abs_of_pos hL]
    positivity
  have hcircle (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ δ) : (2 * Real.pi)⁻¹ *
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, planeAmplitude a e δ (circlePoint s θ) =
        C₀ * M (s / R) := by
    have hshift (θ : ℝ) : frameShift e (unitShift a (s / R * Real.cos θ, s / R * Real.sin θ)) =
        lift e (circlePoint s θ) := by
      rw [lift_eq_frameShift]
      congr 1
      refine Prod.ext ?_ ?_
      · change R * (s / R * Real.cos θ) = s * Real.cos θ
        field_simp
      · change R * (s / R * Real.sin θ) = s * Real.sin θ
        field_simp
    have hbet (θ : ℝ) : Between a α (s / R * Real.cos θ, s / R * Real.sin θ) := fun i => by
      have hs' := Real.sqrt_pos.mpr (hm i)
      have h1 := F.inner_shift (s / R * Real.cos θ, s / R * Real.sin θ) i
      rw [hshift] at h1
      have h2 : |⟪lift e (circlePoint s θ), triple a i⟫| ≤ δ * ‖triple a i‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_lift F.orthonormal _).trans_le ((norm_circlePoint hs0 θ).trans_le hs))
            (norm_nonneg _))
      rw [tripleWall, lt_div_iff₀' hs', ← abs_of_pos hs', ← abs_mul, ← h1, abs_mul, abs_two]
      linarith [hmar i]
    have hval (θ : ℝ) : planeAmplitude a e δ (circlePoint s θ) =
        ‖a 0‖ ^ 2 * planeDensity a e (s / R * Real.cos θ, s / R * Real.sin θ) := by
      rw [planeAmplitude, if_pos ((norm_circlePoint hs0 θ).trans_le hs), planeDensity, hshift]
    simp only [hval]
    rw [hMdef, densityMean_symmetric F ha ha0 hm κ hbet, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const_mul]
    have hper : Function.Periodic (fun θ : ℝ =>
        planeDensity a e (s / R * Real.cos θ, s / R * Real.sin θ)) (2 * Real.pi) := by
      intro θ
      beta_reduce
      rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    have e1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [zero_add, e1] at h
    rw [h, hC₀]
    field_simp
  have hbb (J : ℕ) := expandsThrough_localMean hmeas hδ hEb
    (exists_scaled_taylor hM C₀ hR0 J) hcircle κ₀
  have hdir (σ : Equiv.Perm (Fin 3)) : cutDirection a σ (3 : Fin 4) 0 = a 0 := cutDirection_front
      ha σ
  have hcoef := coefficient_of_blocks (d := 1) (r := 2) ha ha0 hb (singleBall ha hE) univ
    (R := R)
    (fun σ _ => by
      rw [hR, ← hdir σ]
      rfl)
    (fun σ hσ => absurd (mem_univ σ) hσ) (fun _ => 3)
    (fun σ _ => (diameterBall_weight_pos _ _).mpr (Or.inl rfl))
    (fun σ _ l hl => by
      rw [singleBall] at hl ⊢
      rw [diameterBall_weight_eq_zero] at hl
      rw [diameterBall_slack]
      exact (single_slack ha hE σ l).resolve_left hl)
    F.orthonormal (κ := κ₀) (C := fun _ => 4) (c₀ := fun _ => Real.pi ^ 2 / ‖a 0‖ ^ 2)
    (b₀ := fun _ => Real.pi ^ 2 / ‖a 0‖ ^ 2)
    (fun σ _ => by
      have h := diameterFrame (a := a) (σ := σ) (k := (3 : Fin (3 + 1))) (f := 0) (by decide)
        (fun l => by
          rcases single_slack ha hE σ l with (h | h) | h
          · rw [h, sub_self, inner_zero_left]
          · rw [h, sub_self, inner_zero_right]
          · exact h.le) (r := 2)
        (e := e) rfl (by simp) (by rw [hdir]; exact F.split)
        (by rw [hdir]; exact F.perp) (by rw [hdir]; exact ha0 0)
      rw [hdir] at h
      exact h)
    hmeas (A := C) (γ := γ) hδ hEb hC hγ
    (Eventually.of_forall fun m g hg => hlim m g hg) hc hbb
  refine ⟨κ₀ * C₀, by positivity, fun k => ?_⟩
  rw [add_comm (2 * k) 2, hcoef k]
  have hG : Real.Gamma (((2 * k : ℕ) : ℝ) / 2 + 1) = (Nat.factorial k : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]
    congr 1
    push_cast
    ring
  have h4 : (2 * R) ^ (2 * k) = 4 ^ k * R ^ (2 * k) := by
    rw [mul_pow, pow_mul 2 2 k]
    norm_num
  rw [hG, momentFactor, h4]
  have hR' : R ^ (2 * k) ≠ 0 := by positivity
  have h5 : (4 : ℝ) ^ k ≠ 0 := by positivity
  have h6 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
  field_simp

end HearingTetrahedra.LowContactFormula
