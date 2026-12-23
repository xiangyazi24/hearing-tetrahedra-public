import HearingTetrahedra.Wave.RowEvaluation.PoleLayers
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkSection
import HearingTetrahedra.Wave.RowEvaluation.UnfoldedRay

/-!
# Clear paths near a front with a pole

The later gaps unfold the path to a straight ray. In the chart at the distance `t` from the
pole, and also on the hyperplane of the pole, every stationary direction of the phase along this
ray gives the direction of the ray. Hence the path is clear uniformly in the distance from the
pole.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A smaller box. -/
theorem poleBox_mono (a : Dir) {ρ ρ' : ℝ} (h : ρ' ≤ ρ) : poleBox a ρ' ⊆ poleBox a ρ :=
  fun _ hd => ⟨hd.1.trans h, hd.2.1.trans h, hd.2.2⟩

variable {ν : Dir → Point} {M : Point × Dir → ℝ} {τ : ℝ} {a : Dir}

/-- A path that unfolds to a ray is clear near a pole, uniformly in the distance from the pole, if
the stationary directions along the ray give the direction of the ray. -/
theorem exists_pathClear_pole {P : ℝ → Point} {z₁ : Point} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hν : Continuous ν) (hν2 : ∀ d d' : Dir, d 0 = d' 0 → d 1 = d' 1 → ν d = ν d')
    (hP : ∀ T b, P (T + b) - b • ν a = P T)
    (hcrit : ∀ t ∈ Icc 0 ρ₀, ∀ T, 0 < T → ∀ d ∈ poleBox a ρ₀,
      fderiv ℝ (dirPhase ν (poleShift τ t M) (P T) z₁) d = 0 → ν d = ν a) :
    ∀ {r : ℕ} {W : Fin r → WaveModel} {e : Fin r → Point ≃ᵃⁱ[ℝ] Point}
      {g : (j : Fin r) → (W j).images.Element} {b : Fin r → ℝ} {x : Fin (r + 1) → Point}
      {G : Point ≃ᵃⁱ[ℝ] Point} {T : ℝ}, 0 < T → UnfoldsTo P r W e g b x G T →
        ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ ρ ≤ ρ₀ ∧ ∀ t ∈ Icc 0 ρ₀, PathClear (poleBox a ρ) R z₁ r W e g b x
          (pullDir G ν) (pullShift G ν (poleShift τ t M))
  | 0, _, _, _, _, _, _, _, _, _ => ⟨ρ₀, 1, hρ₀, one_pos, le_rfl, fun _ _ => trivial⟩
  | r + 1, W, e, g, b, x, G, T, hT, h => by
    obtain ⟨h0, hW, hb, hc0, hc1, hne, htail⟩ := h
    obtain ⟨ρ₁, R₁, hρ₁, hR₁, hρ₁₀, hpath⟩ := exists_pathClear_pole hρ₀ hν hν2 hP hcrit
      (by linarith : 0 < T + b 0) htail
    obtain ⟨R₂, hR₂, hb0⟩ := Metric.mem_nhds_iff.mp hc0
    obtain ⟨R₃, hR₃, hb1⟩ := Metric.mem_nhds_iff.mp hc1
    let g₀ := imageMotion (W 0).images (e 0) (g 0)
    have hnext : G (g₀ (x 1)) = P (T + b 0) := htail.start
    have hback : g₀ (x 1) - b 0 • pullDir G ν a = x 0 := by
      apply G.injective
      have h1 : G (g₀ (x 1) - b 0 • pullDir G ν a) = G (g₀ (x 1)) - b 0 • ν a := by
        have h2 := G.map_vadd (g₀ (x 1)) (-(b 0 • pullDir G ν a))
        simp only [vadd_eq_add, map_neg, map_smul] at h2
        rw [sub_eq_neg_add, h2, pullDir, LinearIsometryEquiv.apply_symm_apply, neg_add_eq_sub]
      rw [h1, hnext, hP, h0]
    have hsep : ∃ R₄ : ℝ, 0 < R₄ ∧ ∀ h, h ≠ g 0 →
        2 * R₄ < ‖imageMotion (W 0).images (e 0) h (x 1) - g₀ (x 1)‖ := by
      classical
      let S := Finset.univ.filter fun h => h ≠ g 0
      by_cases hS : S.Nonempty
      · obtain ⟨h', hh', hmin⟩ := S.exists_min_image
          (fun h => ‖imageMotion (W 0).images (e 0) h (x 1) - g₀ (x 1)‖) hS
        have h1 : 0 < ‖imageMotion (W 0).images (e 0) h' (x 1) - g₀ (x 1)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hne h' (Finset.mem_filter.mp hh').2))
        refine ⟨‖imageMotion (W 0).images (e 0) h' (x 1) - g₀ (x 1)‖ / 4, by positivity,
          fun h hh => ?_⟩
        have h2 := hmin h (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩)
        linarith
      · refine ⟨1, one_pos, fun h hh => ?_⟩
        exact absurd ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩⟩ hS
    obtain ⟨R₄, hR₄, hsep⟩ := hsep
    let u : ℝ × ℝ → Point := fun p => b 0 • pullDir G ν ![p.1, p.2, 0]
    have hvec : Continuous fun p : ℝ × ℝ => (![p.1, p.2, 0] : Dir) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
      · exact continuous_const
    have hu : Continuous u :=
      (G.linearIsometryEquiv.symm.continuous.comp (hν.comp hvec)).const_smul (b 0)
    have hud (d : Dir) : b 0 • pullDir G ν d = u (d 0, d 1) := by
      have h1 : ν d = ν ![d 0, d 1, 0] := hν2 _ _ rfl rfl
      simp only [u, pullDir, h1]
    obtain ⟨ρ₂, hρ₂, hnear⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := (a 0, a 1))) R₄ hR₄
    let ρ := min ρ₁ (ρ₂ / 2)
    let R := min R₁ (min R₂ (min R₃ R₄))
    have hρ : 0 < ρ := lt_min hρ₁ (half_pos hρ₂)
    have hR : 0 < R := lt_min hR₁ (lt_min hR₂ (lt_min hR₃ hR₄))
    have hRR : R ≤ R₂ ∧ R ≤ R₃ ∧ R ≤ R₄ :=
      ⟨(min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hρ₀' : ρ ≤ ρ₀ := (min_le_left _ _).trans hρ₁₀
    refine ⟨ρ, R, hρ, hR, hρ₀', fun t ht => ⟨hW, fun y hy => hb0 (Metric.ball_subset_ball hRR.1 hy),
      fun y hy => hb1 (Metric.ball_subset_ball hRR.2.1 hy), fun d hd h hh => ?_, fun d hd hc => ?_,
        ?_⟩⟩
    · have h1 : dist (d 0, d 1) (a 0, a 1) < ρ₂ := by
        rw [Prod.dist_eq]
        have h2 : ρ < ρ₂ := (min_le_right _ _).trans_lt (half_lt_self hρ₂)
        exact max_lt (hd.1.trans_lt h2) (hd.2.1.trans_lt h2)
      have h2 : ‖b 0 • pullDir G ν d - b 0 • pullDir G ν a‖ < R₄ := by
        rw [hud, hud, ← dist_eq_norm]
        exact hnear h1
      have h3 := hsep h hh
      have h4 : imageMotion (W 0).images (e 0) h (x 1) - g₀ (x 1) =
          (imageMotion (W 0).images (e 0) h (x 1) - b 0 • pullDir G ν d - x 0) +
            (b 0 • pullDir G ν d - b 0 • pullDir G ν a) := by
        rw [← hback]
        abel
      rw [h4] at h3
      have h5 := norm_add_le (imageMotion (W 0).images (e 0) h (x 1) - b 0 • pullDir G ν d - x 0)
        (b 0 • pullDir G ν d - b 0 • pullDir G ν a)
      linarith [hRR.2.2]
    · change fderiv ℝ (dirPhase (pullDir G ν) (pullShift G ν (poleShift τ t M)) (g₀ (x 1)) z₁) d =
        0 at hc
      rw [← dirPhase_pull, hnext] at hc
      have h1 : pullDir G ν d = pullDir G ν a := by
        rw [pullDir, pullDir, hcrit t ht _ (by linarith) d (poleBox_mono a hρ₀' hd) hc]
      rw [h1]
      exact hback
    · rw [pullDir_pullDir, pullShift_pullShift]
      exact (hpath t ht).mono (poleBox_mono a (min_le_left _ _)) (min_le_left _ _)

/-- The longitudinal component of a direction is determined by its slope. -/
private theorem slope_injective {x y : ℝ} (hx : x ^ 2 < 1) (hy : y ^ 2 < 1)
    (h : x / Real.sqrt (1 - x ^ 2) = y / Real.sqrt (1 - y ^ 2)) : x = y := by
  have hx1 : 0 < 1 - x ^ 2 := by linarith
  have hy1 : 0 < 1 - y ^ 2 := by linarith
  have h1 : x ^ 2 / (1 - x ^ 2) = y ^ 2 / (1 - y ^ 2) := by
    have h2 := congrArg (· ^ 2) h
    simpa only [div_pow, Real.sq_sqrt hx1.le, Real.sq_sqrt hy1.le] using h2
  rw [div_eq_div_iff hx1.ne' hy1.ne'] at h1
  have h2 : x ^ 2 = y ^ 2 := by linarith
  rw [h2] at h
  exact (div_left_inj' (Real.sqrt_pos.mpr hy1).ne').mp h

/-- **The stationary directions near the pole.** Two points lie on the rays at the azimuths `ψ` and
`φ` through the edge, on the opposite sides of the same broken ray with the longitudinal component
`a`. In the chart at every distance `t`, the case `t = 0` included, the stationary directions of
the phase have the first two coordinates `a` and `0`. -/
theorem pole_critical (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} {T₀ : ℝ} (hs : SmoothCosineBelow s T₀)
    (hT₀ : T₀ < 1) (hτ : τ = 1 ∨ τ = -1) {ψ φ X Y a₀ : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (ha : a₀ ^ 2 < 1) {y z : Point} (hy : radialPart ψ (e y) = Y) (hy1 : angularPart ψ (e y) = 0)
    (hz : radialPart φ (e z) = X) (hz1 : angularPart φ (e z) = 0)
    (hh : e y 2 - e z 2 = (Y + X) * (a₀ / Real.sqrt (1 - a₀ ^ 2))) (t : ℝ) {d : Dir}
    (h1 : d 0 ^ 2 + d 1 ^ 2 < T₀) (h2 : d 0 ^ 2 + poleChart τ t d 2 ^ 2 < T₀)
    (h : fderiv ℝ (dirPhase (edgeDir e s ψ) (poleShift τ t (twoShift e s ψ φ)) y z) d = 0) :
    d 0 = a₀ ∧ d 1 = 0 := by
  let F := dirPhase (edgeDir e s ψ) (poleShift τ t (twoShift e s ψ φ)) y z
  let H := e y 2 - e z 2
  let χ : Dir → ℝ := fun d => τ * (d 1 - t * d 2)
  change d 0 ^ 2 + χ d ^ 2 < T₀ at h2
  have hF (v : Dir) : F v = s (v 0 ^ 2 + v 1 ^ 2) * Y + s (v 0 ^ 2 + χ v ^ 2) * X + v 0 * H := by
    have h3 : F v = dirPhase (edgeDir e s ψ) (twoShift e s ψ φ) y z (poleChart τ t v) := rfl
    rw [h3, dirPhase_two, inner_rayOut, inner_rayIn, hy, hy1, hz, hz1]
    change s (v 0 ^ 2 + v 1 ^ 2) * Y + v 1 * 0 + v 0 * e y 2 +
      (s (v 0 ^ 2 + χ v ^ 2) * X + χ v * 0 - v 0 * e z 2) = _
    simp only [H]
    ring
  have hA1 : 0 < 1 - (d 0 ^ 2 + d 1 ^ 2) := by linarith
  have hB1 : 0 < 1 - (d 0 ^ 2 + χ d ^ 2) := by linarith
  let α := Y / Real.sqrt (1 - (d 0 ^ 2 + d 1 ^ 2))
  let β := X / Real.sqrt (1 - (d 0 ^ 2 + χ d ^ 2))
  have hα : 0 < α := div_pos hY (Real.sqrt_pos.mpr hA1)
  have hβ : 0 < β := div_pos hX (Real.sqrt_pos.mpr hB1)
  have hsm : ContDiff ℝ ∞ F := by
    obtain ⟨q1, q2⟩ := contDiff_two e hs.1 ψ φ
    have q3 : ContDiff ℝ ∞ fun v : Dir => poleChart τ t v :=
      (contDiff_poleChart τ).comp (contDiff_prodMk_right ((0 : Point), t))
    exact (q1.inner ℝ contDiff_const).add (q2.comp (contDiff_const.prodMk q3))
  have hroot (p q p' q' : ℝ) (hC : 0 < 1 - (p ^ 2 + q ^ 2)) :
      HasDerivAt (fun u : ℝ => Real.sqrt (1 - ((p + u * p') ^ 2 + (q + u * q') ^ 2)))
        (-(p * p' + q * q') / Real.sqrt (1 - (p ^ 2 + q ^ 2))) 0 := by
    have k1 (p p' : ℝ) : HasDerivAt (fun u : ℝ => (p + u * p') ^ 2) (2 * (p * p')) 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).mul_const p').const_add p).pow 2 |>.congr_deriv ?_
      simp [mul_assoc]
    have k2 := (((k1 p p').add (k1 q q')).const_sub 1).sqrt (by simpa using hC.ne')
    refine k2.congr_deriv ?_
    simp only [Pi.add_apply, zero_mul, add_zero]
    rw [← mul_add, ← mul_neg, mul_div_mul_left _ _ two_ne_zero]
  have hnear (p q p' q' : ℝ) (hC : p ^ 2 + q ^ 2 < T₀) : ∀ᶠ u : ℝ in 𝓝 0,
      s ((p + u * p') ^ 2 + (q + u * q') ^ 2) =
        Real.sqrt (1 - ((p + u * p') ^ 2 + (q + u * q') ^ 2)) := by
    have h4 : ContinuousAt (fun u : ℝ => (p + u * p') ^ 2 + (q + u * q') ^ 2) 0 := by fun_prop
    have h5 : (p + 0 * p') ^ 2 + (q + 0 * q') ^ 2 < T₀ := by simpa using hC
    filter_upwards [h4.eventually (Iio_mem_nhds h5)] with u hu
    exact hs.2 _ (by rwa [abs_of_nonneg (by positivity)])
  have hline (w : Dir) : -(d 0 * w 0 + d 1 * w 1) * α + -(d 0 * w 0 + χ d * χ w) * β + w 0 * H =
      0 := by
    have k1 : HasDerivAt (fun u : ℝ => F (d + u • w)) 0 0 := by
      have k2 : HasDerivAt (fun u : ℝ => d + u • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add d
      have k3 : HasFDerivAt F (0 : Dir →L[ℝ] ℝ) (d + (0 : ℝ) • w) := by
        have k4 := ((hsm.differentiable (by simp)) d).hasFDerivAt
        rw [show fderiv ℝ F d = 0 from h] at k4
        rwa [zero_smul, add_zero]
      have k5 := k3.comp_hasDerivAt (0 : ℝ) k2
      rw [zero_apply] at k5
      exact k5
    have hχ (u : ℝ) : χ (d + u • w) = χ d + u * χ w := by
      simp only [χ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have k2 : (fun u : ℝ => F (d + u • w)) =ᶠ[𝓝 0] fun u =>
        Real.sqrt (1 - ((d 0 + u * w 0) ^ 2 + (d 1 + u * w 1) ^ 2)) * Y +
          Real.sqrt (1 - ((d 0 + u * w 0) ^ 2 + (χ d + u * χ w) ^ 2)) * X +
            (d 0 + u * w 0) * H := by
      filter_upwards [hnear (d 0) (d 1) (w 0) (w 1) h1, hnear (d 0) (χ d) (w 0) (χ w) h2]
        with u k3 k4
      rw [hF, hχ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [k3, k4]
    have k3 : HasDerivAt (fun u : ℝ => (d 0 + u * w 0) * H) (w 0 * H) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add (d 0)).mul_const H
    have k4 := ((((hroot (d 0) (d 1) (w 0) (w 1) hA1).mul_const Y).add
      ((hroot (d 0) (χ d) (w 0) (χ w) hB1).mul_const X)).add k3).congr_of_eventuallyEq k2
    have k5 := k1.unique k4
    rw [k5]
    simp only [α, β]
    ring
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have e0 : -(d 0) * α + -(d 0) * β + H = 0 := by
    have k1 := hline ![1, 0, 0]
    simpa [χ] using k1
  have e1 : d 1 * α + χ d * τ * β = 0 := by
    have k1 := hline ![0, 1, 0]
    simp only [χ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one,
      zero_add, sub_zero, zero_mul, add_zero] at k1 ⊢
    linarith
  have e2 : χ d * (τ * t) * β = 0 := by
    have k1 := hline ![0, 0, 1]
    simp only [χ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one,
      zero_add, zero_sub, zero_mul, add_zero, neg_zero] at k1 ⊢
    linarith
  have e3 : χ d * t = 0 := by
    have k1 : χ d * t * (τ * β) = 0 := by linarith
    rcases mul_eq_zero.mp k1 with k2 | k2
    · exact k2
    · rcases mul_eq_zero.mp k2 with k3 | k3
      · rw [k3] at hτ2
        norm_num at hτ2
      · exact absurd k3 hβ.ne'
  have e4 : d 1 * (χ d * τ) = χ d ^ 2 := by
    have k1 : d 1 = τ * χ d + t * d 2 := by
      simp only [χ]
      linear_combination (-(d 1) + t * d 2) * hτ2
    calc d 1 * (χ d * τ) = (τ * χ d + t * d 2) * (χ d * τ) := by rw [← k1]
      _ = χ d ^ 2 * (τ * τ) + d 2 * τ * (χ d * t) := by ring
      _ = _ := by rw [hτ2, e3]; ring
  have e5 : d 1 ^ 2 * α + χ d ^ 2 * β = 0 := by
    rw [← e4]
    linear_combination d 1 * e1
  have k1 : 0 ≤ d 1 ^ 2 * α := by positivity
  have k2 : 0 ≤ χ d ^ 2 * β := by positivity
  have k3 : d 1 = 0 := by
    have k4 : d 1 ^ 2 * α = 0 := by linarith
    simpa [hα.ne'] using k4
  have k4 : χ d = 0 := by
    have k5 : χ d ^ 2 * β = 0 := by linarith
    simpa [hβ.ne'] using k5
  refine ⟨?_, k3⟩
  have k5 : α = Y / Real.sqrt (1 - d 0 ^ 2) := by simp only [α, k3]; norm_num
  have k6 : β = X / Real.sqrt (1 - d 0 ^ 2) := by simp only [β, k4]; norm_num
  have k7 : d 0 ^ 2 < 1 := by nlinarith [sq_nonneg (d 1)]
  refine slope_injective k7 ha ?_
  have k8 : 0 < Y + X := by linarith
  refine mul_left_cancel₀ k8.ne' ?_
  rw [k5, k6] at e0
  rw [← hh]
  have k9 : H = d 0 * (Y / Real.sqrt (1 - d 0 ^ 2)) + d 0 * (X / Real.sqrt (1 - d 0 ^ 2)) := by
    linarith
  change _ = H
  rw [k9]
  ring

end HearingTetrahedra.Wave.RowEvaluation
