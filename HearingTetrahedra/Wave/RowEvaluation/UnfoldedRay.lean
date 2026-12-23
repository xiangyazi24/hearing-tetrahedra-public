import HearingTetrahedra.Wave.RowEvaluation.ClosedPhase

/-!
# The unfolded ray of a retraced perpendicular

The images chosen in the gaps unfold the path after the active edge to a straight ray. The phase
of the front along this ray has only one critical direction, the direction of the ray. Hence the
path is clear for directions near the ray.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {G G' : Point ≃ᵃⁱ[ℝ] Point} {ν : Dir → Point} {M : Point × Dir → ℝ}

/-- Two successive motions of the directions. -/
theorem pullDir_pullDir (G G' : Point ≃ᵃⁱ[ℝ] Point) (ν : Dir → Point) :
    pullDir G' (pullDir G ν) = pullDir (G'.trans G) ν := by
  funext d
  have h1 (x : Point) : (G'.trans G).linearIsometryEquiv x =
      G.linearIsometryEquiv (G'.linearIsometryEquiv x) := rfl
  apply (G'.trans G).linearIsometryEquiv.injective
  rw [pullDir, pullDir, pullDir, h1, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Two successive motions of the second part of the phase. -/
theorem pullShift_pullShift (G G' : Point ≃ᵃⁱ[ℝ] Point) (ν : Dir → Point)
    (M : Point × Dir → ℝ) : pullShift G' (pullDir G ν) (pullShift G ν M) =
      pullShift (G'.trans G) ν M := by
  funext p
  have h1 : G (G' 0) = G.linearIsometryEquiv (G' 0) + G 0 := by
    simpa using G.map_vadd 0 (G' 0)
  have h2 : ⟪G.linearIsometryEquiv.symm (ν p.2), G' 0⟫ =
      ⟪ν p.2, G.linearIsometryEquiv (G' 0)⟫ := by
    rw [← G.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have h3 : (G'.trans G) 0 = G (G' 0) := rfl
  rw [pullShift, pullShift, pullShift, pullDir, h2, h3, h1, inner_add_right]
  ring

/-- The phase of the front at two points of the ray at the azimuth `φ` has only one critical
direction. -/
theorem edge_critical (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : SmoothCosine s) {φ T X : ℝ}
    (hT : 0 < T) (hX : 0 < X) {y z : Point} (hy : radialPart φ (e y) = T)
    (hy1 : angularPart φ (e y) = 0) (hy2 : e y 2 = 0) (hz : radialPart φ (e z) = X)
    (hz1 : angularPart φ (e z) = 0) (hz2 : e z 2 = 0) {d : Dir} (hd : ‖d‖ < 1 / 4)
    (h : fderiv ℝ (dirPhase (edgeDir e s φ) (edgeShift e s φ) y z) d = 0) : d = 0 := by
  have h1 : dirPhase (edgeDir e s φ) (edgeShift e s φ) y z = fun d =>
      s (d 0 ^ 2 + d 1 ^ 2) * T + s (d 0 ^ 2 + d 2 ^ 2) * X := by
    funext d
    rw [dirPhase_edge, inner_rayOut, inner_rayIn, hy, hy1, hy2, hz, hz1, hz2]
    ring
  let A := d 0 ^ 2 + d 1 ^ 2
  let B := d 0 ^ 2 + d 2 ^ 2
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hA1 : 0 < 1 - A := by linarith [sq_add_sq_lt hd 0 1]
  have hB1 : 0 < 1 - B := by linarith [sq_add_sq_lt hd 0 2]
  have h2 : HasDerivAt (fun t : ℝ => dirPhase (edgeDir e s φ) (edgeShift e s φ) y z (d + t • d))
      0 0 := by
    have h3 : HasDerivAt (fun t : ℝ => d + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add d
    have h4 : DifferentiableAt ℝ (dirPhase (edgeDir e s φ) (edgeShift e s φ) y z)
        (d + (0 : ℝ) • d) :=
      (((contDiff_dirPhase (contDiff_edge e hs φ).1 (contDiff_edge e hs φ).2).comp
        (contDiff_prodMk_right (y, z))).differentiable (by simp)) _
    have h5 := h4.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    rw [zero_smul, add_zero, h] at h5
    simpa [Function.comp_def] using h5
  have hroot (C : ℝ) (hC : 0 < 1 - C) : HasDerivAt (fun t : ℝ => Real.sqrt (1 - (1 + t) ^ 2 * C))
      (-(2 * C) / (2 * Real.sqrt (1 - C))) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => 1 - (1 + t) ^ 2 * C) (-(2 * C)) 0 := by
      have h4 := ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const C).const_sub 1
      simpa using h4
    have h5 := h3.sqrt (by simpa using hC.ne')
    simpa using h5
  have h3 := ((hroot A hA1).mul_const T).add ((hroot B hB1).mul_const X)
  have hnear (C : ℝ) (hC0 : 0 ≤ C) (hC : C < 1 / 2) : ∀ᶠ t : ℝ in 𝓝 0,
      s ((1 + t) ^ 2 * C) = Real.sqrt (1 - (1 + t) ^ 2 * C) := by
    have h4 : ContinuousAt (fun t : ℝ => (1 + t) ^ 2 * C) 0 := by fun_prop
    have h5 : (1 + (0 : ℝ)) ^ 2 * C < 1 / 2 := by simpa using hC
    filter_upwards [h4.eventually (Iio_mem_nhds h5)] with t ht
    exact hs.2 _ (by rwa [abs_of_nonneg (by positivity)])
  have h4 : (fun t : ℝ => dirPhase (edgeDir e s φ) (edgeShift e s φ) y z (d + t • d)) =ᶠ[𝓝 0]
      fun t => Real.sqrt (1 - (1 + t) ^ 2 * A) * T + Real.sqrt (1 - (1 + t) ^ 2 * B) * X := by
    filter_upwards [hnear A hA (sq_add_sq_lt hd 0 1), hnear B hB (sq_add_sq_lt hd 0 2)] with t h5 h6
    have h7 : (d + t • d) 0 ^ 2 + (d + t • d) 1 ^ 2 = (1 + t) ^ 2 * A := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, A]
      ring
    have h8 : (d + t • d) 0 ^ 2 + (d + t • d) 2 ^ 2 = (1 + t) ^ 2 * B := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, B]
      ring
    rw [h1]
    beta_reduce
    rw [h7, h8, h5, h6]
  have h5 := h2.unique (h3.congr_of_eventuallyEq h4)
  have hsA := Real.sqrt_pos.mpr hA1
  have hsB := Real.sqrt_pos.mpr hB1
  have h6 : A / Real.sqrt (1 - A) * T + B / Real.sqrt (1 - B) * X = 0 := by
    have h7 (C D : ℝ) : -(2 * C) / (2 * D) = -(C / D) := by
      rw [neg_div, mul_div_mul_left _ _ (two_ne_zero' ℝ)]
    rw [h7, h7] at h5
    linarith
  have h7 : 0 ≤ A / Real.sqrt (1 - A) * T := by positivity
  have h8 : 0 ≤ B / Real.sqrt (1 - B) * X := by positivity
  have h9 : A = 0 := by
    have h10 : A / Real.sqrt (1 - A) * T = 0 := by linarith
    simpa [hT.ne', hsA.ne'] using h10
  have h10 : B = 0 := by
    have h11 : B / Real.sqrt (1 - B) * X = 0 := by linarith
    simpa [hX.ne', hsB.ne'] using h11
  have h11 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
  have h12 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
  have h13 : d 2 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 2)]
  funext i
  fin_cases i
  · exact h11
  · exact h12
  · exact h13

/-- The motions before each gap, starting with the motion `G`. -/
def motionFrom (G : Point ≃ᵃⁱ[ℝ] Point) : (r : ℕ) → (W : Fin r → WaveModel) →
    (Fin r → Point ≃ᵃⁱ[ℝ] Point) → ((j : Fin r) → (W j).images.Element) → Fin (r + 1) →
      Point ≃ᵃⁱ[ℝ] Point
  | 0, _, _, _ => fun _ => G
  | r + 1, W, e, g => Fin.cons G (motionFrom ((imageMotion (W 0).images (e 0) (g 0)).trans G) r
      (fun j => W j.succ) (fun j => e j.succ) fun j => g j.succ)

/-- The last motion is the product of all motions of the gaps. -/
theorem motionFrom_last : ∀ (r : ℕ) (G : Point ≃ᵃⁱ[ℝ] Point) (W : Fin r → WaveModel)
    (e : Fin r → Point ≃ᵃⁱ[ℝ] Point) (g : (j : Fin r) → (W j).images.Element) (y : Point),
      motionFrom G r W e g (Fin.last r) y = G (pathMotion r W e g y)
  | 0, _, _, _, _, _ => rfl
  | r + 1, G, W, e, g, y => by
    rw [← Fin.succ_last, motionFrom, Fin.cons_succ, motionFrom_last r]
    rfl

/-- The path with centres `x`, delays `a` and chosen images `g` unfolds to the ray `P`, starting at
the parameter `T` with the motion `G`. The centres lie in the open chambers, and the other
images of the next centre are different from the chosen one. -/
def UnfoldsTo (P : ℝ → Point) : (r : ℕ) → (W : Fin r → WaveModel) →
    (Fin r → Point ≃ᵃⁱ[ℝ] Point) → ((j : Fin r) → (W j).images.Element) → (Fin r → ℝ) →
      (Fin (r + 1) → Point) → (Point ≃ᵃⁱ[ℝ] Point) → ℝ → Prop
  | 0, _, _, _, _, x, G, T => G (x 0) = P T
  | r + 1, W, e, g, a, x, G, T =>
    G (x 0) = P T ∧ (W 0).ByImages ∧ 0 < a 0 ∧ e 0 ⁻¹' (W 0).images.chamber ∈ 𝓝 (x 0) ∧
    e 0 ⁻¹' (W 0).images.chamber ∈ 𝓝 (x 1) ∧
    (∀ h, h ≠ g 0 → imageMotion (W 0).images (e 0) h (x 1) ≠
      imageMotion (W 0).images (e 0) (g 0) (x 1)) ∧
    UnfoldsTo P r (fun j => W j.succ) (fun j => e j.succ) (fun j => g j.succ)
      (fun j => a j.succ) (fun j => x j.succ)
        ((imageMotion (W 0).images (e 0) (g 0)).trans G) (T + a 0)

/-- The start of an unfolded path. -/
theorem UnfoldsTo.start {P : ℝ → Point} {r : ℕ} {W : Fin r → WaveModel}
    {e : Fin r → Point ≃ᵃⁱ[ℝ] Point} {g : (j : Fin r) → (W j).images.Element} {a : Fin r → ℝ}
    {x : Fin (r + 1) → Point} {G : Point ≃ᵃⁱ[ℝ] Point} {T : ℝ}
    (h : UnfoldsTo P r W e g a x G T) : G (x 0) = P T := by
  cases r with
  | zero => exact h
  | succ r => exact h.1

/-- Smaller sets of directions and smaller radii keep a path clear. -/
theorem PathClear.mono {K K' : Set Dir} {R R' : ℝ} (hK : K' ⊆ K) (hR : R' ≤ R) {z₁ : Point} :
    ∀ {r : ℕ} {W : Fin r → WaveModel} {e : Fin r → Point ≃ᵃⁱ[ℝ] Point}
      {g : (j : Fin r) → (W j).images.Element} {a : Fin r → ℝ} {x : Fin (r + 1) → Point}
      {ν : Dir → Point} {M : Point × Dir → ℝ}, PathClear K R z₁ r W e g a x ν M →
        PathClear K' R' z₁ r W e g a x ν M
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨h1, fun y hy => h2 y (Metric.ball_subset_ball hR hy),
      fun y hy => h3 y (Metric.ball_subset_ball hR hy),
        fun d hd h hh => hR.trans_lt (h4 d (hK hd) h hh), fun d hd => h5 d (hK hd),
          PathClear.mono hK hR h6⟩

/-- A path that unfolds to a ray is clear for directions near the ray, if the phase along the ray
has only the direction of the ray as a critical direction. -/
theorem exists_pathClear {P : ℝ → Point} {z₁ : Point} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hν : Continuous ν) (hP : ∀ T a, P (T + a) - a • ν 0 = P T)
    (hcrit : ∀ T, 0 < T → ∀ d, ‖d‖ < ρ₀ → fderiv ℝ (dirPhase ν M (P T) z₁) d = 0 → d = 0) :
    ∀ {r : ℕ} {W : Fin r → WaveModel} {e : Fin r → Point ≃ᵃⁱ[ℝ] Point}
      {g : (j : Fin r) → (W j).images.Element} {a : Fin r → ℝ} {x : Fin (r + 1) → Point}
      {G : Point ≃ᵃⁱ[ℝ] Point} {T : ℝ}, 0 < T → UnfoldsTo P r W e g a x G T →
        ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ PathClear (Metric.closedBall 0 ρ) R z₁ r W e g a x
          (pullDir G ν) (pullShift G ν M)
  | 0, _, _, _, _, _, _, _, _, _ => ⟨1, 1, one_pos, one_pos, trivial⟩
  | r + 1, W, e, g, a, x, G, T, hT, h => by
    obtain ⟨h0, hW, ha, hc0, hc1, hne, htail⟩ := h
    obtain ⟨ρ₁, R₁, hρ₁, hR₁, hpath⟩ := exists_pathClear hρ₀ hν hP hcrit
      (by linarith : 0 < T + a 0) htail
    obtain ⟨R₂, hR₂, hb0⟩ := Metric.mem_nhds_iff.mp hc0
    obtain ⟨R₃, hR₃, hb1⟩ := Metric.mem_nhds_iff.mp hc1
    let g₀ := imageMotion (W 0).images (e 0) (g 0)
    have hnext : G (g₀ (x 1)) = P (T + a 0) := htail.start
    have hback : g₀ (x 1) - a 0 • pullDir G ν 0 = x 0 := by
      apply G.injective
      have h1 : G (g₀ (x 1) - a 0 • pullDir G ν 0) = G (g₀ (x 1)) - a 0 • ν 0 := by
        have h2 := G.map_vadd (g₀ (x 1)) (-(a 0 • pullDir G ν 0))
        simp only [vadd_eq_add, map_neg, map_smul] at h2
        rw [sub_eq_neg_add, h2, pullDir, LinearIsometryEquiv.apply_symm_apply, neg_add_eq_sub]
      rw [h1, hnext, hP, h0]
    have hpull : Continuous (pullDir G ν) := G.linearIsometryEquiv.symm.continuous.comp hν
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
    obtain ⟨ρ₂, hρ₂, hnear⟩ := Metric.continuousAt_iff.mp
      ((hpull.const_smul (a 0)).continuousAt (x := (0 : Dir))) R₄ hR₄
    let ρ := min ρ₁ (min (ρ₂ / 2) (ρ₀ / 2))
    let R := min R₁ (min R₂ (min R₃ R₄))
    have hρ : 0 < ρ := lt_min hρ₁ (lt_min (half_pos hρ₂) (half_pos hρ₀))
    have hR : 0 < R := lt_min hR₁ (lt_min hR₂ (lt_min hR₃ hR₄))
    have hRR : R ≤ R₂ ∧ R ≤ R₃ ∧ R ≤ R₄ :=
      ⟨(min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    refine ⟨ρ, R, hρ, hR, hW, fun y hy => hb0 (Metric.ball_subset_ball hRR.1 hy),
      fun y hy => hb1 (Metric.ball_subset_ball hRR.2.1 hy), fun d hd h hh => ?_, fun d hd hc => ?_,
        ?_⟩
    · have h1 : dist d 0 < ρ₂ := (Metric.mem_closedBall.mp hd).trans_lt
        (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ₂))
      have h2 : ‖a 0 • pullDir G ν d - a 0 • pullDir G ν 0‖ < R₄ := by
        rw [← dist_eq_norm]
        exact hnear h1
      have h3 := hsep h hh
      have h4 : imageMotion (W 0).images (e 0) h (x 1) - g₀ (x 1) =
          (imageMotion (W 0).images (e 0) h (x 1) - a 0 • pullDir G ν d - x 0) +
            (a 0 • pullDir G ν d - a 0 • pullDir G ν 0) := by
        rw [← hback]
        abel
      rw [h4] at h3
      have h5 := norm_add_le (imageMotion (W 0).images (e 0) h (x 1) - a 0 • pullDir G ν d - x 0)
        (a 0 • pullDir G ν d - a 0 • pullDir G ν 0)
      linarith [hRR.2.2]
    · have h1 : ‖d‖ < ρ₀ := (mem_closedBall_zero_iff.mp hd).trans_lt
        (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ₀))
      change fderiv ℝ (dirPhase (pullDir G ν) (pullShift G ν M) (g₀ (x 1)) z₁) d = 0 at hc
      rw [← dirPhase_pull, hnext] at hc
      rw [hcrit _ (by linarith) d h1 hc]
      exact hback
    · rw [pullDir_pullDir, pullShift_pullShift]
      exact hpath.mono (Metric.closedBall_subset_closedBall (min_le_left _ _)) (min_le_left _ _)

end HearingTetrahedra.Wave.RowEvaluation
