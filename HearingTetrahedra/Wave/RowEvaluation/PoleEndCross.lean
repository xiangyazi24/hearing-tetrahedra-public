import HearingTetrahedra.Wave.RowEvaluation.PoleEndMarks

/-!
# The principal value at the end of a glide band

The principal value of the base integrals of the plane waves is taken in the chart. The base
integral of one plane wave and the kernel of the short gap differ by less than every power of
the frequency, and their difference quotients have polynomial growth. The principal value is
therefore given by the first moment across the pole.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.Wave.PoleMoment

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The rest of the phase after the exchange of the marks. -/
def exchangedShift (ν : Dir → Point) (m : Dir → ℝ) (z : Point × Dir) : ℝ := ⟪ν z.2, z.1⟫ + m z.2

/-- The rest of the phase after the exchange is smooth. -/
theorem contDiff_exchangedShift {ν : Dir → Point} (hν : ContDiff ℝ ∞ ν) {m : Dir → ℝ}
    (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (exchangedShift ν m) :=
  ((hν.comp contDiff_snd).inner ℝ contDiff_fst).add (hm.comp contDiff_snd)

/-- The phase at equal positions after the exchange. -/
theorem dirPhase_exchanged (ν ξ : Dir → Point) (m : Dir → ℝ) (y : Point) (d : Dir) :
    dirPhase ξ (exchangedShift ν m) y y d = ⟪ν d + ξ d, y⟫ + m d := by
  rw [dirPhase, exchangedShift, inner_add_left]
  ring

/-- The product of a smooth density and a function that is bounded and Lipschitz on the image of
the chart has a bounded difference quotient. -/
theorem exists_product_quotient {χ : Plane × ℝ → Dir} (hχ : ContDiff ℝ ∞ χ) {H : Plane × ℝ → ℂ}
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) : ∃ K : Set Dir, IsCompact K ∧ Convex ℝ K ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ P : Dir → ℂ, ∀ A Λ : ℝ, 0 ≤ A → 0 ≤ Λ → (∀ d, ‖P d‖ ≤ A) →
        (∀ d ∈ K, ∀ d' ∈ K, ‖P d - P d'‖ ≤ Λ * ‖d - d'‖) → ∀ x : Plane × ℝ, x.1 0 ≠ 0 →
          ‖crossQuotient (fun x => H x * P (χ x)) x‖ ≤ B * (A + Λ) := by
  obtain ⟨R, hR⟩ := hHc.isCompact.isBounded.exists_norm_le
  have hR' (x : Plane × ℝ) (hx : R < ‖x‖) : H x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h1 => absurd (hR x h1) (not_le.mpr hx)
  have hb : IsCompact (Metric.closedBall (0 : Plane × ℝ) R) := isCompact_closedBall _ _
  obtain ⟨r, hr⟩ := (hb.image hχ.continuous).isBounded.exists_norm_le
  obtain ⟨L₁, hL₁, h1⟩ := exists_lipschitz_bound hχ hb (convex_closedBall _ _)
  obtain ⟨L₂, hL₂, h2⟩ := exists_lipschitz_bound hH hb (convex_closedBall _ _)
  obtain ⟨B, hB⟩ := hH.continuous.bounded_above_of_compact_support hHc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨Metric.closedBall 0 r, isCompact_closedBall _ _, convex_closedBall _ _, L₂ + B * L₁,
    by positivity, fun P A Λ hA hΛ hPb hPL x hx => ?_⟩
  rcases lt_or_ge R ‖x‖ with h3 | h3
  · rw [crossQuotient_eq_zero (fun x hx => by simp [hR' x hx]) h3, norm_zero]
    positivity
  have hx1 : x ∈ Metric.closedBall (0 : Plane × ℝ) R := mem_closedBall_zero_iff.mpr h3
  have hx2 : crossFlip x ∈ Metric.closedBall (0 : Plane × ℝ) R :=
    mem_closedBall_zero_iff.mpr (by rwa [norm_crossFlip])
  have hK {y : Plane × ℝ} (hy : y ∈ Metric.closedBall (0 : Plane × ℝ) R) :
      χ y ∈ Metric.closedBall (0 : Dir) r :=
    mem_closedBall_zero_iff.mpr (hr _ (mem_image_of_mem χ hy))
  have ht : 0 < |x.1 0| := abs_pos.mpr hx
  have h4 : H x * P (χ x) - H (crossFlip x) * P (χ (crossFlip x)) =
      (H x - H (crossFlip x)) * P (χ x) + H (crossFlip x) * (P (χ x) - P (χ (crossFlip x))) := by
    ring
  have h5 : ‖H x * P (χ x) - H (crossFlip x) * P (χ (crossFlip x))‖ ≤
      (L₂ * A + B * (Λ * L₁)) * (2 * |x.1 0|) := by
    rw [h4, ← norm_sub_crossFlip, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine (mul_le_mul (h2 _ hx2 _ hx1) (hPb _) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    · rw [norm_mul]
      refine (mul_le_mul (hB _) ((hPL _ (hK hx1) _ (hK hx2)).trans (mul_le_mul_of_nonneg_left
        (h1 _ hx2 _ hx1) hΛ)) (norm_nonneg _) hB0).trans_eq ?_
      ring
  rw [crossQuotient, norm_div, norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
    div_le_iff₀ (by positivity)]
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  nlinarith [mul_nonneg hL₂ hΛ, mul_nonneg (mul_nonneg hB0 hL₁) hA]

/-- The difference quotient is linear. -/
theorem crossQuotient_sub_const (F G : Plane × ℝ → ℂ) (c : ℂ) (x : Plane × ℝ) :
    crossQuotient (fun x => F x - c * G x) x = crossQuotient F x - c * crossQuotient G x := by
  simp only [crossQuotient]
  ring

variable {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} {ν ξ : Dir → Point} {m : Dir → ℝ}
  {τ : ℝ} {n : Dir → ℂ} {q : ℝ × ℝ → ℂ} {S S' : Point ≃ₗᵢ[ℝ] Point} {χ : Plane × ℝ → Dir}
  {H : Plane × ℝ → ℂ} {K : ℝ × ℝ → ℂ} {Ψ ζ : Plane × ℝ → ℝ} {ε : ℝ} {b : Point → ℝ}
  {α β l : ℝ → ℝ} {C g : Point → ℝ} {f : ℝ → ℝ}

/-- **The principal value at the end of a band.** -/
theorem PoleEndChart.exists_cross_value (h : PoleEndChart o p₀ ν ξ m τ n q S S' χ H K Ψ ζ ε)
    (hm : PoleEndMarks o p₀ b α β l C g f) (e : Point ≃ᵃⁱ[ℝ] Point) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ κ : ℝ → ℂ, Continuous κ →
      tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k → ∀ P : Dir → ℂ,
        P = planeResponse e (frameAperture o p₀ (crossAperture α β) l) (fun y => (b y : ℂ)) f p₀
          (o 0) ξ (exchangedShift ν m) κ k →
        ‖(∫ d, (n d * P d - n (poleReflection τ d) * P (poleReflection τ d)) /
            (2 * (poleCoord τ d : ℂ))) -
          ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * ((∫ s : ℝ, (s : ℂ) * κ s) *
            ∫ u : ℝ, wave k (Ψ (0, u)) * (crossDeriv crossUnit H (0, u) *
              ((⟪ξ (χ (0, u)), o 0⟫ : ℝ) : ℂ)))‖ ≤ D / k ^ N * ∫ s, ‖κ s‖ := by
  have hM := contDiff_exchangedShift h.outgoing h.shift
  have hs := h.pole.toSectionPhase
  obtain ⟨hc, hcc⟩ := hm.frame_facts
  obtain ⟨ha, hac⟩ := hm.complex_plane
  obtain ⟨Ra, hRa, ha1⟩ := hm.plane_facts.2.2
  have hbc : HasCompactSupport fun y => (b y : ℂ) :=
    hm.base_compact.comp_left (g := Complex.ofReal) rfl
  have hbs : ContDiff ℝ ∞ fun y => (b y : ℂ) := Complex.ofRealCLM.contDiff.comp hm.base_smooth
  obtain ⟨η₁, hη₁, ⟨B₁, hB₁, hq₁⟩, hmom⟩ := h.pole.exists_cross_moment hm.marks h.first_fix
    h.second_fix finrank_euclideanSpace_fin ha hac hRa
    (fun y hy => by rw [ha1 y hy, Complex.ofReal_one])
    (apertureTransform_cross_even hm.cross_even β)
  obtain ⟨η₂, hη₂, hker⟩ := hm.exists_kernel h.incoming hM e
  let η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨Kd, hKd, hKc, B₂, hB₂, hq₂⟩ := exists_product_quotient h.chart hs.density hs.compact
  obtain ⟨A, hA, hP⟩ := exists_response_bounds e hc.continuous hcc hbs hbc hm.marks.step p₀ (o 0)
    h.incoming hM hKd hKc hη.le
  obtain ⟨R, hR⟩ := hs.exists_radius
  obtain ⟨B₃, hB₃, herr⟩ := exists_cross_error R
  obtain ⟨B₄, hB₄⟩ := hs.density.continuous.bounded_above_of_compact_support hs.compact
  have hB₄0 : 0 ≤ B₄ := (norm_nonneg _).trans (hB₄ 0)
  refine ⟨η, hη, fun N => ?_⟩
  obtain ⟨D₁, hD₁, h₁⟩ := hmom N
  obtain ⟨D₂, hD₂, h₂⟩ := hker (2 * N + 4)
  let Λ := B₂ * (2 * A) + B₁
  have hΛ : 0 ≤ Λ := by positivity
  refine ⟨B₃ * √(B₄ * D₂ * Λ) + D₁, by positivity, fun κ hκ hκs k hk P hPe => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hκ₁ : tsupport κ ⊆ Icc (-η₁) η₁ :=
    hκs.trans (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hκ₂ : tsupport κ ⊆ Icc (-η₂) η₂ :=
    hκs.trans (Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  let μ := ∫ s, ‖κ s‖
  have hμ : 0 ≤ μ := integral_nonneg fun s => norm_nonneg _
  have hPc : Continuous P := by
    rw [hPe]
    exact continuous_planeResponse e hc.continuous hcc hbs hbc hm.marks.step p₀ (o 0) h.incoming hM
      hκ hκc hk
  let c : ℂ := ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3
  have hcn : ‖c‖ ≤ k ^ 3 := by
    simp only [c, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (div_le_self hk0.le (by linarith [Real.pi_gt_three])) 3
  let Q := sectionMoment (fun y => (crossAperture α β y : ℂ)) (fun t => (l t : ℂ))
    (fun r => (C r : ℂ)) f (o 0) (fun w => (g w : ℂ)) Ψ ζ (fun x => ξ (χ x)) H κ k
  have hQc : Continuous Q := continuous_sectionMoment hs hm.marks ha.continuous hac hκ hκc k
  let F₁ : Plane × ℝ → ℂ := fun x => H x * P (χ x)
  have hF₁ : Continuous F₁ := hs.density.continuous.mul (hPc.comp h.chart.continuous)
  have hF₁0 (x : Plane × ℝ) (hx : R < ‖x‖) : F₁ x = 0 := by simp [F₁, hR x hx]
  have hQ0 (x : Plane × ℝ) (hx : R < ‖x‖) : Q x = 0 := by
    simp [Q, sectionMoment, sectionWave, hR x hx]
  have hQe (x : Plane × ℝ) (hx : H x ≠ 0) : Q x = H x *
      kernelResponse (frameAperture o p₀ (crossAperture α β) l) (fun r => (C r : ℂ)) f p₀ (o 0)
        (fun w => (g w : ℂ)) ξ (exchangedShift ν m) κ k (χ x) := by
    rw [hm.kernel_chart h.incoming hM hκ hκc k x fun y t => by
      rw [dirPhase_exchanged]; exact h.phase x hx y t, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [sectionWave]
    ring
  have hL₁ (x : Plane × ℝ) (hx : x.1 0 ≠ 0) : ‖crossQuotient F₁ x‖ ≤ B₂ * (2 * A) * k ^ 4 * μ := by
    have h3 := (hP κ hκ hκs k hk)
    rw [← hPe] at h3
    refine (hq₂ P (A * k ^ 3 * μ) (A * k ^ 4 * μ) (by positivity) (by positivity) h3.1
      (fun d hd d' hd' => (h3.2 d hd d' hd').trans_eq (by ring)) x hx).trans ?_
    have h4 : k ^ 3 ≤ k ^ 4 := pow_le_pow_right₀ hk (by norm_num)
    have h5 : A * k ^ 3 * μ ≤ A * k ^ 4 * μ := by gcongr
    calc _ ≤ B₂ * (A * k ^ 4 * μ + A * k ^ 4 * μ) := by gcongr
      _ = _ := by ring
  have hL₂ (x : Plane × ℝ) (hx : x.1 0 ≠ 0) : ‖c * crossQuotient Q x‖ ≤ B₁ * k ^ 4 * μ := by
    rw [norm_mul]
    refine (mul_le_mul hcn (hq₁ κ hκ hκ₁ k hk x hx) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hE1 (x : Plane × ℝ) : ‖F₁ x - c * Q x‖ ≤ B₄ * (D₂ / k ^ (2 * N + 4) * μ) := by
    by_cases hx : H x = 0
    · have h3 : Q x = 0 := by simp [Q, sectionMoment, sectionWave, hx]
      rw [h3]
      simp only [F₁, hx, zero_mul, mul_zero, sub_zero, norm_zero]
      positivity
    · rw [hQe x hx]
      have h3 := h₂ κ hκ hκ₂ k hk (χ x) (hs.unit x hx)
      rw [← hPe] at h3
      have h4 (u v w : ℂ) : u * v - c * (u * w) = u * (v - c * w) := by ring
      simp only [F₁]
      rw [h4, norm_mul]
      exact mul_le_mul (hB₄ x) h3 (norm_nonneg _) hB₄0
  have hE2 := herr (fun x => F₁ x - c * Q x) (B₄ * (D₂ / k ^ (2 * N + 4) * μ)) (Λ * k ^ 4 * μ)
    (by positivity) (by positivity) hE1 (fun x hx => by
      rw [crossQuotient_sub_const]
      refine (norm_sub_le _ _).trans ((add_le_add (hL₁ x hx) (hL₂ x hx)).trans_eq ?_)
      ring) (fun x hx => by rw [hF₁0 x hx, hQ0 x hx, mul_zero, sub_zero])
  have hroot : √(B₄ * (D₂ / k ^ (2 * N + 4) * μ) * (Λ * k ^ 4 * μ)) =
      √(B₄ * D₂ * Λ) / k ^ N * μ := by
    have h3 : B₄ * (D₂ / k ^ (2 * N + 4) * μ) * (Λ * k ^ 4 * μ) =
        B₄ * D₂ * Λ * (μ / k ^ N) ^ 2 := by
      field_simp
      ring
    rw [h3, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  have hint : ∫ x, crossQuotient (fun x => F₁ x - c * Q x) x =
      (∫ x, crossQuotient F₁ x) - c * ∫ x, crossQuotient Q x := by
    simp only [crossQuotient_sub_const]
    rw [integral_sub (integrable_crossQuotient hF₁ hF₁0 hL₁) ((integrable_crossQuotient hQc hQ0
      (hq₁ κ hκ hκ₁ k hk)).const_mul c), integral_const_mul]
  rw [hroot, hint] at hE2
  rw [h.change P hPc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c * ∫ x, crossQuotient Q x) _).trans
    ((add_le_add hE2 (h₁ κ hκ hκ₁ k hk)).trans_eq ?_)
  simp only [μ]
  ring

end HearingTetrahedra.Wave.RowEvaluation
