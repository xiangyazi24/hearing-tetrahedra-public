import HearingTetrahedra.Wave.RowEvaluation.FreeTransport

/-!
# The free half-wave group on a cut-off plane wave

The free half-wave group is the Fourier multiplier `exp (-i s ‖ξ‖)`. Applied to a plane wave of
frequency `k` with an aperture that is one on a ball, it gives the transported plane wave up to
every power of `k`, uniformly.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The free half-wave group at time `s`. -/
def freeWave (s : ℝ) (f : V → ℂ) (x : V) : ℂ :=
  (((2 * Real.pi) ^ finrank ℝ V : ℝ) : ℂ)⁻¹ *
    ∫ ξ : V, wave 1 (⟪ξ, x⟫ - ‖ξ‖ * s) * ∫ y, wave 1 (-⟪ξ, y⟫) * f y

/-- The transform of the aperture at the scaled frequency `k w`. -/
def apertureTransform (c : V → ℂ) (k : ℝ) (w : V) : ℂ := ∫ y, wave k ⟪w, y⟫ * c y

/-- The transform of the aperture is continuous. -/
theorem continuous_apertureTransform {c : V → ℂ} (hc : Continuous c) (hs : HasCompactSupport c)
    (k : ℝ) : Continuous (apertureTransform c k) := by
  have he : apertureTransform c k = fun w => ∫ y in tsupport c, wave k ⟪w, y⟫ * c y := by
    funext w
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  rw [he]
  refine continuous_parametric_integral_of_continuous ?_ hs.isCompact
  exact ((contDiff_wave k).continuous.comp (Continuous.inner (by fun_prop) (by fun_prop))).mul
    (hc.comp (by fun_prop))

/-- The transform of a smooth aperture decays rapidly away from the origin. -/
theorem exists_aperture_decay {c : V → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c)
    {R : ℝ} (hR : 0 < R) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : V, R ≤ ‖w‖ → ∀ k : ℝ, 0 < k →
      ‖apertureTransform c k w‖ ≤ C / (k * ‖w‖) ^ N := by
  let U := Fin 0 → ℝ
  let G : V × U → ℂ := fun z => c z.1
  have hG : ContDiff ℝ ∞ G := hc.comp contDiff_fst
  have hGs : HasCompactSupport G := by
    apply HasCompactSupport.intro (hs.isCompact.prod (isCompact_univ (X := U)))
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (f := c) fun h => hz ⟨h, mem_univ _⟩
  obtain ⟨C, hC, h⟩ := exists_planeSum_decay (Φ := fun _ : V × U => (0 : ℝ)) contDiff_const hG hGs
    le_rfl hR (fun z _ e => by simp) N
  refine ⟨C, hC, fun w hw k hk => ?_⟩
  simpa [planeSum, G, apertureTransform] using h w 0 hw k hk

/-- The half-wave of a cut-off plane wave in the scaled frequency relative to `ν`. -/
theorem freeWave_plane (c : V → ℂ) (s : ℝ) (ν x : V) {k : ℝ} (hk : 0 < k) :
    freeWave s (fun y => c y * wave k ⟪ν, y⟫) x =
      ((k / (2 * Real.pi) : ℝ) : ℂ) ^ finrank ℝ V * (wave k ⟪ν, x⟫ *
        ∫ w : V, wave k (-⟪x, w⟫ - s * ‖ν - w‖) * apertureTransform c k w) := by
  let F : V → ℂ := fun ξ => wave 1 (⟪ξ, x⟫ - ‖ξ‖ * s) *
    ∫ y, wave 1 (-⟪ξ, y⟫) * (c y * wave k ⟪ν, y⟫)
  have h1 : ∫ w : V, F (k • (ν - w)) = |(k ^ finrank ℝ V)⁻¹| • ∫ ξ, F ξ := by
    rw [integral_sub_left_eq_self (fun w => F (k • w)) volume ν, Measure.integral_comp_smul]
  have h2 (w : V) : F (k • (ν - w)) = wave k ⟪ν, x⟫ *
      (wave k (-⟪x, w⟫ - s * ‖ν - w‖) * apertureTransform c k w) := by
    have h3 : ∫ y, wave 1 (-⟪k • (ν - w), y⟫) * (c y * wave k ⟪ν, y⟫) =
        apertureTransform c k w := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have h4 : wave k ⟪w, y⟫ = wave 1 (-⟪k • (ν - w), y⟫) * wave k ⟪ν, y⟫ := by
        simp only [wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
        rw [real_inner_smul_left, inner_sub_left]
        ring_nf
      simp only [h4]
      ring
    simp only [F, h3]
    rw [← mul_assoc]
    congr 1
    simp only [wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    rw [real_inner_smul_left, inner_sub_left, norm_smul, Real.norm_of_nonneg hk.le,
      real_inner_comm x w]
    ring_nf
  have hkd : 0 < k ^ finrank ℝ V := by positivity
  have h5 : ∫ ξ, F ξ = ((k ^ finrank ℝ V : ℝ) : ℂ) * ∫ w : V, F (k • (ν - w)) := by
    rw [h1, abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hkd.ne', Complex.ofReal_one, one_mul]
  change (((2 * Real.pi) ^ finrank ℝ V : ℝ) : ℂ)⁻¹ * ∫ ξ, F ξ = _
  rw [h5]
  simp only [h2]
  rw [integral_const_mul]
  push_cast
  rw [div_pow]
  ring

/-- Transport of a cut-off plane wave by the free half-wave group. The aperture `c` is one
on the ball of radius `R` about the origin; the point `x` comes from the ball of radius
`r < R`. -/
theorem exists_freeWave_bound {c : V → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c)
    {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) (hone : ∀ y, ‖y‖ < R → c y = 1) (S : ℝ) (N : ℕ) :
    ∃ D : ℝ, ∀ (ν : V) (s : ℝ) (x : V), ‖ν‖ = 1 → |s| ≤ S → ‖x - s • ν‖ ≤ r → ∀ k : ℝ, 1 ≤ k →
      ‖freeWave s (fun y => c y * wave k ⟪ν, y⟫) x - wave k (⟪ν, x⟫ - s)‖ ≤ D / k ^ N := by
  let d := finrank ℝ V
  obtain ⟨ε, hε, -, hmatch⟩ := exists_transport_matching (V := V) hr hR S
  let B : ContDiffBump (0 : V) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let b : V → ℂ := fun w => (B w : ℂ)
  have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp B.contDiff
  have hbs : tsupport b ⊆ Metric.ball 0 ε := by
    have h1 : tsupport b ⊆ tsupport B := closure_mono fun w hw h => hw (by simp [b, h])
    refine h1.trans ?_
    rw [B.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : V) ε).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  have hb0 : b 0 = 1 := by simp [b, B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)]
  obtain ⟨D, hD⟩ := hmatch b hb hbs hb0 c hc.continuous hs hone (N + d)
  let n := N + d + 1
  obtain ⟨C, hC, hdecay⟩ := exists_aperture_decay hc hs (R := ε / 4) (by positivity) n
  have hbr : Integrable (fun w : V => (1 + ‖w‖) ^ (-(n : ℝ))) :=
    integrable_one_add_norm (by exact_mod_cast (by omega : d < n))
  let P : ℝ := ((1 + ε / 4) / (ε / 4)) ^ n
  let I : ℝ := ∫ w : V, (1 + ‖w‖) ^ (-(n : ℝ))
  refine ⟨(1 / (2 * Real.pi)) ^ d * (D + C * P * I), fun ν s x hν hsS hx k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  let g : V → ℂ := fun w => wave k (-⟪x, w⟫ - s * ‖ν - w‖)
  have hg : Continuous g := (contDiff_wave k).continuous.comp (by fun_prop)
  have hT := continuous_apertureTransform hc.continuous hs k
  have htail (w : V) : ‖g w * ((1 - b w) * apertureTransform c k w)‖ ≤
      C * P / k ^ n * (1 + ‖w‖) ^ (-(n : ℝ)) := by
    rw [norm_mul, norm_wave, one_mul, norm_mul]
    by_cases hw : ‖w‖ ≤ ε / 4
    · have h1 : b w = 1 := by
        simp only [b]
        rw [B.one_of_mem_closedBall (by simpa using hw), Complex.ofReal_one]
      rw [h1, sub_self, norm_zero, zero_mul]
      positivity
    have hw' : ε / 4 ≤ ‖w‖ := (not_le.mp hw).le
    have h1 : ‖1 - b w‖ ≤ 1 := by
      have : (1 : ℂ) - b w = ((1 - B w : ℝ) : ℂ) := by simp [b]
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith [B.le_one (x := w)])]
      linarith [B.nonneg (x := w)]
    calc ‖1 - b w‖ * ‖apertureTransform c k w‖ ≤ 1 * (C / (k * ‖w‖) ^ n) :=
          mul_le_mul h1 (hdecay w hw' k hk0) (norm_nonneg _) zero_le_one
      _ = C / k ^ n * (1 / ‖w‖ ^ n) := by
          rw [mul_pow, one_mul, div_mul_div_comm, mul_one]
      _ ≤ C / k ^ n * (P * (1 + ‖w‖) ^ (-(n : ℝ))) :=
          mul_le_mul_of_nonneg_left (inv_pow_le (by positivity) hw' n) (by positivity)
      _ = _ := by ring
  have hi2 : Integrable fun w => g w * ((1 - b w) * apertureTransform c k w) :=
    (hbr.const_mul (C * P / k ^ n)).mono'
      (hg.mul ((continuous_const.sub hb.continuous).mul hT)).aestronglyMeasurable
      (ae_of_all _ htail)
  have hi1 : Integrable fun w => g w * (b w * apertureTransform c k w) :=
    (hg.mul (hb.continuous.mul hT)).integrable_of_hasCompactSupport hbc.mul_right.mul_left
  have hsplit : ∫ w, g w * apertureTransform c k w =
      (∫ w, g w * (b w * apertureTransform c k w)) +
        ∫ w, g w * ((1 - b w) * apertureTransform c k w) := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    ring
  have hswap : ∫ w, g w * (b w * apertureTransform c k w) =
      ∫ y, c y * ∫ w, wave k (⟪y, w⟫ + (-⟪x, w⟫ - s * ‖ν - w‖)) * b w := by
    have hcont : Continuous fun z : V × V => c z.1 *
        (wave k (⟪z.1, z.2⟫ + (-⟪x, z.2⟫ - s * ‖ν - z.2‖)) * b z.2) :=
      (hc.continuous.comp continuous_fst).mul (((contDiff_wave k).continuous.comp
        ((Continuous.inner continuous_fst continuous_snd).add (by fun_prop))).mul
          (hb.continuous.comp continuous_snd))
    have hcomp : HasCompactSupport fun z : V × V => c z.1 *
        (wave k (⟪z.1, z.2⟫ + (-⟪x, z.2⟫ - s * ‖ν - z.2‖)) * b z.2) := by
      apply HasCompactSupport.intro (hs.isCompact.prod hbc.isCompact)
      intro z hz
      by_cases h : z.1 ∈ tsupport c
      · have h1 : z.2 ∉ tsupport b := fun h2 => hz ⟨h, h2⟩
        simp [image_eq_zero_of_notMem_tsupport h1]
      · simp [image_eq_zero_of_notMem_tsupport h]
    have h0 : Integrable (fun z : V × V => c z.1 *
        (wave k (⟪z.1, z.2⟫ + (-⟪x, z.2⟫ - s * ‖ν - z.2‖)) * b z.2))
        ((volume : Measure V).prod volume) := hcont.integrable_of_hasCompactSupport hcomp
    have h1 := integral_integral_swap (f := fun (y w : V) => c y *
      (wave k (⟪y, w⟫ + (-⟪x, w⟫ - s * ‖ν - w‖)) * b w)) h0
    simp only [integral_const_mul] at h1
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [g, apertureTransform]
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [wave_add, real_inner_comm y w]
    ring
  have hmain := hD ν s x hν hsS hx k hk
  have htail' : ‖∫ w, g w * ((1 - b w) * apertureTransform c k w)‖ ≤ C * P / k ^ n * I :=
    (norm_integral_le_of_norm_le (hbr.const_mul _) (ae_of_all _ htail)).trans_eq
      (integral_const_mul _ _)
  have hkn : C * P / k ^ n * I ≤ C * P * I / k ^ (N + d) := by
    have hI : 0 ≤ I := integral_nonneg fun w => by positivity
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hk (by omega))
  have hcancel : ((k / (2 * Real.pi) : ℝ) : ℂ) ^ d * ((2 * Real.pi / k : ℝ) : ℂ) ^ d = 1 := by
    rw [← mul_pow, ← Complex.ofReal_mul]
    have : k / (2 * Real.pi) * (2 * Real.pi / k) = 1 := by field_simp
    rw [this, Complex.ofReal_one, one_pow]
  have hphase : wave k (⟪ν, x⟫ - s) = ((k / (2 * Real.pi) : ℝ) : ℂ) ^ d * (wave k ⟪ν, x⟫ *
      (((2 * Real.pi / k : ℝ) : ℂ) ^ d * wave k (-s))) := by
    rw [sub_eq_add_neg, wave_add]
    linear_combination (-(wave k ⟪ν, x⟫ * wave k (-s))) * hcancel
  rw [freeWave_plane c s ν x hk0, hphase, ← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_wave,
    one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hall : ‖(∫ w, g w * apertureTransform c k w) -
      ((2 * Real.pi / k : ℝ) : ℂ) ^ d * wave k (-s)‖ ≤ (D + C * P * I) / k ^ (N + d) := by
    rw [hsplit, hswap, add_sub_right_comm, add_div]
    exact (norm_add_le _ _).trans (add_le_add hmain (htail'.trans hkn))
  refine (mul_le_mul_of_nonneg_left hall (by positivity)).trans_eq ?_
  change (k / (2 * Real.pi)) ^ d * _ = _
  rw [div_pow, div_pow, one_pow, pow_add]
  field_simp

end HearingTetrahedra.Wave.RowEvaluation
