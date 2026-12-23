import HearingTetrahedra.Wave.RowEvaluation.FluxMoment
import HearingTetrahedra.Wave.RowEvaluation.FreeWave

/-!
# The free half-wave at a section

At the section where a periodic ray is cut, the weight of the two marks is the difference of a
smooth step at their positions. After a short time the free half-wave of a cut-off plane wave
with this weight depends, up to rapid decay, only on the longitudinal position. It is an
integral over the displacement and over the frequency relative to the direction of the plane
wave, both near zero.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The short time kernel with a frequency cutoff `b`, relative to the plane wave with
direction `ν`, at the displacement `r`. -/
def shortKernel (b : V → ℂ) (ν : V) (s k : ℝ) (r : V) : ℂ :=
  ∫ w, wave k (⟪r, w⟫ + -(s * ‖ν - w‖)) * b w

/-- The short time kernel is small away from the origin. -/
theorem exists_shortKernel_decay {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : V → ℂ, ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball 0 (1 / 4) →
      ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : V) (s : ℝ), ‖ν‖ = 1 → |s| ≤ η → ∀ r : V, ρ ≤ ‖r‖ →
        ∀ k : ℝ, 0 < k → ‖shortKernel b ν s k r‖ ≤ C / (k * ‖r‖) ^ N := by
  obtain ⟨n, hn, hn1⟩ := exists_smooth_norm (V := V)
  obtain ⟨η, hη, hslope⟩ := exists_time_scale hn (half_pos hρ)
  refine ⟨η, hη, fun b hb hbs N => ?_⟩
  let U := V × ℝ
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := PeriodicTrace.exists_smooth_selector
    (isCompact_closedBall (0 : U) 1) (Metric.isOpen_ball (x := (0 : U)) (ε := 2)).isClosed_compl (by
      rw [disjoint_compl_right_iff_subset]
      exact Metric.closedBall_subset_ball (by norm_num))
  have hqs : tsupport q ⊆ Metric.ball 0 2 := by
    intro z hz
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (hq4 z h) hz
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : V) (1 / 4)).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  let G : V × U → ℂ := fun z => b z.1 * (q z.2 : ℂ)
  have hG : ContDiff ℝ ∞ G := (hb.comp contDiff_fst).mul
    (Complex.ofRealCLM.contDiff.comp (hq1.comp contDiff_snd))
  have hs : tsupport G ⊆ tsupport b ×ˢ tsupport q := by
    refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport b).prod (isClosed_tsupport q))
    exact ⟨subset_tsupport b fun h => hz (by simp [G, h]),
      subset_tsupport q fun h => hz (by simp [G, h])⟩
  obtain ⟨C, hC, h⟩ := exists_planeSum_decay (contDiff_momentPhase hn η) hG
    ((hbc.isCompact.prod hq2.isCompact).of_isClosed_subset (isClosed_tsupport _) hs)
    (half_pos hρ).le (half_lt_self hρ) (fun z hz e => by
      have h1 := mem_ball_zero_iff.mp (hbs (hs hz).1)
      have h2 := mem_ball_zero_iff.mp (hqs (hs hz).2)
      exact hslope z (by linarith) h2.le e) N
  refine ⟨C, hC, fun ν s hν hs r hr k hk => ?_⟩
  have hu : η * (s / η) = s := by field_simp
  have hq : q (ν, s / η) = 1 := (hq3 _ (by
    rw [mem_closedBall_zero_iff, Prod.norm_mk, hν, Real.norm_eq_abs, abs_div, abs_of_pos hη]
    exact max_le le_rfl ((div_le_one hη).mpr hs))).self_of_nhds
  refine (congrArg norm (integral_congr_ae (ae_of_all _ fun w => ?_))).trans_le
    (h r (ν, s / η) hr k hk)
  by_cases hw : w ∈ tsupport b
  · have h1 := mem_ball_zero_iff.mp (hbs hw)
    have h2 : 1 / 2 < ‖ν - w‖ := by
      have := norm_sub_norm_le ν w
      rw [hν] at this
      linarith
    simp only [G, momentPhase, hu, hq, (hn1 _ h2).self_of_nhds, Complex.ofReal_one, mul_one]
  · simp [G, image_eq_zero_of_notMem_tsupport hw]

/-- The short time kernel depends continuously on the displacement. -/
theorem continuous_shortKernel {b : V → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b)
    (ν : V) (s k : ℝ) : Continuous (shortKernel b ν s k) := by
  have h := continuous_planeSum (V := V) (U := Fin 0 → ℝ)
    (Φ := fun z => -(s * ‖ν - z.1‖)) (G := fun z => b z.1) (by fun_prop) (hb.comp continuous_fst)
    (HasCompactSupport.intro (hbc.isCompact.prod (isCompact_univ (X := Fin 0 → ℝ))) fun z hz =>
      image_eq_zero_of_notMem_tsupport (f := b) fun h => hz ⟨h, mem_univ _⟩) k
  exact h.comp (by fun_prop : Continuous fun r : V => (r, (0 : Fin 0 → ℝ)))

/-- The weight of the two marks as a function of the displacement and of the first mark. -/
def cutWeight (c : V → ℂ) (h : ℝ → ℝ) (p : V) (r x : V) : ℂ :=
  c (x + r) * ((h ⟪x, p⟫ - h (⟪x, p⟫ + ⟪r, p⟫) : ℝ) : ℂ)

private theorem exists_weight_decay {c : V → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (p : V) {K : Set V} (hK : IsCompact K) {R : ℝ} (hR : 0 < R)
    (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ w : V, R ≤ ‖w‖ → ∀ k : ℝ, 0 < k →
      ‖∫ r, wave k ⟪w, r⟫ * cutWeight c h p r x‖ ≤ C / (k * ‖w‖) ^ N := by
  obtain ⟨q, hq1, hq2, hq3, _⟩ := PeriodicTrace.exists_smooth_selector hK isClosed_empty
    (disjoint_empty K)
  let G : V × V → ℂ := fun z => cutWeight c h p z.1 z.2 * (q z.2 : ℂ)
  have hin : ContDiff ℝ ∞ fun z : V × V => ⟪z.2, p⟫ := ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  have hin' : ContDiff ℝ ∞ fun z : V × V => ⟪z.1, p⟫ :=
    ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  have hG : ContDiff ℝ ∞ G := ((hc.comp (by fun_prop)).mul (Complex.ofRealCLM.contDiff.comp
    ((hh.comp hin).sub (hh.comp (hin.add hin'))))).mul
      (Complex.ofRealCLM.contDiff.comp (hq1.comp contDiff_snd))
  have hGc : HasCompactSupport G := by
    apply HasCompactSupport.intro ((hcc.isCompact.prod hq2.isCompact).image
      (by fun_prop : Continuous fun z : V × V => (z.1 - z.2, z.2)))
    intro z hz
    by_contra h0
    refine hz ⟨(z.2 + z.1, z.2), ⟨subset_tsupport c fun h1 => h0 ?_,
      subset_tsupport q fun h1 => h0 ?_⟩, by simp⟩
    · simp [G, cutWeight, h1]
    · simp [G, h1]
  obtain ⟨C, hC, hd⟩ := exists_planeSum_decay (Φ := fun _ : V × V => (0 : ℝ)) contDiff_const hG hGc
    le_rfl hR (fun z _ e => by simp) N
  refine ⟨C, hC, fun x hx w hw k hk => ?_⟩
  have hq : q x = 1 := (hq3 x hx).self_of_nhds
  simpa [planeSum, G, hq] using hd w x hw k hk

/-- The plane wave factors out of the half-wave with the weight of the two marks. -/
private theorem freeWave_cut (c : V → ℂ) (h : ℝ → ℝ) (p ν x : V) (s : ℝ) {k : ℝ} (hk : 0 < k) :
    wave k (s - ⟪ν, x⟫) * freeWave s (fun y => c y * ((h ⟪x, p⟫ - h ⟪y, p⟫ : ℝ) : ℂ) *
      wave k ⟪ν, y⟫) x = ((k / (2 * Real.pi) : ℝ) : ℂ) ^ finrank ℝ V * (wave k s *
        ∫ w : V, wave k (-(s * ‖ν - w‖)) * ∫ r, wave k ⟪w, r⟫ * cutWeight c h p r x) := by
  rw [freeWave_plane (fun y => c y * ((h ⟪x, p⟫ - h ⟪y, p⟫ : ℝ) : ℂ)) s ν x hk]
  have h1 (w : V) : wave k (-⟪x, w⟫ - s * ‖ν - w‖) *
      apertureTransform (fun y => c y * ((h ⟪x, p⟫ - h ⟪y, p⟫ : ℝ) : ℂ)) k w =
        wave k (-(s * ‖ν - w‖)) * ∫ r, wave k ⟪w, r⟫ * cutWeight c h p r x := by
    have h2 : apertureTransform (fun y => c y * ((h ⟪x, p⟫ - h ⟪y, p⟫ : ℝ) : ℂ)) k w =
        wave k ⟪x, w⟫ * ∫ r, wave k ⟪w, r⟫ * cutWeight c h p r x := by
      rw [apertureTransform, ← integral_add_left_eq_self _ x, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      simp only [cutWeight, inner_add_left, inner_add_right, wave_add, real_inner_comm x w]
      ring
    rw [h2, ← mul_assoc, ← wave_add]
    congr 2
    ring
  simp only [h1]
  have h3 : wave k s = wave k (s - ⟪ν, x⟫) * wave k ⟪ν, x⟫ := by
    rw [← wave_add, sub_add_cancel]
  rw [h3]
  ring

/-- The free half-wave at a section. The outer aperture `c` is one at all displacements shorter
than `ρ` from the compact set `K`, and so is the aperture `C` of the displacements. -/
theorem exists_cut_kernel {c : V → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (p : V) {K : Set V} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    (hone : ∀ x ∈ K, ∀ r : V, ‖r‖ < ρ → c (x + r) = 1) {C : V → ℂ} (hC : Continuous C)
    (hCc : HasCompactSupport C) (hC1 : ∀ r : V, ‖r‖ < ρ → C r = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : V → ℂ, ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball 0 (1 / 4) →
      ∀ R : ℝ, 0 < R → (∀ w, ‖w‖ < R → b w = 1) → (∀ w, ‖1 - b w‖ ≤ 1) →
        ∀ N : ℕ, ∃ D : ℝ, ∀ (ν : V) (s : ℝ) (x : V), ‖ν‖ = 1 → |s| ≤ η → x ∈ K →
          ∀ k : ℝ, 1 ≤ k → ‖wave k (s - ⟪ν, x⟫) * freeWave s (fun y => c y *
            ((h ⟪x, p⟫ - h ⟪y, p⟫ : ℝ) : ℂ) * wave k ⟪ν, y⟫) x -
              ((k / (2 * Real.pi) : ℝ) : ℂ) ^ finrank ℝ V * (wave k s * ∫ r, C r *
                ((h ⟪x, p⟫ - h (⟪x, p⟫ + ⟪r, p⟫) : ℝ) : ℂ) * shortKernel b ν s k r)‖ ≤
                  D / k ^ N := by
  obtain ⟨η, hη, hshort⟩ := exists_shortKernel_decay (V := V) hρ
  refine ⟨η, hη, fun b hb hbs R hR hb1 hb2 N => ?_⟩
  let d := finrank ℝ V
  let n := N + d + 1
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : V) (1 / 4)).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  obtain ⟨C₁, hC₁, hd₁⟩ := hshort b hb hbs n
  obtain ⟨C₂, hC₂, hd₂⟩ := exists_weight_decay hc hcc hh p hK hR n
  have hbr : Integrable (fun w : V => (1 + ‖w‖) ^ (-(n : ℝ))) :=
    integrable_one_add_norm (by exact_mod_cast (by omega : d < n))
  let P : ℝ := ((1 + R) / R) ^ n
  let I : ℝ := ∫ w : V, (1 + ‖w‖) ^ (-(n : ℝ))
  have hI : 0 ≤ I := integral_nonneg fun w => by positivity
  -- the difference of the two apertures of the displacement
  let f : V × V → ℂ := fun z => cutWeight c h p z.1 z.2 -
    C z.1 * ((h ⟪z.2, p⟫ - h (⟪z.2, p⟫ + ⟪z.1, p⟫) : ℝ) : ℂ)
  have hcutc : Continuous fun z : V × V => cutWeight c h p z.1 z.2 := by
    unfold cutWeight
    exact (hc.continuous.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp
      ((hh.continuous.comp (by fun_prop)).sub (hh.continuous.comp (by fun_prop))))
  have hstepc : Continuous fun z : V × V =>
      C z.1 * ((h ⟪z.2, p⟫ - h (⟪z.2, p⟫ + ⟪z.1, p⟫) : ℝ) : ℂ) :=
    (hC.comp continuous_fst).mul (Complex.continuous_ofReal.comp
      ((hh.continuous.comp (by fun_prop)).sub (hh.continuous.comp (by fun_prop))))
  have hfc : Continuous f := hcutc.sub hstepc
  obtain ⟨B₁, hB₁⟩ := hcc.isCompact.isBounded.exists_norm_le
  obtain ⟨B₂, hB₂⟩ := hK.isBounded.exists_norm_le
  obtain ⟨B₃, hB₃⟩ := hCc.isCompact.isBounded.exists_norm_le
  let B := |B₁| + |B₂| + |B₃|
  have hBc : IsCompact (Metric.closedBall (0 : V) B) := isCompact_closedBall _ _
  have hcut0 (x : V) (hx : x ∈ K) (r : V) (hr : r ∉ Metric.closedBall (0 : V) B) :
      c (x + r) = 0 := by
    by_contra h0
    have h1 := hB₁ _ (subset_tsupport c h0)
    have h2 := hB₂ x hx
    refine hr (mem_closedBall_zero_iff.mpr ?_)
    calc ‖r‖ = ‖(x + r) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + r‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ B := by
        have := le_abs_self B₁
        have := le_abs_self B₂
        have := abs_nonneg B₃
        simp only [B]
        linarith
  have hC0 (r : V) (hr : r ∉ Metric.closedBall (0 : V) B) : C r = 0 := by
    by_contra h0
    have h1 := hB₃ _ (subset_tsupport C h0)
    refine hr (mem_closedBall_zero_iff.mpr ?_)
    have := le_abs_self B₃
    have := abs_nonneg B₁
    have := abs_nonneg B₂
    simp only [B]
    linarith
  obtain ⟨M, hM⟩ := (hBc.prod hK).exists_bound_of_continuousOn hfc.continuousOn
  let D := C₁ / ρ ^ n * |M| * volume.real (Metric.closedBall (0 : V) B)
  refine ⟨(1 / (2 * Real.pi)) ^ d * (C₂ * P * I + D), fun ν s x hν hs hx k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  let T : V → ℂ := fun w => ∫ r, wave k ⟪w, r⟫ * cutWeight c h p r x
  let g : V → ℂ := fun w => wave k (-(s * ‖ν - w‖))
  have hg : Continuous g := (contDiff_wave k).continuous.comp (by fun_prop)
  have hcx : Continuous fun r => cutWeight c h p r x := hcutc.comp (by fun_prop :
    Continuous fun r : V => (r, x))
  have hcxc : HasCompactSupport fun r => cutWeight c h p r x :=
    HasCompactSupport.intro hBc fun r hr => by simp [cutWeight, hcut0 x hx r hr]
  have hT : Continuous T := continuous_apertureTransform hcx hcxc k
  have htail (w : V) : ‖g w * ((1 - b w) * T w)‖ ≤ C₂ * P / k ^ n * (1 + ‖w‖) ^ (-(n : ℝ)) := by
    rw [norm_mul, norm_wave, one_mul, norm_mul]
    by_cases hw : ‖w‖ < R
    · rw [hb1 w hw, sub_self, norm_zero, zero_mul]
      positivity
    have hw' : R ≤ ‖w‖ := not_lt.mp hw
    calc ‖1 - b w‖ * ‖T w‖ ≤ 1 * (C₂ / (k * ‖w‖) ^ n) :=
          mul_le_mul (hb2 w) (hd₂ x hx w hw' k hk0) (norm_nonneg _) zero_le_one
      _ = C₂ / k ^ n * (1 / ‖w‖ ^ n) := by
          rw [mul_pow, one_mul, div_mul_div_comm, mul_one]
      _ ≤ C₂ / k ^ n * (P * (1 + ‖w‖) ^ (-(n : ℝ))) :=
          mul_le_mul_of_nonneg_left (inv_pow_le hR hw' n) (by positivity)
      _ = _ := by ring
  have hi2 : Integrable fun w => g w * ((1 - b w) * T w) :=
    (hbr.const_mul (C₂ * P / k ^ n)).mono'
      (hg.mul ((continuous_const.sub hb.continuous).mul hT)).aestronglyMeasurable
      (ae_of_all _ htail)
  have hi1 : Integrable fun w => g w * (b w * T w) :=
    (hg.mul (hb.continuous.mul hT)).integrable_of_hasCompactSupport hbc.mul_right.mul_left
  have hsplit : ∫ w, g w * T w =
      (∫ w, g w * (b w * T w)) + ∫ w, g w * ((1 - b w) * T w) := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    ring
  have hswap : ∫ w, g w * (b w * T w) = ∫ r, cutWeight c h p r x * shortKernel b ν s k r := by
    have hcont : Continuous fun z : V × V => cutWeight c h p z.1 x *
        (wave k (⟪z.1, z.2⟫ + -(s * ‖ν - z.2‖)) * b z.2) :=
      (hcx.comp continuous_fst).mul (((contDiff_wave k).continuous.comp
        ((Continuous.inner continuous_fst continuous_snd).add (by fun_prop))).mul
          (hb.continuous.comp continuous_snd))
    have hcomp : HasCompactSupport fun z : V × V => cutWeight c h p z.1 x *
        (wave k (⟪z.1, z.2⟫ + -(s * ‖ν - z.2‖)) * b z.2) := by
      apply HasCompactSupport.intro (hBc.prod hbc.isCompact)
      intro z hz
      by_cases h0 : z.1 ∈ Metric.closedBall (0 : V) B
      · have h1 : z.2 ∉ tsupport b := fun h2 => hz ⟨h0, h2⟩
        simp [image_eq_zero_of_notMem_tsupport h1]
      · simp [cutWeight, hcut0 x hx _ h0]
    have h0 : Integrable (fun z : V × V => cutWeight c h p z.1 x *
        (wave k (⟪z.1, z.2⟫ + -(s * ‖ν - z.2‖)) * b z.2))
        ((volume : Measure V).prod volume) := hcont.integrable_of_hasCompactSupport hcomp
    have h1 := integral_integral_swap (f := fun (r w : V) => cutWeight c h p r x *
      (wave k (⟪r, w⟫ + -(s * ‖ν - w‖)) * b w)) h0
    simp only [integral_const_mul] at h1
    refine Eq.trans ?_ h1.symm
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [g, T]
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [wave_add, real_inner_comm r w]
    ring
  have hS := continuous_shortKernel hb.continuous hbc ν s k
  have hj1 : Integrable fun r => cutWeight c h p r x * shortKernel b ν s k r :=
    (hcx.mul hS).integrable_of_hasCompactSupport hcxc.mul_right
  have hj2 : Integrable fun r => C r * ((h ⟪x, p⟫ - h (⟪x, p⟫ + ⟪r, p⟫) : ℝ) : ℂ) *
      shortKernel b ν s k r :=
    ((hstepc.comp (by fun_prop : Continuous fun r : V => (r, x))).mul
      hS).integrable_of_hasCompactSupport (hCc.mul_right.mul_right)
  have hnear : ‖(∫ r, cutWeight c h p r x * shortKernel b ν s k r) - ∫ r, C r *
      ((h ⟪x, p⟫ - h (⟪x, p⟫ + ⟪r, p⟫) : ℝ) : ℂ) * shortKernel b ν s k r‖ ≤ D / k ^ n := by
    rw [← integral_sub hj1 hj2]
    have h1 (r : V) : cutWeight c h p r x * shortKernel b ν s k r - C r *
        ((h ⟪x, p⟫ - h (⟪x, p⟫ + ⟪r, p⟫) : ℝ) : ℂ) * shortKernel b ν s k r =
          f (r, x) * shortKernel b ν s k r := by
      simp only [f]
      ring
    simp only [h1]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : V) B)
      fun r hr => by simp [f, cutWeight, hcut0 x hx r hr, hC0 r hr]]
    refine (norm_setIntegral_le_of_norm_le_const (C := |M| * (C₁ / (k * ρ) ^ n))
      hBc.measure_lt_top fun r hr => ?_).trans_eq ?_
    · rw [norm_mul]
      by_cases hr' : ‖r‖ < ρ
      · have h2 : f (r, x) = 0 := by simp [f, cutWeight, hone x hx r hr', hC1 r hr']
        rw [h2, norm_zero, zero_mul]
        positivity
      · refine mul_le_mul ((hM (r, x) ⟨hr, hx⟩).trans (le_abs_self _))
          ((hd₁ ν s hν hs r (not_lt.mp hr') k hk0).trans ?_) (norm_nonneg _) (abs_nonneg _)
        exact div_le_div_of_nonneg_left hC₁ (by positivity)
          (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (not_lt.mp hr') hk0.le) n)
    · simp only [D]
      rw [mul_pow]
      field_simp
  have htail' : ‖∫ w, g w * ((1 - b w) * T w)‖ ≤ C₂ * P * I / k ^ n := by
    refine ((norm_integral_le_of_norm_le (hbr.const_mul _) (ae_of_all _ htail)).trans_eq
      (integral_const_mul _ _)).trans_eq ?_
    simp only [I]
    ring
  rw [freeWave_cut c h p ν x s hk0, ← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_wave, one_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hall : ‖(∫ w, g w * T w) - ∫ r, C r *
      ((h ⟪x, p⟫ - h (⟪x, p⟫ + ⟪r, p⟫) : ℝ) : ℂ) * shortKernel b ν s k r‖ ≤
        (C₂ * P * I + D) / k ^ n := by
    rw [hsplit, hswap, add_sub_right_comm, add_comm (C₂ * P * I), add_div]
    exact (norm_add_le _ _).trans (add_le_add hnear htail')
  refine (mul_le_mul_of_nonneg_left hall (by positivity)).trans ?_
  have hD : 0 ≤ D := by positivity
  have h5 : (k / (2 * Real.pi)) ^ d * ((C₂ * P * I + D) / k ^ n) =
      (1 / (2 * Real.pi)) ^ d * (C₂ * P * I + D) / k ^ (N + 1) := by
    simp only [n]
    rw [div_pow, div_pow, one_pow, show N + d + 1 = d + (N + 1) by omega, pow_add]
    field_simp
  change (k / (2 * Real.pi)) ^ d * _ ≤ _
  rw [h5]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hk (by omega))

end HearingTetrahedra.Wave.RowEvaluation
