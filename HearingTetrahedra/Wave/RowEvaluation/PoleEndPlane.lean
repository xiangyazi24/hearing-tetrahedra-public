import HearingTetrahedra.Wave.RowEvaluation.PoleEndCross

/-!
# The hyperplane of the pole at the end of a glide band

On the hyperplane of the pole the phase does not depend on the position across the band. The
base integral of the plane waves of the hyperplane is the integral of the transverse profile
times the value of a section with one transverse frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.Wave.PoleMoment

namespace HearingTetrahedra.Wave.RowEvaluation

variable {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} {ν ξ : Dir → Point} {m : Dir → ℝ}
  {τ : ℝ} {n : Dir → ℂ} {q : ℝ × ℝ → ℂ} {S S' : Point ≃ₗᵢ[ℝ] Point} {χ : Plane × ℝ → Dir}
  {H : Plane × ℝ → ℂ} {K : ℝ × ℝ → ℂ} {Ψ ζ : Plane × ℝ → ℝ} {ε : ℝ} {b : Point → ℝ}
  {α β l : ℝ → ℝ} {C g : Point → ℝ} {f : ℝ → ℝ}

/-- The integral over the marks at the short time `s` on the hyperplane of the pole. -/
def planeWave (β l : ℝ → ℝ) (C g : Point → ℝ) (f : ℝ → ℝ) (p : Point) (ξ : Dir → Point)
    (χ : Plane × ℝ → Dir) (K : ℝ × ℝ → ℂ) (Ψ ζ : Plane × ℝ → ℝ) (k s : ℝ) (y : ℝ × ℝ) : ℂ :=
  wave k (Ψ (planeSlice y)) * K y * cutAmplitude (fun t => (β t : ℂ)) (fun t => (l t : ℂ))
    (fun r => (C r : ℂ)) f p (fun w => (g w : ℂ)) (fun y => ζ (planeSlice y))
      (fun y => ξ (χ (planeSlice y))) s k y

/-- The order of the integrals over the time and over a compact set of parameters. -/
theorem integral_exchange (W : ℝ → ℝ × ℝ → ℂ) (hW : Continuous fun z : ℝ × (ℝ × ℝ) => W z.1 z.2)
    {T : Set (ℝ × ℝ)} (hT : IsCompact T) (h0 : ∀ s, ∀ y ∉ T, W s y = 0) {κ : ℝ → ℂ}
    (hκ : Continuous κ) (hκc : HasCompactSupport κ) (k : ℝ) :
    (Continuous fun s => ∫ y, W s y) ∧
      ∫ y, ∫ s, κ s * (wave k s * W s y) = ∫ s, κ s * (wave k s * ∫ y, W s y) := by
  constructor
  · have h1 : (fun s => ∫ y, W s y) = fun s => ∫ y in T, W s y := funext fun s =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => h0 s y hy).symm
    rw [h1]
    exact continuous_parametric_integral_of_continuous hW hT
  let G : (ℝ × ℝ) × ℝ → ℂ := fun z => κ z.2 * (wave k z.2 * W z.2 z.1)
  have hG : Continuous G := (hκ.comp continuous_snd).mul
    (((contDiff_wave k).continuous.comp continuous_snd).mul
      (hW.comp (continuous_snd.prodMk continuous_fst)))
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.intro (hT.prod hκc.isCompact) fun z hz => ?_
    by_contra h2
    refine hz ⟨?_, subset_tsupport κ fun h1 => h2 (by simp [G, h1])⟩
    by_contra h1
    exact h2 (by simp [G, h0 _ _ h1])
  have hi : Integrable G ((volume : Measure (ℝ × ℝ)).prod volume) :=
    hG.integrable_of_hasCompactSupport hGc
  rw [integral_integral_swap (f := fun y s => G (y, s)) hi]
  simp only [G, integral_const_mul]

section

variable (h : PoleEndChart o p₀ ν ξ m τ n q S S' χ H K Ψ ζ ε)
  (hm : PoleEndMarks o p₀ b α β l C g f)

include h hm

omit h in
/-- The integral over the marks as a product of the transform of the aperture along the normal
and the integral over the other variables. -/
theorem planeWave_eq (k s : ℝ) (y : ℝ × ℝ) : planeWave β l C g f (o 0) ξ χ K Ψ ζ k s y =
    wave k (Ψ (planeSlice y)) * K y * (apertureTransform (fun t => (β t : ℂ)) k y.1 *
      innerAmplitude (fun t => (l t : ℂ)) (fun r => (C r : ℂ)) f (o 0) (fun w => (g w : ℂ))
        (fun y => ζ (planeSlice y)) (fun y => ξ (χ (planeSlice y))) s k y) := by
  have hk := hm.marks
  rw [planeWave, cutAmplitude_eq hk.line.continuous hk.line_compact hk.shift.continuous
    hk.shift_compact hk.step.continuous (o 0) hk.freq.continuous hk.freq_compact]

/-- The integral over the marks is jointly continuous. -/
theorem continuous_planeWave (k : ℝ) :
    Continuous fun z : ℝ × (ℝ × ℝ) => planeWave β l C g f (o 0) ξ χ K Ψ ζ k z.1 z.2 := by
  have hs := h.plane
  have hk := hm.marks
  obtain ⟨hβ, hβc⟩ := hm.complex_normal
  have h1 : Continuous fun z : ℝ × (ℝ × ℝ) => wave k (Ψ (planeSlice z.2)) * K z.2 :=
    (((contDiff_wave k).continuous.comp hs.length.continuous).mul
      hs.density.continuous).comp continuous_snd
  have h2 : Continuous fun z : ℝ × (ℝ × ℝ) => apertureTransform (fun t => (β t : ℂ)) k z.2.1 :=
    (continuous_apertureTransform hβ.continuous hβc k).comp (continuous_fst.comp continuous_snd)
  have h3 := continuous_innerAmplitude_joint hk.line.continuous hk.line_compact
    hk.shift.continuous hk.shift_compact hk.step.continuous (o 0) hk.freq.continuous
    hk.freq_compact hs.slope.continuous hs.dir.continuous k
  simp only [planeWave_eq hm]
  exact h1.mul (h2.mul h3)

omit h hm in
/-- The integral over the marks vanishes outside the support of the density. -/
theorem planeWave_eq_zero (k s : ℝ) {y : ℝ × ℝ} (hy : K y = 0) :
    planeWave β l C g f (o 0) ξ χ K Ψ ζ k s y = 0 := by
  rw [planeWave, hy, mul_zero, zero_mul]

/-- The kernel of the short gap at a direction of the hyperplane, times the density. -/
theorem mul_kernel_plane {κ : ℝ → ℂ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) (k : ℝ)
    (y : ℝ × ℝ) : K y * kernelResponse (frameAperture o p₀ (crossAperture α β) l)
      (fun r => (C r : ℂ)) f p₀ (o 0) (fun w => (g w : ℂ)) ξ (exchangedShift ν m) κ k
        (χ (planeSlice y)) = ((∫ t, α t : ℝ) : ℂ) *
          ∫ s, κ s * (wave k s * planeWave β l C g f (o 0) ξ χ K Ψ ζ k s y) := by
  by_cases hy : K y = 0
  · simp [planeWave_eq_zero, hy]
  rw [hm.kernel_chart h.incoming (contDiff_exchangedShift h.outgoing h.shift) hκ hκc k
    (planeSlice y) fun y' t => by rw [dirPhase_exchanged]; exact h.plane_phase y hy y' t,
      ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  beta_reduce
  rw [planeWave_eq hm, apertureTransform_cross_plane]
  simp only [innerAmplitude]
  ring

/-- **The kernel of the short gap on the hyperplane of the pole**, integrated against the
density. -/
theorem PoleEndChart.integral_plane_kernel {κ : ℝ → ℂ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) (k : ℝ) :
    (Continuous fun s => ∫ y, planeWave β l C g f (o 0) ξ χ K Ψ ζ k s y) ∧
      ∫ y, K y * kernelResponse (frameAperture o p₀ (crossAperture α β) l) (fun r => (C r : ℂ)) f p₀
        (o 0) (fun w => (g w : ℂ)) ξ (exchangedShift ν m) κ k (χ (planeSlice y)) =
          ((∫ t, α t : ℝ) : ℂ) * ∫ s, κ s * (wave k s *
            ∫ y, planeWave β l C g f (o 0) ξ χ K Ψ ζ k s y) := by
  obtain ⟨h1, h2⟩ := integral_exchange (planeWave β l C g f (o 0) ξ χ K Ψ ζ k)
    (continuous_planeWave h hm k) h.plane.compact.isCompact
      (fun s y hy => planeWave_eq_zero k s (image_eq_zero_of_notMem_tsupport hy)) hκ hκc k
  refine ⟨h1, ?_⟩
  rw [← h2, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (mul_kernel_plane h hm hκ hκc k))

end

/-- **The integral over the hyperplane at the end of a band.** -/
theorem PoleEndChart.exists_plane_value (h : PoleEndChart o p₀ ν ξ m τ n q S S' χ H K Ψ ζ ε)
    (hm : PoleEndMarks o p₀ b α β l C g f) (e : Point ≃ᵃⁱ[ℝ] Point) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ κ : ℝ → ℂ, Continuous κ →
      tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k → ∀ P : Dir → ℂ,
        P = planeResponse e (frameAperture o p₀ (crossAperture α β) l) (fun y => (b y : ℂ)) f p₀
          (o 0) ξ (exchangedShift ν m) κ k →
        ‖(∫ y, q y * P (polePlane τ y)) -
          ((2 * Real.pi / k : ℝ) : ℂ) * ((∫ s : ℝ, (s : ℂ) * κ s) * (((∫ t, α t : ℝ) : ℂ) *
            ∫ u : ℝ, wave k (Ψ (0, u)) * (K (0, u) *
              ((⟪ξ (χ (0, u)), o 0⟫ : ℝ) : ℂ))))‖ ≤ D / k ^ N * ∫ s, ‖κ s‖ := by
  have hM := contDiff_exchangedShift h.outgoing h.shift
  have hs := h.plane
  have hk := hm.marks
  obtain ⟨hc, hcc⟩ := hm.frame_facts
  obtain ⟨hβ, hβc⟩ := hm.complex_normal
  obtain ⟨R, hR, hone⟩ := hm.cross_one
  have hbc : HasCompactSupport fun y => (b y : ℂ) :=
    hm.base_compact.comp_left (g := Complex.ofReal) rfl
  have hbs : ContDiff ℝ ∞ fun y => (b y : ℂ) := Complex.ofRealCLM.contDiff.comp hm.base_smooth
  obtain ⟨η₁, hη₁, hflux⟩ := hs.exists_flux hk h.pole.radius h.unit_near
    (fun u hu => by simpa only [planeSlice_zero] using h.slope_near u hu) hβ hβc hR
    (fun t ht => by rw [(hone t ht).2, Complex.ofReal_one])
  obtain ⟨η₂, hη₂, hker⟩ := hm.exists_kernel h.incoming hM e
  obtain ⟨B, hB⟩ := hs.density.continuous.bounded_above_of_compact_support hs.compact
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun N => ?_⟩
  obtain ⟨D₁, hD₁, h₁⟩ := hflux (N + 1 + 3)
  obtain ⟨D₂, hD₂, h₂⟩ := hker N
  let V := volume.real (tsupport K)
  refine ⟨B * D₂ * V + ‖((∫ t, α t : ℝ) : ℂ)‖ * (2 * Real.pi * D₁), by positivity,
    fun κ hκ hκs k hk1 P hPe => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk1
  have hκ₁ : tsupport κ ⊆ Icc (-η₁) η₁ :=
    hκs.trans (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hκ₂ : tsupport κ ⊆ Icc (-η₂) η₂ :=
    hκs.trans (Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  let μ := ∫ s, ‖κ s‖
  have hμ : 0 ≤ μ := integral_nonneg fun s => norm_nonneg _
  have hPc : Continuous P := by
    rw [hPe]
    exact continuous_planeResponse e hc.continuous hcc hbs hbc hk.step p₀ (o 0) h.incoming hM
      hκ hκc hk1
  let c : ℂ := ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3
  let Q : Dir → ℂ := kernelResponse (frameAperture o p₀ (crossAperture α β) l)
    (fun r => (C r : ℂ)) f p₀ (o 0) (fun w => (g w : ℂ)) ξ (exchangedShift ν m) κ k
  have hQc : Continuous Q := continuous_kernelResponse hc.continuous hcc h.incoming hM
    hk.shift.continuous hk.shift_compact hk.step.continuous p₀ (o 0) hk.freq.continuous
      hk.freq_compact hκ hκc k
  have hj : Continuous fun y : ℝ × ℝ => χ (planeSlice y) :=
    h.chart.continuous.comp planeSlice.continuous
  have hi {F : Dir → ℂ} (hF : Continuous F) : Integrable fun y => K y * F (χ (planeSlice y)) :=
    (hs.density.continuous.mul (hF.comp hj)).integrable_of_hasCompactSupport hs.compact.mul_right
  obtain ⟨hAc, hAe⟩ := h.integral_plane_kernel hm hκ hκc k
  change ∫ y, K y * Q (χ (planeSlice y)) = _ at hAe
  have e₁ : ‖(∫ y, K y * P (χ (planeSlice y))) - c * ∫ y, K y * Q (χ (planeSlice y))‖ ≤
      B * (D₂ / k ^ N * μ) * V := by
    rw [← integral_const_mul, ← integral_sub (hi hPc) ((hi hQc).const_mul c),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport K) fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport hy]; ring]
    refine norm_setIntegral_le_of_norm_le_const hs.compact.isCompact.measure_lt_top fun y _ => ?_
    by_cases hy : K y = 0
    · rw [hy, zero_mul, zero_mul, mul_zero, sub_zero, norm_zero]
      positivity
    have h3 := h₂ κ hκ hκ₂ k hk1 _ (hs.unit y hy)
    rw [← hPe] at h3
    have h4 (u v w : ℂ) : u * v - c * (u * w) = u * (v - c * w) := by ring
    rw [h4, norm_mul]
    exact mul_le_mul (hB y) h3 (norm_nonneg _) hB0
  let A : ℝ → ℂ := fun s => ∫ y, planeWave β l C g f (o 0) ξ χ K Ψ ζ k s y
  let I : ℂ := ∫ u : ℝ, wave k (Ψ (0, u)) * (K (0, u) * ((⟪ξ (χ (0, u)), o 0⟫ : ℝ) : ℂ))
  let a : ℂ := ((2 * Real.pi / k : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have han : ‖a‖ ≤ 2 * Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hk1
  have e₂ := moment_bound (A := fun s => a * A s) (hAc.const_mul a) hk0 (N := N + 1) (G := I)
    (D := 2 * Real.pi * D₁) (fun s hs' => by
      have h3 := h₁ s hs' k hk1
      simp only [finrank_self, finrank_euclideanSpace_fin, planeSlice_zero] at h3
      have h4 : a * A s - a ^ 5 * ((s : ℂ) * wave k (-s) * I) =
          a * (A s - a ^ (1 + 3) * ((s : ℂ) * wave k (-s) * I)) := by ring
      change ‖a * A s - a ^ 5 * ((s : ℂ) * wave k (-s) * I)‖ ≤ _
      rw [h4, norm_mul, mul_div_assoc]
      exact mul_le_mul han h3 (norm_nonneg _) (by positivity)) hκ hκ₁
  have e₃ : ‖c * (∫ s, κ s * (wave k s * A s)) - a * ((∫ s : ℝ, (s : ℂ) * κ s) * I)‖ ≤
      2 * Real.pi * D₁ / k ^ N * μ := by
    have h3 : c * (∫ s, κ s * (wave k s * (a * A s))) - a ^ 2 * ((∫ s : ℝ, (s : ℂ) * κ s) * I) =
        a * (c * (∫ s, κ s * (wave k s * A s)) - a * ((∫ s : ℝ, (s : ℂ) * κ s) * I)) := by
      have h4 : ∫ s, κ s * (wave k s * (a * A s)) = a * ∫ s, κ s * (wave k s * A s) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun s => by ring)
      rw [h4]
      ring
    change ‖c * (∫ s, κ s * (wave k s * (a * A s))) - a ^ 2 * _‖ ≤ _ at e₂
    rw [h3, norm_mul] at e₂
    have h5 : ‖a‖ = 2 * Real.pi / k := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h6 : 1 / k ≤ ‖a‖ := by
      rw [h5]
      gcongr
      linarith [Real.pi_gt_three]
    have h7 := (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)).trans e₂
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk0] at h7
    refine h7.trans_eq ?_
    rw [pow_succ]
    field_simp
    rfl
  rw [h.plane_change P hPc]
  have h8 : (∫ y, K y * P (χ (planeSlice y))) - a * ((∫ s : ℝ, (s : ℂ) * κ s) *
      (((∫ t, α t : ℝ) : ℂ) * I)) = ((∫ y, K y * P (χ (planeSlice y))) -
        c * ∫ y, K y * Q (χ (planeSlice y))) + ((∫ t, α t : ℝ) : ℂ) *
          (c * (∫ s, κ s * (wave k s * A s)) - a * ((∫ s : ℝ, (s : ℂ) * κ s) * I)) := by
    rw [hAe]
    ring
  change ‖_ - a * (_ * (_ * I))‖ ≤ _
  rw [h8]
  refine (norm_add_le _ _).trans ((add_le_add e₁ ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left e₃ (norm_nonneg _)))).trans_eq ?_)
  simp only [μ]
  ring

end HearingTetrahedra.Wave.RowEvaluation
