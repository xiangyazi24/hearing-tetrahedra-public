import HearingTetrahedra.Wave.RowEvaluation.PathTransport

/-!
# Existence of apertures for a clear path

By induction on the number of gaps, a clear path has apertures of any small size, each one near
its central position, such that a front passes the whole path up to every power of the
frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The signs have modulus one. -/
theorem norm_imageSign (I : ImageGroup) (g : I.Element) : ‖imageSign I g‖ = 1 := by
  unfold imageSign
  rcases Int.units_eq_one_or (I.sign g) with h | h <;> simp [h]

/-- The pulled back directions are smooth. -/
theorem contDiff_pullDir (G : Point ≃ᵃⁱ[ℝ] Point) {ν : Dir → Point} (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ (pullDir G ν) := G.linearIsometryEquiv.symm.contDiff.comp hν

/-- The pulled back shift is smooth. -/
theorem contDiff_pullShift (G : Point ≃ᵃⁱ[ℝ] Point) {ν : Dir → Point} {M : Point × Dir → ℝ}
    (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) : ContDiff ℝ ∞ (pullShift G ν M) :=
  hM.add ((hν.comp contDiff_snd).inner ℝ contDiff_const)

/-- Two initial functions that differ by at most `η` near the first point of a path give values
that differ by at most a power of the frequency times `η` near the last point. -/
theorem pathOp_error {r : ℕ} {W : Fin r → WaveModel} (hW : ∀ j, (W j).ByImages)
    (e : Fin r → Point ≃ᵃⁱ[ℝ] Point) {κ : Fin r → ℝ → ℂ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκc : ∀ j, HasCompactSupport (κ j)) {c : Fin r → Point → ℂ} (hc : ∀ j, Continuous (c j))
    (hcc : ∀ j, HasCompactSupport (c j)) (x : Fin (r + 1) → Point) {ρ : ℝ}
    (hs : ∀ j y, c j y ≠ 0 → ‖y - x j.castSucc‖ ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k → ∀ h h' : Point → ℂ, Measurable h → Measurable h' →
      ∀ H : ℝ, (∀ y, ‖h' y‖ ≤ H) → ∀ η : ℝ, 0 ≤ η →
        (∀ y, ‖y - x 0‖ ≤ ρ → ‖h y - h' y‖ ≤ η) → ∀ z, ‖z - x (Fin.last r)‖ ≤ ρ →
          ‖pathOp r (fun j => (W j).modes (e j)) (fun j => timeTest (κ j) k) c h z -
            pathOp r (fun j => (W j).modes (e j)) (fun j => timeTest (κ j) k) c h' z‖ ≤
              C * k ^ (6 * r) * η := by
  cases r with
  | zero =>
    refine ⟨1, zero_le_one, fun k _ h h' _ _ H _ η _ hd z hz => ?_⟩
    simpa [pathOp] using hd z hz
  | succ r =>
    obtain ⟨B, M, C, hC, hb⟩ := exists_image_path_bound hW e hκ hκc hc hcc
    refine ⟨C, hC, fun k hk h h' hm hm' H hH η hη hd z _ => ?_⟩
    obtain ⟨hP, hle⟩ := hb k hk
    refine (norm_pathOp_sub_le hP hm hm' hH hη (fun y hy => hd y (hs 0 y hy)) z).trans ?_
    exact mul_le_mul_of_nonneg_right hle hη

/-- A real aperture as a complex function: smooth, with compact support in the support of the aperture. -/
theorem ofReal_aperture {c : Point → ℝ} (h1 : ContDiff ℝ ∞ c) (h2 : HasCompactSupport c) :
    ContDiff ℝ ∞ (fun y => (c y : ℂ)) ∧ HasCompactSupport (fun y => (c y : ℂ)) ∧
      tsupport (fun y => (c y : ℂ)) ⊆ tsupport c :=
  ⟨Complex.ofRealCLM.contDiff.comp h1, h2.comp_left (g := Complex.ofReal) rfl,
    closure_mono fun y hy h => hy (by simp [h])⟩

/-- One more gap in front of a path. -/
private theorem passesPath_cons {K : Set Dir} {r : ℕ} {W : Fin (r + 1) → WaveModel}
    {e : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point} {g : (j : Fin (r + 1)) → (W j).images.Element}
    {a : Fin (r + 1) → ℝ} {x : Fin (r + 2) → Point} {z₁ : Point} {ν : Dir → Point}
    {M : Point × Dir → ℝ} (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    (hW : ∀ j, (W j).ByImages) {c₀ : Point → ℝ} (hc : ContDiff ℝ ∞ c₀)
    (hcc : HasCompactSupport c₀) {c : Fin r → Point → ℝ} (hc' : ∀ j, ContDiff ℝ ∞ (c j))
    (hcc' : ∀ j, HasCompactSupport (c j)) {δ₀ ρ δ' : ℝ} (hρ : ρ ≤ δ₀)
    (hs : ∀ j y, c j y ≠ 0 → ‖y - x j.castSucc.succ‖ ≤ ρ)
    (hch : ∀ y, ‖y - x 1‖ ≤ ρ → e 0 y ∈ (W 0).images.chamber)
    (hstep : PassesGap (W 0) (e 0) (fun y => (c₀ y : ℂ)) (a 0) ν M (x 1) z₁ (g 0) K δ₀ δ₀)
    (htail : PassesPath (fun j => W j.succ) (fun j => e j.succ) (fun j => g j.succ)
      (fun j => a j.succ) (x (Fin.last (r + 1))) z₁
        (pullDir (imageMotion (W 0).images (e 0) (g 0)) ν)
          (pullShift (imageMotion (W 0).images (e 0) (g 0)) ν M) K c δ') :
    PassesPath W e g a (x (Fin.last (r + 1))) z₁ ν M K (Fin.cons c₀ c) (min δ' ρ) := by
  intro q hq hqc hqs κ hκ hκs hκ1 N
  let G := imageMotion (W 0).images (e 0) (g 0)
  let ν' := pullDir G ν
  let M' := pullShift G ν M
  let s₀ := imageSign (W 0).images (g 0)
  have hκc (j) : HasCompactSupport (κ j) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hκs j)
  have hcC := ofReal_aperture hc hcc
  have hcC' (j) := ofReal_aperture (hc' j) (hcc' j)
  obtain ⟨C, hC, herr⟩ := pathOp_error (W := fun j => W j.succ) (fun j => hW _) (fun j => e j.succ)
    (κ := fun j => κ j.succ) (fun j => hκ _) (fun j => hκc _) (c := fun j y => (c j y : ℂ))
    (fun j => (hcC' j).1.continuous) (fun j => (hcC' j).2.1) (fun j => x j.succ) (ρ := ρ)
    fun j y hy => hs j y fun h => hy (by simp [h])
  obtain ⟨D₁, hD₁, h1⟩ := hstep q hq hqc hqs (κ 0) (hκ 0) ((hκs 0).trans
    (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans hρ))) (hκ1 0) (N + 6 * r)
  obtain ⟨D₂, hD₂, h2⟩ := htail q hq hqc hqs (fun j => κ j.succ) (fun j => hκ _)
    (fun j => (hκs _).trans (Metric.closedBall_subset_closedBall (min_le_left _ _)))
    (fun j => hκ1 _) N
  obtain ⟨B, hB0, hB⟩ := exists_mode_bound (hW 0) (e 0)
  obtain ⟨C₀, _, ht⟩ := exists_test_integral (hW 0) (e 0) (hκ 0) (hκc 0)
  refine ⟨C * D₁ + D₂, by positivity, fun y z hy hz k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hz0 : ‖z - z₁‖ ≤ δ₀ := hz.trans ((min_le_right _ _).trans hρ)
  let u : Point → ℂ := dirWave ν M q k z
  let u' : Point → ℂ := dirWave ν' M' q k z
  let h : Point → ℂ := gapOp ((W 0).modes (e 0)) (timeTest (κ 0) k) fun y => (c₀ y : ℂ) * u y
  let T : (Point → ℂ) → Point → ℂ := pathOp r (fun j => (W j.succ).modes (e j.succ))
    (fun j => timeTest (κ j.succ) k) fun j y => (c j y : ℂ)
  have hu : Continuous u := continuous_dirWave_left hν hM hq.continuous hqc k z
  have hu' : Continuous u' := continuous_dirWave_left (contDiff_pullDir G hν)
    (contDiff_pullShift G hν hM) hq.continuous hqc k z
  have hh : Measurable h := measurable_gapOp _
    (measurable_timeTest (hκ 0).continuous (hκc 0) k) hcC.1.continuous.measurable hu.measurable
  have hfirst : ‖T h y - T (fun y => u' y * s₀) y‖ ≤ C * D₁ / k ^ N := by
    have h3 := herr k hk h (fun y => u' y * s₀) hh (hu'.measurable.mul_const _) (∫ d, ‖q d‖)
      (fun y => by
        rw [norm_mul, norm_imageSign, mul_one]
        exact norm_dirWave_le _ _ _ _ _ _) (D₁ / k ^ (N + 6 * r)) (by positivity)
      (fun y hy => by
        have h4 := h1 y z (hy.trans hρ) hz0 (hch y hy) k hk
        rw [dirWave_pull, mul_comm (imageSign _ _)] at h4
        exact h4) y (hy.trans (min_le_right _ _))
    refine h3.trans_eq ?_
    rw [pow_add]
    field_simp
  have hsecond : ‖T (fun y => u' y * s₀) y - pathSign W g * u (pathMotion (r + 1) W e g y)‖ ≤
      D₂ / k ^ N := by
    have h3 := h2 y z (hy.trans (min_le_left _ _)) (hz.trans (min_le_left _ _)) k hk
    have h4 : pathSign W g * u (pathMotion (r + 1) W e g y) =
        pathSign (fun j => W j.succ) (fun j => g j.succ) *
          u' (pathMotion r (fun j => W j.succ) (fun j => e j.succ) (fun j => g j.succ) y) *
            s₀ := by
      rw [pathSign, Fin.prod_univ_succ]
      simp only [pathMotion, u, dirWave_pull]
      change s₀ * pathSign (fun j => W j.succ) (fun j => g j.succ) * u' _ = _
      ring
    rw [h4]
    simp only [T]
    rw [pathOp_mul_const, ← sub_mul, norm_mul, norm_imageSign, mul_one]
    exact h3
  change ‖T h y - pathSign W g * u (pathMotion (r + 1) W e g y)‖ ≤ _
  rw [add_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hfirst hsecond)

/-- Existence of apertures for a clear path. -/
theorem exists_path_transport {K : Set Dir} (hK : IsCompact K) {R : ℝ} (hR : 0 < R)
    {z₁ : Point} : ∀ {r : ℕ} {W : Fin r → WaveModel} {e : Fin r → Point ≃ᵃⁱ[ℝ] Point}
      {g : (j : Fin r) → (W j).images.Element} {a : Fin r → ℝ} {x : Fin (r + 1) → Point}
      {ν : Dir → Point} {M : Point × Dir → ℝ}, PathClear K R z₁ r W e g a x ν M →
        ContDiff ℝ ∞ ν → ContDiff ℝ ∞ M → (∀ d₀ ∈ K, ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1) →
          ∀ R' : ℝ, 0 < R' → ∃ c : Fin r → Point → ℝ, (∀ j, ContDiff ℝ ∞ (c j) ∧
            HasCompactSupport (c j) ∧ tsupport (c j) ⊆ Metric.ball (x j.castSucc) R' ∧
              c j =ᶠ[𝓝 (x j.castSucc)] 1) ∧ ∃ δ : ℝ, 0 < δ ∧
                PassesPath W e g a (x (Fin.last r)) z₁ ν M K c δ
  | 0, W, e, g, a, x, ν, M, _, _, _, _, R', _ => by
    refine ⟨fun j => j.elim0, fun j => j.elim0, 1, one_pos,
      fun q _ _ _ κ _ _ _ N => ⟨0, le_rfl, fun y z _ _ k _ => ?_⟩⟩
    simp [pathOp, pathSign, pathMotion]
  | r + 1, W, e, g, a, x, ν, M, hclear, hν, hM, hunit, R', hR' => by
    have hWall := hclear.byImages
    obtain ⟨hW, hc0, hc1, hsep, hstat, htail⟩ := hclear
    obtain ⟨c₀, h1, h2, h3, h4⟩ := exists_aperture (x 0) (lt_min hR hR')
    have hC := ofReal_aperture h1 h2
    obtain ⟨δ₀, hδ₀, hstep⟩ := exists_kernel_step hW (e 0) hC.1 hC.2.1 (fun y hy => hc0 y
      (Metric.ball_subset_ball (min_le_left _ _) (h3 (hC.2.2 (subset_tsupport _ hy)))))
      (a 0) hν hM hK hunit (x 1) z₁ (g 0) (fun d hd h hh hmem => by
        have h5 := h3 (hC.2.2 hmem)
        rw [Metric.mem_ball, dist_eq_norm] at h5
        exact absurd (h5.trans_le (min_le_left _ _)) (not_lt.mpr (hsep d hd h hh).le))
      fun d hd hcrit => by
        rw [hstat d hd hcrit]
        filter_upwards [h4] with y hy
        simp [hy]
    let ρ := min δ₀ (min (R / 2) R')
    have hρ : 0 < ρ := lt_min hδ₀ (lt_min (half_pos hR) hR')
    obtain ⟨c, hc, δ', hδ', hpath⟩ := exists_path_transport hK hR htail (contDiff_pullDir _ hν)
      (contDiff_pullShift _ hν hM) (fun d₀ hd => by
        filter_upwards [hunit d₀ hd] with d h5
        rw [pullDir, LinearIsometryEquiv.norm_map, h5]) ρ hρ
    refine ⟨Fin.cons c₀ c, Fin.cases ⟨h1, h2, h3.trans (Metric.ball_subset_ball
      (min_le_right _ _)), h4⟩ fun j => ⟨(hc j).1, (hc j).2.1, (hc j).2.2.1.trans
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))), (hc j).2.2.2⟩,
          min δ' ρ, lt_min hδ' hρ, ?_⟩
    refine passesPath_cons hν hM hWall h1 h2 (fun j => (hc j).1) (fun j => (hc j).2.1)
      (min_le_left _ _) (fun j y hy => ?_) (fun y hy => hc1 y ?_) hstep hpath
    · have h5 := (hc j).2.2.1 (subset_tsupport _ hy)
      rw [Metric.mem_ball, dist_eq_norm] at h5
      exact h5.le
    · rw [Metric.mem_ball, dist_eq_norm]
      refine hy.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hR))

end HearingTetrahedra.Wave.RowEvaluation
