import HearingTetrahedra.Wave.ImageEvaluation.FreeChain

/-!
# Rapid decay of a chain of free waves away from closed lines

The covectors of a chain are scaled by the frequency. Covectors of length far from the frequency
are controlled by the smoothness in the delays, so the chain is given by an oscillatory integral
with an amplitude of compact support. If no tuple in the support of the weight unfolds to a straight
closed line, the phase has no critical point there and the chain decays rapidly.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ}

/-- The position integral of a chain at fixed covectors. -/
private def positionIntegral (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (w : MarkedPoint m → ℂ)
    (k : ℝ) (ξ : Fin (m + 1) → Point) : ℂ :=
  ∫ x : Fin (m + 1) → Point,
    (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (ξ j) (gapVector M x j)) *
      delayTransform w (fun j => k - ‖ξ j‖) x

private theorem norm_planeWave (ξ x : Point) : ‖planeWave ξ x‖ = 1 := by
  rw [planeWave, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem continuous_gapVector (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (j : Fin (m + 1)) :
    Continuous fun x : Fin (m + 1) → Point => gapVector M x j := by
  have h1 (i : Fin (m + 1)) : Continuous fun x : Fin (m + 1) → Point => x i := continuous_apply i
  exact ((M j).continuous.comp (h1 (j + 1))).sub (h1 j)

private theorem continuous_integrand (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ) :
    Continuous fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
      (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (q.1 j) (gapVector M q.2 j)) *
        delayTransform w (fun j => k - ‖q.1 j‖) q.2 := by
  refine (continuous_finsetProd _ fun j _ => continuous_const.mul ?_).mul ?_
  · have h1 : Continuous fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
        gapVector M q.2 j := (continuous_gapVector M j).comp continuous_snd
    unfold planeWave
    fun_prop
  · exact (continuous_delayTransform h).comp (by fun_prop :
      Continuous fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
        ((fun j => k - ‖q.1 j‖ : Fin (m + 1) → ℝ), q.2))

private theorem exists_positionIntegral_bound (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ) (ξ : Fin (m + 1) → Point),
      ‖positionIntegral M w k ξ‖ ≤ C * ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ P)⁻¹ := by
  obtain ⟨C, hC, hb⟩ := delayTransform_decay h P
  obtain ⟨R, _, hR⟩ := h.exists_box
  let A : ℝ := ∏ _j : Fin (m + 1), ‖(((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹‖
  have hA : 0 ≤ A := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hbox : volume (positionBox m R) < ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : Point) R).measure_lt_top
  refine ⟨A * C * volume.real (positionBox m R), by positivity, fun k ξ => ?_⟩
  have hz : ∀ x ∉ positionBox m R,
      (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (ξ j) (gapVector M x j)) *
        delayTransform w (fun j => k - ‖ξ j‖) x = 0 := fun x hx => by
    rw [delayTransform_eq_zero hR _ hx, mul_zero]
  rw [positionIntegral, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (norm_setIntegral_le_of_norm_le_const hbox
    (C := A * (C * ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ P)⁻¹)) fun x _ => ?_).trans (le_of_eq ?_)
  · rw [norm_mul, norm_prod]
    refine mul_le_mul (le_of_eq (Finset.prod_congr rfl fun j _ => ?_)) (hb _ x) (norm_nonneg _) hA
    rw [norm_mul, norm_planeWave, mul_one]
  · ring

private theorem stronglyMeasurable_positionIntegral (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ) :
    StronglyMeasurable (positionIntegral M w k) := by
  have h1 : StronglyMeasurable fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
      (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (q.1 j) (gapVector M q.2 j)) *
        delayTransform w (fun j => k - ‖q.1 j‖) q.2 :=
    (continuous_integrand M h k).stronglyMeasurable
  exact h1.integral_prod_right'

private theorem integrable_weights (m : ℕ) : Integrable fun ξ : Fin (m + 1) → Point =>
    ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹ :=
  Integrable.fintype_prod fun _ : Fin (m + 1) => integrable_sixth_decay

private theorem weights_le (k : ℝ) (ξ : Fin (m + 1) → Point) :
    ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹ ≤
      (8 * (1 + k ^ 2) ^ 3) ^ (m + 1) * ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹ := by
  calc _ ≤ ∏ j, (8 * (1 + k ^ 2) ^ 3 * ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹) :=
        Finset.prod_le_prod (fun j _ => by positivity) fun j _ => shifted_weight_le k ‖ξ j‖
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem integrable_positionIntegral (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ) : Integrable (positionIntegral M w k) := by
  obtain ⟨C, hC, hb⟩ := exists_positionIntegral_bound M h 3
  refine ((integrable_weights m).const_mul (C * (8 * (1 + k ^ 2) ^ 3) ^ (m + 1))).mono'
    (stronglyMeasurable_positionIntegral M h k).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  refine (hb k ξ).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weights_le k ξ) hC

/-- One factor far from the frequency gives a gain of a power of the frequency. -/
private theorem far_weights_le {k : ℝ} (hk : 0 < k) (N : ℕ) (ξ : Fin (m + 1) → Point)
    (hfar : ∃ j, k / 2 ≤ |k - ‖ξ j‖|) :
    ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ (3 + N))⁻¹ ≤
      (4 / k ^ 2) ^ N * ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹ := by
  obtain ⟨i, hi⟩ := hfar
  have h1 (j : Fin (m + 1)) : ((1 + (k - ‖ξ j‖) ^ 2) ^ (3 + N))⁻¹ =
      ((1 + (k - ‖ξ j‖) ^ 2) ^ N)⁻¹ * ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹ := by
    rw [pow_add, mul_inv, mul_comm]
  simp only [h1]
  rw [Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => by positivity)
  have h2 : ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ N)⁻¹ ≤ ((1 + (k - ‖ξ i‖) ^ 2) ^ N)⁻¹ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_le_of_le_one_right (by positivity) (Finset.prod_le_one (fun j _ => by positivity)
      fun j _ => inv_le_one_of_one_le₀ (one_le_pow₀ ?_))
    linarith [sq_nonneg (k - ‖ξ j‖)]
  refine h2.trans ?_
  rw [← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ N
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (k / 2) ^ 2 ≤ (k - ‖ξ i‖) ^ 2 := by
    rw [← sq_abs (k - ‖ξ i‖)]
    gcongr
  nlinarith

/-- The smooth cutoff to covectors of length near one. -/
theorem exists_covector_cutoff (m : ℕ) : ∃ b : (Fin (m + 1) → Point) → ℝ,
    ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ ξ ∈ tsupport b, ∀ j, ξ j ≠ 0) ∧
      (∀ ξ, b ξ ≠ 1 → ∃ j, 1 / 2 ≤ |1 - ‖ξ j‖|) ∧ ∃ B : ℝ, ∀ ξ, |b ξ| ≤ B := by
  let C : Set (Fin (m + 1) → Point) := {ξ | ∀ j, |1 - ‖ξ j‖| ≤ 1 / 2}
  let Z : Set (Fin (m + 1) → Point) := {ξ | ∃ j, ξ j = 0}
  have hC : IsCompact C := by
    refine (isCompact_univ_pi fun _ : Fin (m + 1) =>
      isCompact_closedBall (0 : Point) 2).of_isClosed_subset ?_ fun ξ hξ j _ => ?_
    · have h1 : C = ⋂ j, {ξ | |1 - ‖ξ j‖| ≤ 1 / 2} := by
        ext ξ
        simp [C]
      rw [h1]
      exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
    · rw [mem_closedBall_zero_iff]
      linarith [(abs_le.mp (hξ j)).1]
  have hZ : IsClosed Z := by
    have h1 : Z = ⋃ j, {ξ | ξ j = 0} := by
      ext ξ
      simp [Z]
    rw [h1]
    exact isClosed_iUnion_of_finite fun j => isClosed_eq (continuous_apply j) continuous_const
  have hd : Disjoint C Z := by
    rw [disjoint_left]
    rintro ξ hξ ⟨j, hj⟩
    have h1 := hξ j
    rw [hj] at h1
    norm_num at h1
  obtain ⟨b, h1, h2, h3, h4⟩ := exists_smooth_selector hC hZ hd
  refine ⟨b, h1, h2, fun ξ hξ j hj => ?_, fun ξ hξ => ?_, ?_⟩
  · exact notMem_tsupport_iff_eventuallyEq.mpr (h4 ξ ⟨j, hj⟩) hξ
  · by_contra! h
    exact hξ (h3 ξ fun j => (h j).le).self_of_nhds
  · obtain ⟨B, hB⟩ := h2.exists_bound_of_continuous h1.continuous
    exact ⟨B, hB⟩

private theorem scaled_factor (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {k : ℝ} (hk : 0 < k)
    (η : Fin (m + 1) → Point) (z : MarkedPoint m) :
    (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave ((k • η) j) (gapVector M z.1 j)) *
      delayPhase (fun j => k - ‖(k • η) j‖) z.2 =
        ((((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹) ^ (m + 1) * wave k (chainPhase M (η, z)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  congr 1
  simp only [planeWave]
  rw [← Complex.exp_sum, delayPhase, ← Complex.exp_add, wave]
  congr 1
  rw [← Finset.mul_sum, ← mul_add]
  congr 1
  rw [← Complex.ofReal_sum, ← Complex.ofReal_add]
  congr 1
  rw [← Finset.sum_add_distrib, chainPhase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk]
  ring

private theorem integral_scaled (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {w : MarkedPoint m → ℂ}
    (h : JointTest w) {b : (Fin (m + 1) → Point) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) {k : ℝ} (hk : 0 < k) :
    ∫ η, (b η : ℂ) * positionIntegral M w k (k • η) =
      ((((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹) ^ (m + 1) *
        ∫ p : (Fin (m + 1) → Point) × MarkedPoint m,
          wave k (chainPhase M p) * ((b p.1 : ℂ) * w p.2) := by
  have hvol := isAddHaarMeasure_markedTuples m
  have hphase := continuous_chainPhase M
  have hwave : Continuous fun p => wave k (chainPhase M p) :=
    (contDiff_wave k).continuous.comp hphase
  have hbC : Continuous fun η : Fin (m + 1) → Point => (b η : ℂ) :=
    Complex.continuous_ofReal.comp hb.continuous
  have hw := h.1.continuous
  have hac : HasCompactSupport fun p : (Fin (m + 1) → Point) × MarkedPoint m =>
      wave k (chainPhase M p) * ((b p.1 : ℂ) * w p.2) := by
    refine HasCompactSupport.intro (hbc.isCompact.prod h.2.isCompact) fun p hp => ?_
    rw [mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · simp [image_eq_zero_of_notMem_tsupport hp]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  have hint := (hwave.mul ((hbC.comp continuous_fst).mul
    (hw.comp continuous_snd))).integrable_of_hasCompactSupport (μ := volume) hac
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod]),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  beta_reduce
  have hs : Integrable fun z : MarkedPoint m =>
      wave k (chainPhase M (η, z)) * ((b η : ℂ) * w z) := by
    refine ((hwave.comp (by fun_prop : Continuous fun z : MarkedPoint m => (η, z))).mul
      (continuous_const.mul hw)).integrable_of_hasCompactSupport ?_
    exact (h.2.mul_left (f := fun _ => (b η : ℂ))).mul_left
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod]),
    positionIntegral, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [delayTransform, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have h2 := scaled_factor M hk η (x, s)
  beta_reduce
  linear_combination ((b η : ℂ) * w (x, s)) * h2

/-- The chain of free waves is an oscillatory integral over covectors of length near one, up to
rapid decay. -/
theorem rapidDecay_freeChain_sub_local (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {w : MarkedPoint m → ℂ} (h : JointTest w) {b : (Fin (m + 1) → Point) → ℝ}
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hb1 : ∀ ξ, b ξ ≠ 1 → ∃ j, 1 / 2 ≤ |1 - ‖ξ j‖|) :
    RapidDecay fun k => freeChain M w k - (1 / (2 * Real.pi) : ℂ) *
      ((k : ℂ) ^ finrank ℝ (Fin (m + 1) → Point) * ((((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ ^ (m + 1) *
        ∫ p : (Fin (m + 1) → Point) × MarkedPoint m,
          wave k (chainPhase M p) * ((b p.1 : ℂ) * w p.2))) := by
  obtain ⟨B, hB⟩ := hbc.exists_bound_of_continuous hb.continuous
  simp only [Real.norm_eq_abs] at hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hfar : RapidDecay fun k => ∫ ξ, (1 - (b (k⁻¹ • ξ) : ℂ)) * positionIntegral M w k ξ := by
    intro N
    let N' := 3 * (m + 1) + N
    obtain ⟨C, hC, hbound⟩ := exists_positionIntegral_bound M h (3 + N')
    let I := ∫ ξ : Fin (m + 1) → Point, ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹
    refine ⟨(1 + B) * C * 4 ^ N' * 64 ^ (m + 1) * I, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : 0 < k := by linarith
    have hpt (ξ : Fin (m + 1) → Point) :
        ‖(1 - (b (k⁻¹ • ξ) : ℂ)) * positionIntegral M w k ξ‖ ≤
          (1 + B) * C * 4 ^ N' * 64 ^ (m + 1) / k ^ N * ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹ := by
      have hprod : 0 ≤ ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹ := Finset.prod_nonneg fun j _ => by positivity
      by_cases h1 : b (k⁻¹ • ξ) = 1
      · rw [h1]
        simp only [Complex.ofReal_one, sub_self, zero_mul, norm_zero]
        positivity
      obtain ⟨j, hj⟩ := hb1 _ h1
      have h2 : k / 2 ≤ |k - ‖ξ j‖| := by
        rw [Pi.smul_apply, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hk0] at hj
        have h3 : k - ‖ξ j‖ = k * (1 - k⁻¹ * ‖ξ j‖) := by field_simp
        rw [h3, abs_mul, abs_of_pos hk0]
        nlinarith
      have h4 : ‖(1 - (b (k⁻¹ • ξ) : ℂ))‖ ≤ 1 + B := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, Complex.norm_real, Real.norm_eq_abs]
        linarith [hB (k⁻¹ • ξ)]
      have h5 : (1 + k ^ 2) ^ 3 ≤ (2 * k ^ 2) ^ 3 := by
        gcongr
        nlinarith
      rw [norm_mul]
      calc _ ≤ (1 + B) * (C * ((4 / k ^ 2) ^ N' * ((8 * (1 + k ^ 2) ^ 3) ^ (m + 1) *
              ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹))) := by
            refine mul_le_mul h4 ((hbound k ξ).trans ?_) (norm_nonneg _) (by linarith)
            refine mul_le_mul_of_nonneg_left ((far_weights_le hk0 N' ξ ⟨j, h2⟩).trans ?_) hC
            exact mul_le_mul_of_nonneg_left (weights_le k ξ) (by positivity)
        _ ≤ (1 + B) * (C * ((4 / k ^ 2) ^ N' * ((8 * (2 * k ^ 2) ^ 3) ^ (m + 1) *
              ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹))) := by gcongr
        _ = (1 + B) * C * 4 ^ N' * 64 ^ (m + 1) / k ^ (2 * N) *
              ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹ := by
            have h6 : (8 * (2 * k ^ 2) ^ 3) ^ (m + 1) = 64 ^ (m + 1) * (k ^ 2) ^ (3 * (m + 1)) := by
              rw [pow_mul, ← mul_pow]
              ring
            have h7 : (4 / k ^ 2) ^ N' = 4 ^ N' / ((k ^ 2) ^ (3 * (m + 1)) * k ^ (2 * N)) := by
              rw [div_pow, pow_mul k 2 N, ← pow_add]
            rw [h6, h7]
            field_simp
        _ ≤ _ := by
            gcongr
            omega
    refine (norm_integral_le_of_norm_le ((integrable_weights m).const_mul _)
      (ae_of_all _ hpt)).trans_eq ?_
    rw [integral_const_mul]
    ring
  have hsum := rapidDecay_const_mul (1 / (2 * Real.pi) : ℂ) hfar
  intro N
  obtain ⟨C, hC⟩ := hsum N
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with k hk hk0
  refine (congrArg norm ?_).trans_le hk
  have hi := integrable_positionIntegral M h k
  have hcont : Continuous fun ξ : Fin (m + 1) → Point => (b (k⁻¹ • ξ) : ℂ) :=
    Complex.continuous_ofReal.comp (hb.continuous.comp (by fun_prop))
  have hi1 : Integrable fun ξ => (b (k⁻¹ • ξ) : ℂ) * positionIntegral M w k ξ := by
    refine hi.bdd_mul hcont.aestronglyMeasurable (ae_of_all _ fun ξ => ?_) (c := B)
    rw [Complex.norm_real]
    exact hB _
  have h1 : ∫ ξ, (b (k⁻¹ • ξ) : ℂ) * positionIntegral M w k ξ =
      (k : ℂ) ^ finrank ℝ (Fin (m + 1) → Point) *
        ∫ η, (b η : ℂ) * positionIntegral M w k (k • η) := by
    have h2 := Measure.integral_comp_smul (volume : Measure (Fin (m + 1) → Point))
      (fun ξ => (b (k⁻¹ • ξ) : ℂ) * positionIntegral M w k ξ) k
    simp only [inv_smul_smul₀ hk0.ne'] at h2
    rw [h2, Complex.real_smul, abs_of_pos (by positivity)]
    push_cast
    have : (k : ℂ) ^ finrank ℝ (Fin (m + 1) → Point) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hk0.ne')
    field_simp
  beta_reduce
  change (1 / (2 * Real.pi) : ℂ) * (∫ ξ, positionIntegral M w k ξ) - _ = _
  rw [← integral_scaled M h hb hbc hk0, ← h1, ← mul_sub, ← integral_sub hi hi1]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  beta_reduce
  ring

/-- **Rapid decay of a chain of free waves.** The trace of a chain decays rapidly if no tuple in
the support of the weight unfolds to a straight closed line run with unit speed. -/
theorem rapidDecay_freeChain (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {w : MarkedPoint m → ℂ}
    (h : JointTest w) (hw : ∀ z ∈ tsupport w, ∀ ν, ¬ UnfoldsAlong M ν z) :
    RapidDecay (freeChain M w) := by
  obtain ⟨b, hb, hbc, hb0, hb1, _⟩ := exists_covector_cutoff m
  have hbC : ContDiff ℝ ∞ fun ξ : Fin (m + 1) → Point => (b ξ : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hb
  have hbCc : HasCompactSupport fun ξ : Fin (m + 1) → Point => (b ξ : ℂ) :=
    hbc.comp_left Complex.ofReal_zero
  have hbs : tsupport (fun ξ : Fin (m + 1) → Point => (b ξ : ℂ)) ⊆ tsupport b :=
    tsupport_comp_subset Complex.ofReal_zero b
  obtain ⟨h1, h2, h3⟩ := cutoff_weight_facts h hbC hbCc
  have hnear := rapidDecay_const_mul (1 / (2 * Real.pi) : ℂ) (rapidDecay_pow_mul
    (finrank ℝ (Fin (m + 1) → Point)) (rapidDecay_const_mul
      ((((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ ^ (m + 1)) (rapidDecay_chain_integral M h1 h2
        (fun p hp => hb0 _ (hbs (h3 hp).1)) fun p hp => hw _ (h3 hp).2 _)))
  refine (congrArg RapidDecay (funext fun k => ?_)).mp
    ((rapidDecay_freeChain_sub_local M h hb hbc hb1).add hnear)
  ring

end HearingTetrahedra.Wave.ImageEvaluation
