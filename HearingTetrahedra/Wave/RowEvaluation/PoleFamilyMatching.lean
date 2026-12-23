import HearingTetrahedra.Wave.RowEvaluation.FreeWave

/-!
# Matching of a family of superpositions on an aperture plateau

A superposition of plane waves with the transverse frequencies `w` is integrated against an
aperture and over further variables `q`. If every critical point at `w = 0` belongs to a
stationary position on the plateau of the aperture, then only `w = 0` contributes, up to every
power of the frequency, uniformly in the parameters.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {W Q P : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- The transform of the aperture times one plane wave of the superposition. -/
def familyTerm (a : W → ℂ) (Φ : W × (Q × P) → ℝ) (G : W × (Q × P) → ℂ) (k : ℝ) (p : P)
    (z : Q × W) : ℂ :=
  apertureTransform a k z.2 * (wave k (Φ (z.2, (z.1, p))) * G (z.2, (z.1, p)))

/-- The integral over the positions of a superposition of plane waves. -/
theorem integral_aperture_planeSum {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Φ : W × U → ℝ} {G : W × U → ℂ} (hΦ : Continuous Φ) (hG : Continuous G)
    (hGc : HasCompactSupport G) {a : W → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    (k : ℝ) (u : U) : ∫ y, a y * planeSum Φ G k y u =
      ∫ w, apertureTransform a k w * (wave k (Φ (w, u)) * G (w, u)) := by
  let g : W × W → ℂ := fun z => a z.1 * (wave k (⟪z.1, z.2⟫ + Φ (z.2, u)) * G (z.2, u))
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  have h1 : Continuous fun z : W × W => (z.2, u) := by fun_prop
  have hg : Continuous g := (ha.comp continuous_fst).mul ((hw.comp
    ((continuous_fst.inner continuous_snd).add (hΦ.comp h1))).mul (hG.comp h1))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (hac.isCompact.prod (hGc.isCompact.image continuous_fst))
      fun z hz => ?_
    by_cases h2 : z.1 ∈ tsupport a
    · have h3 : (z.2, u) ∉ tsupport G := fun h3 => hz ⟨h2, ⟨_, h3, rfl⟩⟩
      simp [g, image_eq_zero_of_notMem_tsupport h3]
    · simp [g, image_eq_zero_of_notMem_tsupport h2]
  have hi : Integrable (uncurry fun y w => g (y, w))
      ((volume : Measure W).prod (volume : Measure W)) := hg.integrable_of_hasCompactSupport hgc
  have h2 := integral_integral_swap hi
  refine Eq.trans ?_ (h2.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [g, planeSum, integral_const_mul]
  · refine integral_congr_ae (ae_of_all _ fun w => ?_)
    beta_reduce
    rw [apertureTransform, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [g, wave_add, real_inner_comm w y]
    ring

variable {Φ : W × (Q × P) → ℝ} {G : W × (Q × P) → ℂ} {a : W → ℂ}

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q]
  [NormedSpace ℝ P] in
/-- The terms are continuous with compact support. -/
theorem familyTerm_facts (hΦ : Continuous Φ) (hG : Continuous G) (hGc : HasCompactSupport G)
    (ha : Continuous a) (hac : HasCompactSupport a) (k : ℝ) (p : P) :
    Continuous (familyTerm a Φ G k p) ∧ HasCompactSupport (familyTerm a Φ G k p) := by
  have h1 : Continuous fun z : Q × W => (z.2, (z.1, p)) := by fun_prop
  refine ⟨((continuous_apertureTransform ha hac k).comp continuous_snd).mul
    (((contDiff_wave k).continuous.comp (hΦ.comp h1)).mul (hG.comp h1)), ?_⟩
  refine HasCompactSupport.intro (hGc.isCompact.image
    (by fun_prop : Continuous fun x : W × (Q × P) => (x.2.1, x.1))) fun z hz => ?_
  have h2 : (z.2, (z.1, p)) ∉ tsupport G := fun h2 => hz ⟨_, h2, rfl⟩
  simp [familyTerm, image_eq_zero_of_notMem_tsupport h2]

/-- The transform of the aperture is bounded. -/
theorem norm_apertureTransform_le (a : W → ℂ) (k : ℝ) (w : W) :
    ‖apertureTransform a k w‖ ≤ ∫ y, ‖a y‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, norm_wave, one_mul]

variable (μ : Measure Q) [μ.IsAddHaarMeasure]

/-- The integral over the further variables decays if the phase has no critical point there. -/
theorem exists_family_near (hΦ : ContDiff ℝ ∞ Φ) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (v : Q)
    (hn : ∀ z ∈ tsupport G, fderiv ℝ Φ z (0, (v, 0)) ≠ 0) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : P) (k : ℝ), 1 ≤ k →
      ‖∫ z, familyTerm a Φ G k p z ∂(μ.prod volume)‖ ≤ D / k ^ N ∧
      ∀ w, ‖∫ q, wave k (Φ (w, (q, p))) * G (w, (q, p)) ∂μ‖ ≤ D / k ^ N := by
  let T : (W × P) × Q →L[ℝ] W × (Q × P) :=
    ((ContinuousLinearMap.fst ℝ W P).comp (ContinuousLinearMap.fst ℝ (W × P) Q)).prod
      ((ContinuousLinearMap.snd ℝ (W × P) Q).prod
        ((ContinuousLinearMap.snd ℝ W P).comp (ContinuousLinearMap.fst ℝ (W × P) Q)))
  have hT (z : (W × P) × Q) : T z = (z.1.1, (z.2, z.1.2)) := rfl
  let ψ : (W × P) × Q → ℝ := fun z => Φ (T z)
  let g : (W × P) × Q → ℂ := fun z => G (T z)
  have hψ : ContDiff ℝ ∞ ψ := hΦ.comp T.contDiff
  have hg : ContDiff ℝ ∞ g := hG.comp T.contDiff
  have hgs : tsupport g ⊆ T ⁻¹' tsupport G := closure_minimal (fun z hz => subset_tsupport G hz)
    ((isClosed_tsupport G).preimage T.continuous)
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (hGc.isCompact.image
      (by fun_prop : Continuous fun x : W × (Q × P) => ((x.1, x.2.2), x.2.1))) fun z hz => ?_
    by_contra h1
    exact hz ⟨T z, subset_tsupport G h1, rfl⟩
  obtain ⟨C, hC, h⟩ := exists_uniform_decay μ hψ (v := fun _ => v) contDiff_const N hg hgc
    fun z hz => by
      have h1 : fderiv ℝ ψ z = (fderiv ℝ Φ (T z)).comp T :=
        ((hΦ.differentiable (by simp) (T z)).hasFDerivAt.comp z T.hasFDerivAt).fderiv
      rw [sliceDeriv, h1, ContinuousLinearMap.comp_apply, hT]
      exact hn _ (hgs hz)
  let J := ∫ y, ‖a y‖
  have hJ : 0 ≤ J := integral_nonneg fun y => norm_nonneg _
  have hS : IsCompact (Prod.fst '' tsupport G) := hGc.isCompact.image continuous_fst
  refine ⟨J * C * volume.real (Prod.fst '' tsupport G) + C, by positivity, fun p k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hdec (w : W) : ‖∫ q, wave k (Φ (w, (q, p))) * G (w, (q, p)) ∂μ‖ ≤ C / k ^ N :=
    h (w, p) k hk0
  have hle : C / k ^ N ≤ (J * C * volume.real (Prod.fst '' tsupport G) + C) / k ^ N :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine ⟨?_, fun w => (hdec w).trans hle⟩
  obtain ⟨h1, h2⟩ := familyTerm_facts hΦ.continuous hG.continuous hGc ha.continuous hac k p
  rw [integral_prod_symm _ (h1.integrable_of_hasCompactSupport h2)]
  simp only [familyTerm, integral_const_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Prod.fst '' tsupport G)]
  · refine (norm_setIntegral_le_of_norm_le_const (C := J * (C / k ^ N)) hS.measure_lt_top
      fun w _ => ?_).trans ?_
    · rw [norm_mul]
      exact mul_le_mul (norm_apertureTransform_le a k w) (hdec w) (norm_nonneg _) hJ
    · rw [add_div]
      refine le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · intro w hw
    have h3 (q : Q) : G (w, (q, p)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h3 => hw ⟨_, h3, rfl⟩
    simp [h3]

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [BorelSpace Q] [NormedSpace ℝ P] in
/-- The transverse frequencies away from the origin do not contribute. -/
theorem exists_family_far (hG : Continuous G) (hGc : HasCompactSupport G)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) {c : ℝ} (hc : 0 < c)
    (hfar : ∀ z, G z ≠ 0 → c ≤ ‖z.1‖) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : P) (k : ℝ), 1 ≤ k →
      ‖∫ z, familyTerm a Φ G k p z ∂(μ.prod volume)‖ ≤ D / k ^ N := by
  obtain ⟨C, hC, h⟩ := exists_aperture_decay ha hac hc N
  obtain ⟨M, hM⟩ := hG.bounded_above_of_compact_support hGc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let S : Set (Q × W) := (fun x : W × (Q × P) => (x.2.1, x.1)) '' tsupport G
  have hS : IsCompact S := hGc.isCompact.image (by fun_prop)
  refine ⟨C / c ^ N * M * (μ.prod volume).real S, by positivity, fun p k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
  · refine (norm_setIntegral_le_of_norm_le_const (C := C / c ^ N * M / k ^ N) hS.measure_lt_top
      fun z _ => ?_).trans_eq (by ring)
    by_cases hz : G (z.2, (z.1, p)) = 0
    · rw [familyTerm, hz, mul_zero, mul_zero, norm_zero]
      positivity
    have h1 : c ≤ ‖z.2‖ := hfar _ hz
    rw [familyTerm, norm_mul, norm_mul, norm_wave, one_mul]
    calc _ ≤ C / (k * ‖z.2‖) ^ N * M := mul_le_mul (h z.2 h1 k hk0) (hM _) (norm_nonneg _)
            (by positivity)
      _ ≤ C / (k * c) ^ N * M := by gcongr
      _ = _ := by rw [mul_pow]; field_simp
  · intro z hz
    have h3 : (z.2, (z.1, p)) ∉ tsupport G := fun h3 => hz ⟨_, h3, rfl⟩
    simp [familyTerm, image_eq_zero_of_notMem_tsupport h3]

/-- The matching for amplitudes whose stationary positions all lie on the plateau. -/
private theorem exists_family_plateau [FiniteDimensional ℝ P] (hΦ : ContDiff ℝ ∞ Φ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) (hone : ∀ y, ‖y‖ < R → a y = 1)
    (hslope : ∀ z ∈ tsupport G, ‖(fderiv ℝ Φ z).comp (ContinuousLinearMap.inl ℝ W (Q × P))‖ ≤ r)
    (N : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : P) (k : ℝ), 1 ≤ k →
      ‖(∫ z, familyTerm a Φ G k p z ∂(μ.prod volume)) -
        ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W *
          ∫ q, wave k (Φ (0, (q, p))) * G (0, (q, p)) ∂μ‖ ≤ D / k ^ N := by
  obtain ⟨D, hD⟩ := exists_matching_bound hΦ hG hGc ha.continuous hac hr hR (fun z hz e =>
    (((fderiv ℝ Φ z).comp (ContinuousLinearMap.inl ℝ W (Q × P))).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right (hslope z hz) (norm_nonneg e))) hone N
  let S : Set Q := (fun x : W × (Q × P) => x.2.1) '' tsupport G
  have hS : IsCompact S := hGc.isCompact.image (by fun_prop)
  refine ⟨|D| * μ.real S, by positivity, fun p k hk => ?_⟩
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  obtain ⟨h1, h2⟩ := familyTerm_facts hΦ.continuous hG.continuous hGc ha.continuous hac k p
  have hi := h1.integrable_of_hasCompactSupport (μ := μ.prod volume) h2
  have hout (q : Q) (hq : q ∉ S) (w : W) : G (w, (q, p)) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h3 => hq ⟨_, h3, rfl⟩
  have hl : Continuous fun q : Q => ((0 : W), (q, p)) := by fun_prop
  have hi' : Integrable (fun q => ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W *
      (wave k (Φ (0, (q, p))) * G (0, (q, p)))) μ := by
    refine Integrable.const_mul (((hw.comp (hΦ.continuous.comp hl)).mul
      (hG.continuous.comp hl)).integrable_of_hasCompactSupport ?_) _
    exact HasCompactSupport.intro hS fun q hq => by simp [hout q hq]
  rw [integral_prod _ hi, ← integral_const_mul, ← integral_sub hi.integral_prod_left hi',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
  · refine (norm_setIntegral_le_of_norm_le_const (C := |D| / k ^ N) hS.measure_lt_top
      fun q _ => ?_).trans_eq (by ring)
    have h3 := hD (q, p) k hk
    rw [integral_aperture_planeSum hΦ.continuous hG.continuous hGc ha.continuous hac] at h3
    exact h3.trans (div_le_div_of_nonneg_right (le_abs_self D) (by positivity))
  · intro q hq
    simp [familyTerm, hout q hq]

/-- **Matching of a family.** At `w = 0` every point of the support where the phase is critical in
the direction `v` of the further variables has a stationary position in the ball of radius `R`,
where the aperture is one. -/
theorem exists_family_matching [FiniteDimensional ℝ P] (hΦ : ContDiff ℝ ∞ Φ) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) {R : ℝ}
    (hR : 0 < R) (hone : ∀ y, ‖y‖ < R → a y = 1) (v : Q)
    (hcrit : ∀ x, (0, x) ∈ tsupport G → fderiv ℝ Φ (0, x) (0, (v, 0)) = 0 →
      ‖(fderiv ℝ Φ (0, x)).comp (ContinuousLinearMap.inl ℝ W (Q × P))‖ < R) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : P) (k : ℝ), 1 ≤ k →
      ‖(∫ z, familyTerm a Φ G k p z ∂(μ.prod volume)) -
        ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W *
          ∫ q, wave k (Φ (0, (q, p))) * G (0, (q, p)) ∂μ‖ ≤ D / k ^ N := by
  have hdc : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by simp)
  let A : W × (Q × P) → ℝ := fun z =>
    ‖(fderiv ℝ Φ z).comp (ContinuousLinearMap.inl ℝ W (Q × P))‖
  have hA : Continuous A := (hdc.clm_comp continuous_const).norm
  have hB : Continuous fun z => fderiv ℝ Φ z (0, (v, 0)) := hdc.clm_apply continuous_const
  let K : Set (W × (Q × P)) :=
    tsupport G ∩ {z | z.1 = 0} ∩ {z | fderiv ℝ Φ z (0, (v, 0)) = 0}
  have hK : IsCompact K := (hGc.isCompact.inter_right (isClosed_eq continuous_fst
    continuous_const)).inter_right (isClosed_eq hB continuous_const)
  have hZ : IsClosed {z | R ≤ A z} := isClosed_le continuous_const hA
  obtain ⟨γ, hγ, hγc, hγ1, hγ0⟩ := exists_smooth_selector hK hZ (disjoint_left.mpr
    fun z ⟨⟨h1, h2⟩, h3⟩ h4 => by
      obtain ⟨w, x⟩ := z
      obtain rfl : w = 0 := h2
      exact not_lt.mpr h4 (hcrit x h1 h3))
  have hγ' : ContDiff ℝ ∞ fun z => (γ z : ℂ) := Complex.ofRealCLM.contDiff.comp hγ
  -- the slope is bounded away from `R` on the support of the cutoff
  obtain ⟨r, hr0, hrR, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < R ∧ ∀ z ∈ tsupport γ, A z ≤ r := by
    rcases (tsupport γ).eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, hR, fun z hz => by simp [h] at hz⟩
    · obtain ⟨z, hz, hm⟩ := hγc.isCompact.exists_isMaxOn h hA.continuousOn
      refine ⟨A z, norm_nonneg _, not_le.mp fun h1 => ?_, fun y hy => hm hy⟩
      exact notMem_tsupport_iff_eventuallyEq.mpr (hγ0 z h1) hz
  let G₁ : W × (Q × P) → ℂ := fun z => (γ z : ℂ) * G z
  let G₂ : W × (Q × P) → ℂ := fun z => (1 - (γ z : ℂ)) * G z
  have hG₁ : ContDiff ℝ ∞ G₁ := hγ'.mul hG
  have hG₂ : ContDiff ℝ ∞ G₂ := (contDiff_const.sub hγ').mul hG
  have hGc₁ : HasCompactSupport G₁ := hGc.mul_left
  have hGc₂ : HasCompactSupport G₂ := hGc.mul_left
  have hs₁ : tsupport G₁ ⊆ tsupport γ := closure_mono fun z hz h => hz (by simp [G₁, h])
  have hs₂ : tsupport G₂ ⊆ tsupport G := tsupport_mul_subset_right
  have hK₂ (z) (hz : z ∈ tsupport G₂) (h : fderiv ℝ Φ z (0, (v, 0)) = 0) : z.1 ≠ 0 := by
    intro h1
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hz
    filter_upwards [hγ1 z ⟨⟨hs₂ hz, h1⟩, h⟩] with y hy
    simp [G₂, hy]
  -- a radius below which the phase is not critical
  obtain ⟨c, hc, hcs⟩ : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ tsupport G₂, ‖z.1‖ ≤ c →
      fderiv ℝ Φ z (0, (v, 0)) ≠ 0 := by
    have hK' : IsCompact (tsupport G₂ ∩ {z | fderiv ℝ Φ z (0, (v, 0)) = 0}) :=
      hGc₂.isCompact.inter_right (isClosed_eq hB continuous_const)
    rcases (tsupport G₂ ∩ {z | fderiv ℝ Φ z (0, (v, 0)) = 0}).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z hz _ h1 => ?_⟩
      have h2 : z ∈ tsupport G₂ ∩ {z | fderiv ℝ Φ z (0, (v, 0)) = 0} := ⟨hz, h1⟩
      rw [h] at h2
      exact h2
    · obtain ⟨z, hz, hm⟩ := hK'.exists_isMinOn h (f := fun z => ‖z.1‖)
        continuous_fst.norm.continuousOn
      have h1 : 0 < ‖z.1‖ := norm_pos_iff.mpr (hK₂ z hz.1 hz.2)
      refine ⟨‖z.1‖ / 2, by positivity, fun y hy hyc h2 => ?_⟩
      have h3 : ‖z.1‖ ≤ ‖y.1‖ := hm ⟨hy, h2⟩
      linarith
  let β : ContDiffBump (0 : W) := ⟨c / 2, c, half_pos hc, half_lt_self hc⟩
  have hβ : ContDiff ℝ ∞ fun z : W × (Q × P) => (β z.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (β.contDiff.comp contDiff_fst)
  let G₃ : W × (Q × P) → ℂ := fun z => (β z.1 : ℂ) * G₂ z
  let G₄ : W × (Q × P) → ℂ := fun z => (1 - (β z.1 : ℂ)) * G₂ z
  have hG₃ : ContDiff ℝ ∞ G₃ := hβ.mul hG₂
  have hG₄ : ContDiff ℝ ∞ G₄ := (contDiff_const.sub hβ).mul hG₂
  have hGc₃ : HasCompactSupport G₃ := hGc₂.mul_left
  have hGc₄ : HasCompactSupport G₄ := hGc₂.mul_left
  have hs₃ (z) (hz : z ∈ tsupport G₃) : z ∈ tsupport G₂ ∧ ‖z.1‖ ≤ c := by
    refine ⟨tsupport_mul_subset_right hz, ?_⟩
    have h1 : tsupport G₃ ⊆ {z | ‖z.1‖ ≤ c} := closure_minimal (fun y hy => by
      have h2 : β y.1 ≠ 0 := fun h => hy (by simp [G₃, h])
      exact (mem_ball_zero_iff.mp (β.support_eq ▸ mem_support.mpr h2)).le)
        (isClosed_le (by fun_prop) continuous_const)
    exact h1 hz
  obtain ⟨D₁, hD₁, h₁⟩ := exists_family_plateau μ hΦ hG₁ hGc₁ ha hac hr0 hrR hone
    (fun z hz => hr z (hs₁ hz)) N
  obtain ⟨D₃, hD₃, h₃⟩ := exists_family_near μ hΦ hG₃ hGc₃ ha hac v
    (fun z hz => hcs z (hs₃ z hz).1 (hs₃ z hz).2) N
  obtain ⟨D₄, hD₄, h₄⟩ := exists_family_far (Φ := Φ) μ hG₄.continuous hGc₄ ha hac (half_pos hc)
    (fun z hz => by
      by_contra h
      exact hz (by simp [G₄, β.one_of_mem_closedBall
        (mem_closedBall_zero_iff.mpr (not_le.mp h).le)])) N
  refine ⟨D₁ + D₃ + D₄ + (2 * Real.pi) ^ finrank ℝ W * D₃, by positivity, fun p k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hsum : ∀ z, G z = G₁ z + G₃ z + G₄ z := fun z => by
    simp only [G₁, G₃, G₄, G₂]
    ring
  have hint {g : W × (Q × P) → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
      Integrable (familyTerm a Φ g k p) (μ.prod volume) := by
    obtain ⟨h5, h6⟩ := familyTerm_facts hΦ.continuous hg.continuous hgc ha.continuous hac k p
    exact h5.integrable_of_hasCompactSupport h6
  have e₁ : ∫ z, familyTerm a Φ G k p z ∂(μ.prod volume) =
      (∫ z, familyTerm a Φ G₁ k p z ∂(μ.prod volume)) +
        (∫ z, familyTerm a Φ G₃ k p z ∂(μ.prod volume)) +
          ∫ z, familyTerm a Φ G₄ k p z ∂(μ.prod volume) := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
      ((integral_add ((hint hG₁ hGc₁).add (hint hG₃ hGc₃)) (hint hG₄ hGc₄)).trans
        (congrArg (· + _) (integral_add (hint hG₁ hGc₁) (hint hG₃ hGc₃))))
    simp only [familyTerm, hsum, Pi.add_apply]
    ring
  have hl : Continuous fun q : Q => ((0 : W), (q, p)) := by fun_prop
  have hint' {g : W × (Q × P) → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
      Integrable (fun q => wave k (Φ (0, (q, p))) * g (0, (q, p))) μ := by
    refine (((contDiff_wave k).continuous.comp (hΦ.continuous.comp hl)).mul
      (hg.continuous.comp hl)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (hgc.isCompact.image
      (by fun_prop : Continuous fun x : W × (Q × P) => x.2.1)) fun q hq => ?_
    have h5 : ((0 : W), (q, p)) ∉ tsupport g := fun h5 => hq ⟨_, h5, rfl⟩
    simp [image_eq_zero_of_notMem_tsupport h5]
  have e₂ : ∫ q, wave k (Φ (0, (q, p))) * G (0, (q, p)) ∂μ =
      (∫ q, wave k (Φ (0, (q, p))) * G₁ (0, (q, p)) ∂μ) +
        ∫ q, wave k (Φ (0, (q, p))) * G₃ (0, (q, p)) ∂μ := by
    rw [← integral_add (hint' hG₁ hGc₁) (hint' hG₃ hGc₃)]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have h5 : β (0 : W) = 1 := β.one_of_mem_closedBall (by simp [β.rIn_pos.le])
    simp only [hsum (0, (q, p)), G₄, h5]
    simp
    ring
  have hc₀ : ‖((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W‖ ≤ (2 * Real.pi) ^ finrank ℝ W := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hk) _
  rw [e₁, e₂]
  have b₁ := h₁ p k hk
  obtain ⟨b₃, b₃'⟩ := h₃ p k hk
  have b₄ := h₄ p k hk
  have b₅ := mul_le_mul hc₀ (b₃' 0) (norm_nonneg _) (by positivity)
  rw [← norm_mul] at b₅
  generalize ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W = c₀ at b₁ b₅ ⊢
  calc _ = ‖((∫ z, familyTerm a Φ G₁ k p z ∂(μ.prod volume)) -
          c₀ * ∫ q, wave k (Φ (0, (q, p))) * G₁ (0, (q, p)) ∂μ) +
        (∫ z, familyTerm a Φ G₃ k p z ∂(μ.prod volume)) +
        (∫ z, familyTerm a Φ G₄ k p z ∂(μ.prod volume)) -
        c₀ * ∫ q, wave k (Φ (0, (q, p))) * G₃ (0, (q, p)) ∂μ‖ := by
          congr 1
          ring
    _ ≤ D₁ / k ^ N + D₃ / k ^ N + D₄ / k ^ N + (2 * Real.pi) ^ finrank ℝ W * (D₃ / k ^ N) :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add b₁ b₃)) b₄)) b₅)
    _ = _ := by ring

end HearingTetrahedra.Wave.RowEvaluation
