import HearingTetrahedra.Wave.RowEvaluation.FluxMoment

/-!
# Matching of the transverse frequencies at a section with a free gap

Near a section two plane waves with almost the same direction meet, and a short free gap
separates the two marks. The phase depends on the transverse frequency, the circle coordinate,
the longitudinal position, the displacement of the two marks, the frequency relative to the
direction, and the short time. Its slope in the transverse frequency is small, so that the
transverse frequencies match uniformly in all other variables.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The parameters of the phase apart from the time: the circle coordinate, the longitudinal
position, the displacement and the relative frequency. -/
abbrev FluxParam (V : Type*) := ℝ × (ℝ × (V × V))

/-- The phase at a section with a free gap of length `s`. The function `n` is a smooth norm,
`Ψ` is the length of the closed path, `ζ` is the longitudinal difference of the two directions,
and `ν` is the direction of the incoming plane wave. -/
def fluxPhase (n : V → ℝ) (Ψ ζ : W × ℝ → ℝ) (ν : W × ℝ → V) (s : ℝ) (x : W × FluxParam V) : ℝ :=
  x.2.2.1 * ζ (x.1, x.2.1) + Ψ (x.1, x.2.1) +
    (⟪x.2.2.2.1, x.2.2.2.2⟫ + -(s * n (ν (x.1, x.2.1) - x.2.2.2.2)))

/-- The phase is jointly smooth. -/
theorem contDiff_fluxPhase {n : V → ℝ} (hn : ContDiff ℝ ∞ n) {Ψ ζ : W × ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ) {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ fun z : W × (FluxParam V × ℝ) => fluxPhase n Ψ ζ ν z.2.2 (z.1, z.2.1) := by
  have h1 : ContDiff ℝ ∞ fun z : W × (FluxParam V × ℝ) => (z.1, z.2.1.1) := by fun_prop
  unfold fluxPhase
  refine ((ContDiff.mul (by fun_prop) (hζ.comp h1)).add (hΨ.comp h1)).add
    ((ContDiff.inner ℝ (by fun_prop) (by fun_prop)).add
      (ContDiff.mul (by fun_prop) (hn.comp ((hν.comp h1).sub (by fun_prop)))).neg)

/-- The slope of the phase in the transverse frequency. -/
theorem hasFDerivAt_fluxPhase {n : V → ℝ} (hn : ContDiff ℝ ∞ n) {Ψ ζ : W × ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ) {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν) (s : ℝ)
    (w : W) (q : FluxParam V) :
    HasFDerivAt (fun w => fluxPhase n Ψ ζ ν s (w, q))
      (q.2.1 • (fderiv ℝ ζ (w, q.1)).comp (ContinuousLinearMap.inl ℝ W ℝ) +
        (fderiv ℝ Ψ (w, q.1)).comp (ContinuousLinearMap.inl ℝ W ℝ) +
          -(s • ((fderiv ℝ n (ν (w, q.1) - q.2.2.2)).comp (fderiv ℝ ν (w, q.1))).comp
            (ContinuousLinearMap.inl ℝ W ℝ))) w := by
  have hi := hasFDerivAt_prodMk_left (𝕜 := ℝ) w q.1
  have h1 := ((hζ.differentiable (by simp) (w, q.1)).hasFDerivAt.comp w hi).const_mul q.2.1
  have h2 := (hΨ.differentiable (by simp) (w, q.1)).hasFDerivAt.comp w hi
  have h3 := ((hν.differentiable (by simp) (w, q.1)).hasFDerivAt.comp w hi).sub_const q.2.2.2
  have h4 := (((hn.differentiable (by simp) (ν (w, q.1) - q.2.2.2)).hasFDerivAt.comp w
    h3).const_mul s).neg.const_add ⟪q.2.2.1, q.2.2.2⟫
  exact (h1.add h2).add h4

/-- The slope in the transverse frequency is small for small directions and small times. -/
theorem exists_fluxPhase_slope [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
    {n : V → ℝ} (hn : ContDiff ℝ ∞ n) {Ψ ζ : W × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hζ : ContDiff ℝ ∞ ζ) {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν)
    (hΨ0 : ∀ e : W, fderiv ℝ Ψ 0 (e, 0) = 0) (hζ0 : ∀ e : W, fderiv ℝ ζ 0 (e, 0) = 0)
    {r : ℝ} (hr : 0 < r) (Z : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧
      ∀ (w : W) (q : FluxParam V) (s : ℝ), ‖(w, q.1)‖ ≤ δ → |q.2.1| ≤ Z → ‖q.2.2.2‖ ≤ 1 →
        |s| ≤ 2 * η → ∀ e : W, |fderiv ℝ (fun z : W × (FluxParam V × ℝ) =>
          fluxPhase n Ψ ζ ν z.2.2 (z.1, z.2.1)) (w, (q, s)) (e, 0)| ≤ r * ‖e‖ := by
  let i := ContinuousLinearMap.inl ℝ W ℝ
  have hc {f : W × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ e : W, fderiv ℝ f 0 (e, 0) = 0)
      {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in 𝓝 (0 : W × ℝ), ‖(fderiv ℝ f x).comp i‖ < ε := by
    have h1 : Continuous fun x => ‖(fderiv ℝ f x).comp i‖ :=
      ((hf.continuous_fderiv (by simp)).clm_comp continuous_const).norm
    have h2 : (fderiv ℝ f 0).comp i = 0 := by
      ext e
      simpa [i] using h0 e
    have h3 := h1.tendsto 0
    rw [h2, norm_zero] at h3
    exact h3.eventually (gt_mem_nhds hε)
  let Z' := |Z| + 1
  have hZ' : 0 < Z' := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hc hΨ hΨ0 (by positivity : 0 < r / 3)).and (hc hζ hζ0 (by positivity : 0 < r / (3 * Z'))))
  have hKc : Continuous fun x : (W × ℝ) × V =>
      ((fderiv ℝ n (ν x.1 - x.2)).comp (fderiv ℝ ν x.1)).comp i :=
    (((hn.continuous_fderiv (by simp)).comp ((hν.continuous.comp continuous_fst).sub
      continuous_snd)).clm_comp ((hν.continuous_fderiv (by simp)).comp continuous_fst)).clm_comp
        continuous_const
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : W × ℝ) 1).prod
    (isCompact_closedBall (0 : V) 1)).exists_bound_of_continuousOn hKc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0
    ⟨Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one⟩)
  refine ⟨min (δ / 2) 1, by positivity, r / (6 * (M + 1)), by positivity,
    fun w q s hw hz hv hs e => ?_⟩
  have hx : (w, q.1) ∈ Metric.ball (0 : W × ℝ) δ := by
    rw [mem_ball_zero_iff]
    linarith [min_le_left (δ / 2) 1]
  have h0 := ((contDiff_fluxPhase hn hΨ hζ hν).differentiable (by simp)
    (w, (q, s))).hasFDerivAt.comp w (hasFDerivAt_prodMk_left (𝕜 := ℝ) w (q, s))
  have h1 := HasFDerivAt.unique (f := fun w => fluxPhase n Ψ ζ ν s (w, q)) h0
    (hasFDerivAt_fluxPhase hn hΨ hζ hν s w q)
  have h2 := congrArg (fun T => T e) h1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h2
  rw [h2]
  have a1 := (hball _ hx).1.le
  have a2 := (hball _ hx).2.le
  have a3 := hM ((w, q.1), q.2.2.2) ⟨mem_closedBall_zero_iff.mpr (hw.trans (min_le_right _ _)),
    mem_closedBall_zero_iff.mpr hv⟩
  have hz' : |q.2.1| ≤ Z' := hz.trans (by linarith [le_abs_self Z])
  refine (ContinuousLinearMap.le_opNorm (_ : W →L[ℝ] ℝ) e).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (norm_add₃_le).trans ?_
  rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have b1 : |q.2.1| * ‖(fderiv ℝ ζ (w, q.1)).comp i‖ ≤ r / 3 := by
    calc _ ≤ Z' * (r / (3 * Z')) := mul_le_mul hz' a2 (norm_nonneg _) hZ'.le
      _ = r / 3 := by field_simp
  have b2 : |s| * ‖((fderiv ℝ n (ν (w, q.1) - q.2.2.2)).comp (fderiv ℝ ν (w, q.1))).comp i‖ ≤
      r / 3 := by
    calc _ ≤ 2 * (r / (6 * (M + 1))) * (M + 1) :=
          mul_le_mul hs (a3.trans (by linarith)) (norm_nonneg _) (by positivity)
      _ = r / 3 := by field_simp; ring
  linarith

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W]
  [MeasurableSpace V] [BorelSpace V]

/-- Matching of the transverse frequency at a section with a free gap. The amplitude is a
product of a function `H` of the directions with small support and a function `T` of the
longitudinal position, the displacement and the relative frequency. -/
theorem exists_flux_match {n : V → ℝ} (hn : ContDiff ℝ ∞ n) {Ψ ζ : W × ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ) {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν)
    (hΨ0 : ∀ e : W, fderiv ℝ Ψ 0 (e, 0) = 0) (hζ0 : ∀ e : W, fderiv ℝ ζ 0 (e, 0) = 0)
    {R : ℝ} (hR : 0 < R) (Z : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧
      ∀ H : W × ℝ → ℂ, ContDiff ℝ ∞ H → tsupport H ⊆ Metric.ball 0 δ →
      ∀ T : ℝ × (V × V) → ℂ, ContDiff ℝ ∞ T → HasCompactSupport T →
        (∀ t ∈ tsupport T, |t.1| ≤ Z ∧ ‖t.2.2‖ ≤ 1) →
      ∀ a : W → ℂ, Continuous a → HasCompactSupport a → (∀ y, ‖y‖ < R → a y = 1) →
      ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ η → ∀ k : ℝ, 1 ≤ k →
        ‖(∫ q : FluxParam V, ∫ y, a y * planeSum (fluxPhase n Ψ ζ ν s)
            (fun x => H (x.1, x.2.1) * T x.2.2) k y q) -
          ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W * ∫ q : FluxParam V,
            wave k (fluxPhase n Ψ ζ ν s (0, q)) * (H (0, q.1) * T q.2)‖ ≤ D / k ^ N := by
  obtain ⟨δ, hδ, η, hη, hslope⟩ := exists_fluxPhase_slope hn hΨ hζ hν hΨ0 hζ0 (half_pos hR) Z
  refine ⟨δ, hδ, η, hη, fun H hH hHs T hT hTc hTs a ha hac hone N => ?_⟩
  obtain ⟨χ, hχ1, hχ2, hχ3, hχ4⟩ := PeriodicTrace.exists_smooth_selector
    (isCompact_closedBall (0 : ℝ) η) (Metric.isOpen_ball (x := (0 : ℝ)) (ε := 2 * η)).isClosed_compl
      (by rw [disjoint_compl_right_iff_subset]
          exact Metric.closedBall_subset_ball (by linarith))
  have hχs : tsupport χ ⊆ Metric.ball 0 (2 * η) := by
    intro z hz
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (hχ4 z h) hz
  have hHc : HasCompactSupport H := (isCompact_closedBall (0 : W × ℝ) δ).of_isClosed_subset
    (isClosed_tsupport _) (hHs.trans Metric.ball_subset_closedBall)
  let G₀ : W × FluxParam V → ℂ := fun x => H (x.1, x.2.1) * T x.2.2
  let G : W × (FluxParam V × ℝ) → ℂ := fun z => G₀ (z.1, z.2.1) * (χ z.2.2 : ℂ)
  have hG₀ : ContDiff ℝ ∞ G₀ := (hH.comp (by fun_prop)).mul (hT.comp (by fun_prop))
  have hG : ContDiff ℝ ∞ G := (hG₀.comp (by fun_prop)).mul
    (Complex.ofRealCLM.contDiff.comp (hχ1.comp (by fun_prop)))
  let e : ((W × ℝ) × (ℝ × (V × V))) × ℝ → W × (FluxParam V × ℝ) :=
    fun z => (z.1.1.1, ((z.1.1.2, z.1.2), z.2))
  have he : Continuous e := by fun_prop
  have hK : IsCompact (e '' ((tsupport H ×ˢ tsupport T) ×ˢ tsupport χ)) :=
    ((hHc.isCompact.prod hTc.isCompact).prod hχ2.isCompact).image he
  have hGs : tsupport G ⊆ e '' ((tsupport H ×ˢ tsupport T) ×ˢ tsupport χ) := by
    refine closure_minimal (fun z hz => ?_) hK.isClosed
    refine ⟨(((z.1, z.2.1.1), z.2.1.2), z.2.2), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact subset_tsupport H fun h => hz (by simp [G, G₀, h])
    · exact subset_tsupport T fun h => hz (by simp [G, G₀, h])
    · exact subset_tsupport χ fun h => hz (by simp [G, h])
  obtain ⟨D, hD⟩ := exists_matching_bound (contDiff_fluxPhase hn hΨ hζ hν) hG
    (hK.of_isClosed_subset (isClosed_tsupport _) hGs) ha hac (half_pos hR).le (half_lt_self hR)
      (fun z hz e' => by
        obtain ⟨⟨⟨x, t⟩, s⟩, ⟨⟨hx, ht⟩, hs⟩, rfl⟩ := hGs hz
        exact hslope x.1 (x.2, t) s (mem_ball_zero_iff.mp (hHs hx)).le (hTs t ht).1 (hTs t ht).2
          (mem_ball_zero_iff.mp (hχs hs)).le e') hone N
  -- the parameters range over a compact set
  let S : Set (FluxParam V) := (Prod.snd '' tsupport H) ×ˢ tsupport T
  have hS : IsCompact S := (hHc.isCompact.image continuous_snd).prod hTc.isCompact
  have hzero (w : W) (q : FluxParam V) (hq : q ∉ S) : G₀ (w, q) = 0 := by
    by_contra h
    refine hq ⟨⟨(w, q.1), subset_tsupport H fun h0 => h (by simp [G₀, h0]), rfl⟩,
      subset_tsupport T fun h0 => h (by simp [G₀, h0])⟩
  refine ⟨|D| * volume.real S, by positivity, fun s hs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hχ0 : χ s = 1 := (hχ3 s (by simpa using hs)).self_of_nhds
  have hsum (y : W) (q : FluxParam V) : planeSum (fluxPhase n Ψ ζ ν s) G₀ k y q =
      planeSum (fun z : W × (FluxParam V × ℝ) => fluxPhase n Ψ ζ ν z.2.2 (z.1, z.2.1)) G k y
        (q, s) := by
    simp only [planeSum, G, hχ0, Complex.ofReal_one, mul_one]
  have hpt (q : FluxParam V) : ‖(∫ y, a y * planeSum (fluxPhase n Ψ ζ ν s) G₀ k y q) -
      ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W *
        (wave k (fluxPhase n Ψ ζ ν s (0, q)) * G₀ (0, q))‖ ≤ |D| / k ^ N := by
    have h1 := hD (q, s) k hk
    simp only [← hsum] at h1
    have h2 : G (0, (q, s)) = G₀ (0, q) := by simp only [G, hχ0, Complex.ofReal_one, mul_one]
    rw [h2] at h1
    refine h1.trans ?_
    gcongr
    exact le_abs_self D
  have hφs : Continuous (fluxPhase n Ψ ζ ν s) :=
    (contDiff_fluxPhase hn hΨ hζ hν).continuous.comp
      (by fun_prop : Continuous fun x : W × FluxParam V => (x.1, (x.2, s)))
  have hG₀c : HasCompactSupport G₀ := by
    refine HasCompactSupport.intro ((hHc.isCompact.image continuous_fst).prod hS) fun x hx => ?_
    by_contra h
    refine hx ⟨⟨(x.1, x.2.1), subset_tsupport H fun h0 => h (by simp [G₀, h0]), rfl⟩, ?_⟩
    by_contra h1
    exact h (hzero x.1 x.2 h1)
  have hJ : Continuous fun z : FluxParam V × W =>
      a z.2 * planeSum (fluxPhase n Ψ ζ ν s) G₀ k z.2 z.1 :=
    (ha.comp continuous_snd).mul ((continuous_planeSum hφs hG₀.continuous hG₀c k).comp
      (by fun_prop : Continuous fun z : FluxParam V × W => (z.2, z.1)))
  have hJc : HasCompactSupport fun z : FluxParam V × W =>
      a z.2 * planeSum (fluxPhase n Ψ ζ ν s) G₀ k z.2 z.1 := by
    refine HasCompactSupport.intro (hS.prod hac.isCompact) fun z hz => ?_
    by_cases h1 : z.1 ∈ S
    · have h2 : z.2 ∉ tsupport a := fun h2 => hz ⟨h1, h2⟩
      simp [image_eq_zero_of_notMem_tsupport h2]
    · simp [planeSum, hzero _ _ h1]
  have hi1 : Integrable fun q : FluxParam V =>
      ∫ y, a y * planeSum (fluxPhase n Ψ ζ ν s) G₀ k y q := by
    have h1 : Integrable (fun z : FluxParam V × W =>
        a z.2 * planeSum (fluxPhase n Ψ ζ ν s) G₀ k z.2 z.1)
          ((volume : Measure (FluxParam V)).prod volume) := hJ.integrable_of_hasCompactSupport hJc
    exact h1.integral_prod_left
  have hi2 : Integrable fun q : FluxParam V => ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W *
      (wave k (fluxPhase n Ψ ζ ν s (0, q)) * G₀ (0, q)) := by
    have hl : Continuous fun q : FluxParam V => ((0 : W), q) := by fun_prop
    refine (continuous_const.mul (((contDiff_wave k).continuous.comp (hφs.comp hl)).mul
      (hG₀.continuous.comp hl))).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro hS fun q hq => by simp [hzero 0 q hq]
  rw [← integral_const_mul, ← integral_sub hi1 hi2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun q hq => by
      simp [planeSum, hzero _ q hq]]
  refine (norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun q _ => hpt q).trans_eq ?_
  ring

end HearingTetrahedra.Wave.RowEvaluation
