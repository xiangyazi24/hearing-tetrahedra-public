import HearingTetrahedra.Wave.RowEvaluation.BaseMoment

/-!
# The aperture of the first mark at the base point

The aperture of the second mark is one on a ball. The aperture of the first mark is a product of
a transverse and a longitudinal bump, small compared with this ball. With this choice the two
marks give the first moment of the law of the short time.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} {ν : Dir → Point}
  {M : Point × Dir → ℝ} {q : Dir → ℂ} {χ : Plane × ℝ → Dir} {J : Plane × ℝ → ℂ}
  {Ψ ζ : Plane × ℝ → ℝ} {ε : ℝ}

/-- The product aperture in the coordinates of the frame. -/
def frameAperture (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) (a : Plane → ℝ)
    (l : ℝ → ℝ) (z : Point) : ℝ := a (frameCoord o p₀ z).1 * l (frameCoord o p₀ z).2

/-- The distance from the base point is bounded by the coordinates. -/
theorem norm_sub_le_frameCoord (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ z : Point) :
    ‖z - p₀‖ ≤ 2 * ‖(frameCoord o p₀ z).1‖ + |(frameCoord o p₀ z).2| := by
  let x := frameCoord o p₀ z
  have h1 : z - p₀ = x.2 • o 0 + (x.1 0 • o 1 + x.1 1 • o 2) := by
    conv_lhs => rw [← framePoint_frameCoord o p₀ z]
    rw [framePoint, add_sub_cancel_left]
  have h2 (i : Fin 2) : ‖x.1 i‖ ≤ ‖x.1‖ := PiLp.norm_apply_le x.1 i
  have h3 (r : ℝ) (i : Fin 3) : ‖r • o i‖ = ‖r‖ := by rw [norm_smul, o.norm_eq_one, mul_one]
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have h4 := norm_add_le (x.1 0 • o 1) (x.1 1 • o 2)
  rw [h3, h3] at h4
  rw [h3, Real.norm_eq_abs]
  change _ ≤ 2 * ‖x.1‖ + |x.2|
  linarith [h2 0, h2 1]

/-- The support of a product aperture is near the base point. -/
theorem tsupport_frameAperture (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point)
    {a : Plane → ℝ} {l : ℝ → ℝ} {r : ℝ} (ha : tsupport a ⊆ Metric.closedBall 0 r)
    (hl : tsupport l ⊆ Metric.closedBall 0 r) :
    tsupport (frameAperture o p₀ a l) ⊆ Metric.closedBall p₀ (3 * r) := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  have h1 : a (frameCoord o p₀ z).1 ≠ 0 := fun h => hz (by simp [frameAperture, h])
  have h2 : l (frameCoord o p₀ z).2 ≠ 0 := fun h => hz (by simp [frameAperture, h])
  have h3 := mem_closedBall_zero_iff.mp (ha (subset_tsupport a h1))
  have h4 := mem_closedBall_zero_iff.mp (hl (subset_tsupport l h2))
  rw [Real.norm_eq_abs] at h4
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith [norm_sub_le_frameCoord o p₀ z]

/-- The marks at the base point. The aperture `c` of the second mark is one near the base point.
There are an aperture `c₀` of the first mark with small support and a bound for the width of the
step such that the integral over both marks and the short time is the first moment of the law
times the integral over the closed directions. -/
theorem exists_base_moment (hS : SectionData o p₀ ν M q χ J Ψ ζ ε) (e : Point ≃ᵃⁱ[ℝ] Point)
    {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c) (hc1 : c =ᶠ[𝓝 p₀] 1)
    {R' : ℝ} (hR' : 0 < R') {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ c₀ : Point → ℝ, ContDiff ℝ ∞ c₀ ∧ HasCompactSupport c₀ ∧ tsupport c₀ ⊆ Metric.ball p₀ R' ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ z, ‖z - p₀‖ < r₀ → c₀ z = 1) ∧ ∀ r₁, 0 < r₁ → r₁ < r₀ → ∀ f,
        StepFunction r₁ f → ∃ β : ℝ → ℂ, ContDiff ℝ ∞ β ∧ tsupport β ⊆ Metric.ball 0 δ₀ ∧
          β =ᶠ[𝓝 0] 1 ∧ ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ κ : ℝ → ℂ, Continuous κ →
            (∃ A, 0 ≤ A ∧ TestBound κ A) → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
              ‖baseIntegral e c₀ c f p₀ (o 0) κ k (fun x => dirWave ν M q k x.1 x.2) -
                ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * ((∫ s : ℝ, (s : ℂ) * κ s) * ∫ u : ℝ,
                  wave k (Ψ (0, u)) * (β u * (J (0, u) * q (χ (0, u))) *
                    ((⟪ν (χ (0, u)), o 0⟫ : ℝ) : ℂ)))‖ ≤ D / k ^ N * ∫ s, ‖κ s‖ := by
  obtain ⟨σ', hσ', hball⟩ := Metric.eventually_nhds_iff.mp hc1
  let σ := min σ' R'
  have hσ : 0 < σ := lt_min hσ' hR'
  obtain ⟨a, ha, hac, has, ha1, _⟩ := exists_unit_bump (V := Plane) (r := σ / 16) (R := σ / 8)
    (by positivity) (by linarith)
  obtain ⟨l, hl, hlc, hls, hl1, _⟩ := exists_unit_bump (V := ℝ) (r := σ / 16) (R := σ / 8)
    (by positivity) (by linarith)
  obtain ⟨C, hC, hCc, hCs, hC1, _⟩ := exists_unit_bump (V := Point) (r := σ / 64) (R := σ / 32)
    (by positivity) (by linarith)
  obtain ⟨b, hb, hbc, hbs, hb1, hb2⟩ := exists_unit_bump (V := Point) (r := 1 / 16) (R := 1 / 8)
    (by norm_num) (by norm_num)
  let c₀ := frameAperture o p₀ a l
  have hfr := contDiff_frameCoord o p₀
  have hc₀ : ContDiff ℝ ∞ c₀ := (ha.comp (contDiff_fst.comp hfr)).mul
    (hl.comp (contDiff_snd.comp hfr))
  have hc₀s := tsupport_frameAperture o p₀ has hls
  have hc₀c : HasCompactSupport c₀ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hc₀s
  refine ⟨c₀, hc₀, hc₀c, hc₀s.trans (Metric.closedBall_subset_ball (by
    linarith [min_le_right σ' R'])), σ / 32, by positivity, fun z hz => ?_,
      fun r₁ hr₁ hr₁σ f hf => ?_⟩
  · have h (i : Fin 3) : |⟪z - p₀, o i⟫| ≤ ‖z - p₀‖ := by
      have := abs_real_inner_le_norm (z - p₀) (o i)
      rwa [o.norm_eq_one, mul_one] at this
    have h1 : ‖(frameCoord o p₀ z).1‖ ≤ σ / 16 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      change ‖⟪z - p₀, o 1⟫‖ ^ 2 + ‖⟪z - p₀, o 2⟫‖ ^ 2 ≤ _
      have h2 := (h 1).trans hz.le
      have h3 := (h 2).trans hz.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg ⟪z - p₀, o 1⟫, abs_nonneg ⟪z - p₀, o 2⟫]
    have h2 : ‖(frameCoord o p₀ z).2‖ ≤ σ / 16 := (h 0).trans (hz.le.trans (by linarith))
    simp only [c₀, frameAperture, ha1 _ h1, hl1 _ h2, mul_one]
  have cast {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → ℝ}
      (h1 : ContDiff ℝ ∞ g) (h2 : HasCompactSupport g) : ContDiff ℝ ∞ (fun y => (g y : ℂ)) ∧
        HasCompactSupport (fun y => (g y : ℂ)) ∧ tsupport (fun y => (g y : ℂ)) ⊆ tsupport g :=
    ⟨Complex.ofRealCLM.contDiff.comp h1, h2.comp_left (g := Complex.ofReal) rfl,
      closure_mono fun y hy h => hy (by simp [h])⟩
  obtain ⟨ha', hac', _⟩ := cast ha hac
  obtain ⟨hl', hlc', _⟩ := cast hl hlc
  obtain ⟨hC', hCc', hCs'⟩ := cast hC hCc
  obtain ⟨hb', hbc', hbs'⟩ := cast hb hbc
  have hbs2 : tsupport (fun y => (b y : ℂ)) ⊆ Metric.ball 0 (1 / 4) :=
    (hbs'.trans hbs).trans (Metric.closedBall_subset_ball (by norm_num))
  have hb1' : (fun y => (b y : ℂ)) =ᶠ[𝓝 0] 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Point) (by norm_num : (0 : ℝ) < 1 / 16)]
      with w hw
    simp [hb1 w (mem_closedBall_zero_iff.mp hw)]
  obtain ⟨χ', hχ', hχs, hχ1, η₁, hη₁, hflux⟩ := exists_section_flux hS.length hS.slope
    (hS.dir.comp hS.chart) hS.length_zero hS.slope_zero hS.radius hS.unit_near hS.slope_closed
    (hS.jacobian.mul (hS.density.comp hS.chart)) hS.chart_compact
    (fun x hx => hS.unit _ (right_ne_zero_of_mul hx)) hS.length_crit hS.slope_crit
    (R := σ / 16) (by positivity) hl' hlc' hC' hCc' (ρ₀ := σ / 64) (by positivity)
    (fun r hr => by rw [hC1 r hr.le, Complex.ofReal_one]) hf.smooth (r₁ := r₁) (ρ := σ / 32)
    hf.zero hf.one (fun z hz => by
      rw [hl1 z (by rw [Real.norm_eq_abs]; linarith), Complex.ofReal_one]) (o.norm_eq_one 0)
    (hCs'.trans hCs) hb' hbs2 hb1' ha' hac' (fun y hy => by
      rw [ha1 y hy.le, Complex.ofReal_one]) hδ₀
  obtain ⟨η₂, hη₂, hker⟩ := exists_base_kernel e hc hcc hf.smooth p₀ (o 0) hc₀.continuous hc₀c
    (ρ := σ / 64) (by positivity) (fun x hx r hr => by
      refine hball ?_
      have h1 := Metric.mem_closedBall.mp (hc₀s hx)
      rw [dist_eq_norm] at h1 ⊢
      have h2 := norm_add_le (x - p₀) r
      rw [show x - p₀ + r = x + r - p₀ by abel] at h2
      linarith [min_le_left σ' R']) hC'.continuous hCc'
    (fun r hr => by rw [hC1 r hr.le, Complex.ofReal_one]) hS.dir hS.shift hS.density.continuous
    hS.compact hS.unit
  have hi : Continuous fun u : ℝ => ((0 : Plane), u) := by fun_prop
  refine ⟨fun u => (χ' (0, u) : ℂ), Complex.ofRealCLM.contDiff.comp (hχ'.comp (by fun_prop)), ?_,
    ?_, min η₁ η₂, lt_min hη₁ hη₂, fun N => ?_⟩
  · refine (closure_minimal (fun u hu => ?_) ((isClosed_tsupport χ').preimage hi)).trans
      fun u hu => ?_
    · exact subset_tsupport χ' fun h => hu (by simp [h])
    · have h := mem_ball_zero_iff.mp (hχs hu)
      rw [Prod.norm_def] at h
      exact mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt h)
  · filter_upwards [hi.continuousAt.eventually hχ1] with u hu
    simp [hu]
  obtain ⟨D₁, hD₁, h₁⟩ := hflux (N + 3)
  obtain ⟨D₂, hD₂, h₂⟩ := hker (fun y => (b y : ℂ)) hb' hbs2 (1 / 16) (by norm_num)
    (fun w hw => by rw [hb1 w hw.le, Complex.ofReal_one]) hb2 N
  refine ⟨D₂ + D₁, by positivity, fun κ hκ hκA hκs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  have hsub {η' : ℝ} (h : min η₁ η₂ ≤ η') : tsupport κ ⊆ Icc (-η') η' :=
    hκs.trans (Icc_subset_Icc (neg_le_neg h) h)
  have h3 := h₂ κ hκ hκA (hsub (min_le_right _ _)) k hk
  have h4 := integral_base_section o p₀ hS.dir hS.shift hS.density.continuous hS.compact hS.change
    hS.phase ha'.continuous hac' hl'.continuous hlc' hC'.continuous hCc' hf.smooth.continuous
    hb'.continuous hbc' hκ hκc k
  have h5 := moment_bound (continuous_section_time hS.length.continuous hS.slope.continuous
    (hS.dir.comp hS.chart).continuous (hS.jacobian.mul (hS.density.comp hS.chart)).continuous
    hS.chart_compact hl'.continuous hlc' hC'.continuous hCc' hf.smooth.continuous (o 0)
    hb'.continuous hbc' ha'.continuous hac' k) hk0 (N := N) (fun s hs => by
      have h6 := h₁ s (hs.trans (min_le_left _ _)) k hk
      simpa only [finrank_euclideanSpace_fin, Nat.reduceAdd] using h6) hκ hκs
  have h7 : baseKernelIntegral c₀ (fun y => (C y : ℂ)) f p₀ (o 0) (fun y => (b y : ℂ)) ν M q κ k =
      _ := Eq.trans (integral_congr_ae (ae_of_all _ fun z => by
        simp only [c₀, frameAperture, Complex.ofReal_mul]; rfl)) h4
  rw [h7] at h3
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h3 h5).trans_eq ?_)
  ring

end HearingTetrahedra.Wave.RowEvaluation
