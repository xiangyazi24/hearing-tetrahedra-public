import HearingTetrahedra.Wave.WedgeFrontKernel.SheetReference

/-!
# The front kernel of a wedge near a diffracted ray

For reference azimuths that are not optical, the tested half-wave operator of the wedge modes is
the superposition of plane waves with the density of the front kernel, up to every power of the
frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The front kernel is continuous in the two points. -/
theorem continuous_frontKernel {ν ψ φ : ℝ} {b : (Fin 3 → ℝ) → ℝ} (hb : Continuous b)
    (hc : HasCompactSupport b) (hs : tsupport b ⊆ frontRegion ν ψ φ) (K : ℝ) :
    Continuous fun z : Point × Point => frontKernel ν ψ φ b K z.1 z.2 := by
  have h1 : Continuous fun d : Fin 3 → ℝ =>
      Complex.I * ((b d * frontDensity ν ψ φ d /
        (radialCosine (d 0) (d 1) * radialCosine (d 0) (d 2)) : ℝ) : ℂ) := by
    have h2 := (continuous_frontPiece hb hs 0 0 0)
    refine h2.congr fun d => ?_
    simp [frontPiece, wave]
  have h3 : Continuous fun q : (Point × Point) × (Fin 3 → ℝ) =>
      frontPhase ψ φ q.1.1 q.1.2 q.2 := by
    unfold frontPhase radialCosine radialPart angularPart
    fun_prop
  have h4 : Continuous (uncurry fun (z : Point × Point) (d : Fin 3 → ℝ) =>
      frontPiece ν ψ φ b K z.1 z.2 d) :=
    ((contDiff_wave K).continuous.comp h3).mul (h1.comp continuous_snd)
  have h5 := continuous_parametric_integral_of_continuous (μ := volume) h4 hc.isCompact
  refine continuous_const.mul (h5.congr fun z => ?_)
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun d hd =>
    frontPiece_eq_zero K z.1 z.2 hd

/-- The regular pairs of directions form a neighbourhood of a direction whose angular
components vanish. -/
theorem frontRegion_mem_nhds {ν ψ φ s : ℝ} (hs : s ^ 2 < 1) (h1 : RegularAzimuth ν (ψ - φ))
    (h2 : RegularAzimuth ν (ψ + φ)) : frontRegion ν ψ φ ∈ 𝓝 (![s, 0, 0] : Fin 3 → ℝ) := by
  have e1 : (![s, 0, 0] : Fin 3 → ℝ) 1 = 0 := rfl
  have e2 : (![s, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have p1 : 0 < 1 - (![s, 0, 0] : Fin 3 → ℝ) 0 ^ 2 - (![s, 0, 0] : Fin 3 → ℝ) 1 ^ 2 := by
    simpa using hs
  have p2 : 0 < 1 - (![s, 0, 0] : Fin 3 → ℝ) 0 ^ 2 - (![s, 0, 0] : Fin 3 → ℝ) 2 ^ 2 := by
    simpa using hs
  have z (t : ℝ) : rayAzimuth t ((![s, 0, 0] : Fin 3 → ℝ) 0) 0 = t := by simp [rayAzimuth]
  have a1 := continuousAt_rayAzimuth ψ 0 1 p1
  have a2 := continuousAt_rayAzimuth φ 0 2 p2
  have c1 : Continuous fun d : Fin 3 → ℝ => 1 - d 0 ^ 2 - d 1 ^ 2 := by fun_prop
  have c2 : Continuous fun d : Fin 3 → ℝ => 1 - d 0 ^ 2 - d 2 ^ 2 := by fun_prop
  have b1 := (a1.sub a2).preimage_mem_nhds ((isOpen_regularAzimuth ν).mem_nhds (by
    change RegularAzimuth ν (rayAzimuth ψ _ ((![s, 0, 0] : Fin 3 → ℝ) 1) -
      rayAzimuth φ _ ((![s, 0, 0] : Fin 3 → ℝ) 2))
    rw [e1, e2, z, z]
    exact h1))
  have b2 := (a1.add a2).preimage_mem_nhds ((isOpen_regularAzimuth ν).mem_nhds (by
    change RegularAzimuth ν (rayAzimuth ψ _ ((![s, 0, 0] : Fin 3 → ℝ) 1) +
      rayAzimuth φ _ ((![s, 0, 0] : Fin 3 → ℝ) 2))
    rw [e1, e2, z, z]
    exact h2))
  filter_upwards [c1.continuousAt.eventually_const_lt p1, c2.continuousAt.eventually_const_lt p2,
    b1, b2] with d d1 d2 d3 d4
  exact ⟨d1, d2, d3, d4⟩

/-- The cosine kernel agrees with the front kernel near the reference points, if both
sheets do and the cosine kernel is a difference over hyperbolic paths. -/
theorem rapidNear_frontKernel {β ψ φ : ℝ} {κ κ' : Direction → ℝ}
    (hκ : ∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1)
    (hκ' : ∀ q ∈ tsupport κ', |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1)
    (hc : HasCompactSupport κ) (hc' : HasCompactSupport κ') {ρ : ℝ → ℝ} {b : (Fin 3 → ℝ) → ℝ}
    (hb : Continuous b) (hbc : HasCompactSupport b)
    (hbs : tsupport b ⊆ frontRegion (Real.pi / β) ψ φ) {x₀ y₀ : Point}
    (h1 : SheetComparison (Real.pi / β) ψ φ 1 κ ρ b x₀ y₀)
    (h2 : SheetComparison (Real.pi / β) ψ φ (-1) κ' ρ b x₀ y₀)
    (h3 : ∀ᶠ z in 𝓝 (x₀, y₀), ∀ K : ℝ,
      spectralKernel β (cosineTransform (timeTest ρ K)) z.1 z.2 =
        hyperbolicSide (Real.pi / β) ρ (pairParam ψ φ 1 z.1 z.2).1 K -
          hyperbolicSide (Real.pi / β) ρ (pairParam ψ φ (-1) z.1 z.2).1 K) :
    RapidNear (x₀, y₀) fun z K => spectralKernel β (cosineTransform (timeTest ρ K)) z.1 z.2 -
      frontKernel (Real.pi / β) ψ φ b K z.1 z.2 := by
  obtain ⟨u1, v1⟩ := h1
  obtain ⟨u2, v2⟩ := h2
  refine (v1.sub v2).congr ?_
  filter_upwards [u1, u2, h3] with z z1 z2 z3 K _
  rw [z3 K, frontKernel_eq hκ hκ' hc hc' hb hbc hbs z1.1 z2.1 (z1.2 K) (z2.2 K)]
  ring

/-- The polar coordinates of a point given in polar form. -/
theorem polar_point {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {r ψ : ℝ} (hr : 0 < r) (hψ : ψ ∈ Ioo 0 β)
    {x : Point} (hx : planePart x = (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) :
    0 < ‖planePart x‖ ∧ x ∈ wedgeSet β ∧ planePart x ∈ Complex.slitPlane := by
  have hψπ := hψ.2.trans hβ.2
  have h1 : ‖planePart x‖ = r := by
    rw [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have h2 : Complex.arg (planePart x) = ψ := by
    rw [hx, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hψ.1, Real.pi_pos], hψπ.le⟩
  have h3 : 0 < ‖planePart x‖ := by rwa [h1]
  refine ⟨h3, ?_, Complex.mem_slitPlane_iff_arg.mpr ⟨?_, norm_pos_iff.mp h3⟩⟩
  · change Complex.arg (planePart x) ∈ Ioo 0 β
    rwa [h2]
  · rw [h2]
    exact hψπ.ne

/-- For small windows of the time cutoff and of the direction cutoff, the cosine kernel
agrees with the front kernel near the reference points, and the direction cutoff lives on
regular directions. -/
theorem exists_front_window {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {ψ φ : ℝ} (hψ : ψ ∈ Ioo 0 β)
    (hφ : φ ∈ Ioo 0 β) (hs : RegularAzimuth (Real.pi / β) (ψ - φ))
    (hs' : RegularAzimuth (Real.pi / β) (ψ + φ)) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    {x₀ y₀ : Point} (hx : planePart x₀ = (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))
    (hy : planePart y₀ = (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) {ℓ : ℝ}
    (hℓ : ℓ = Real.sqrt ((r + r') ^ 2 + (x₀ 2 - y₀ 2) ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, WindowCutoff ρ ℓ ε → ∀ b : (Fin 3 → ℝ) → ℝ,
      ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball ![(x₀ 2 - y₀ 2) / ℓ, 0, 0] ε →
        b =ᶠ[𝓝 ![(x₀ 2 - y₀ 2) / ℓ, 0, 0]] 1 → HasCompactSupport b ∧
          tsupport b ⊆ frontRegion (Real.pi / β) ψ φ ∧
          RapidNear (x₀, y₀) fun z K =>
            spectralKernel β (cosineTransform (timeTest ρ K)) z.1 z.2 -
              frontKernel (Real.pi / β) ψ φ b K z.1 z.2 := by
  obtain ⟨p1, w1, s1⟩ := polar_point hβ hr hψ hx
  obtain ⟨p2, w2, s2⟩ := polar_point hβ hr' hφ hy
  have hψ' : ψ ∈ Ioo 0 Real.pi := ⟨hψ.1, hψ.2.trans hβ.2⟩
  have hφ' : φ ∈ Ioo 0 Real.pi := ⟨hφ.1, hφ.2.trans hβ.2⟩
  have b1 := pairParam_base 1 hr hr' hψ' hφ' hx hy
  have b2 := pairParam_base (-1) hr hr' hψ' hφ' hx hy
  have m1 := continuousAt_pairParam ψ φ 1 s1 s2
  have m2 := continuousAt_pairParam ψ φ (-1) s1 s2
  have r1 : RegularAzimuth (Real.pi / β) (ψ - 1 * φ) := by rwa [one_mul]
  have r2 : RegularAzimuth (Real.pi / β) (ψ - -1 * φ) := by
    rwa [neg_one_mul, sub_neg_eq_add]
  have hpos : 0 < (r + r') ^ 2 := by positivity
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hpos (sq_nonneg _))
  have hdir : ((x₀ 2 - y₀ 2) / ℓ) ^ 2 < 1 := by
    have hℓ2 : ℓ ^ 2 = (r + r') ^ 2 + (x₀ 2 - y₀ 2) ^ 2 := by
      rw [hℓ, Real.sq_sqrt (add_pos_of_pos_of_nonneg hpos (sq_nonneg _)).le]
    rw [div_pow, div_lt_one (pow_pos hℓ0 2), hℓ2]
    linarith
  have hlen (σ : ℝ) : straightLength (baseParam r r' (x₀ 2 - y₀ 2) ψ φ σ) = ℓ := by
    rw [hℓ, straightLength_base]
  have hpt (σ : ℝ) : sinePoint (straightLatitude (baseParam r r' (x₀ 2 - y₀ 2) ψ φ σ)) 0 0 =
      ![(x₀ 2 - y₀ 2) / ℓ, 0, 0] := by
    rw [sinePoint_base hr hr', hlen]
  have hsheet₀ := exists_sheet (p₀ := baseParam r r' (x₀ 2 - y₀ 2) ψ φ 1) (Or.inl rfl) hr hr' r1
    m1 b1
  have hsheet₁ := exists_sheet (p₀ := baseParam r r' (x₀ 2 - y₀ 2) ψ φ (-1)) (Or.inr rfl) hr hr'
    r2 m2 b2
  simp only [hlen, hpt] at hsheet₀ hsheet₁
  obtain ⟨κ, hκc, hκs, ε₁, hε₁, hsheet⟩ := hsheet₀
  obtain ⟨κ', hκc', hκs', ε₂, hε₂, hsheet'⟩ := hsheet₁
  obtain ⟨ε₃, hε₃, hregion⟩ := Metric.mem_nhds_iff.mp (frontRegion_mem_nhds hdir hs hs')
  have hcos₀ := exists_cosine_window (p₀ := baseParam r r' (x₀ 2 - y₀ 2) ψ φ 1)
    (s' := ψ - -1 * φ) hβ hr hr' w1 w2 p1 p2 m1 m2 (congrArg Prod.fst b1)
      (congrArg (fun w : DirectionParam => w.1.2.2.2) b2) r1 r2
  simp only [hlen] at hcos₀
  obtain ⟨ε₄, hε₄, hcos⟩ := hcos₀
  obtain ⟨ε, hε, le1, le2, le3, le4, le5⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧
      ε ≤ ε₄ ∧ ε ≤ ℓ :=
    ⟨min (min ε₁ ε₂) (min ε₃ (min ε₄ ℓ)),
      lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (lt_min hε₄ hℓ0)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ε, hε, fun ρ hw b hb hbt hb1 => ?_⟩
  have hρ : ContDiff ℝ ∞ ρ := contDiff_infty.mpr hw.smooth
  have hρ0 : tsupport ρ ⊆ Ioi 0 := fun t ht => by
    have h1 := (hw.support ht).1
    exact mem_Ioi.mpr (by linarith)
  have hwin (e : ℝ) (he : ε ≤ e) : tsupport ρ ⊆ Ioo (ℓ - e) (ℓ + e) :=
    hw.support.trans (Ioo_subset_Ioo (by linarith) (by linarith))
  have hbc : HasCompactSupport b := HasCompactSupport.intro
    (isCompact_closedBall ![(x₀ 2 - y₀ 2) / ℓ, 0, 0] ε) fun d hd =>
      image_eq_zero_of_notMem_tsupport fun h => hd (Metric.ball_subset_closedBall (hbt h))
  have hbr : tsupport b ⊆ frontRegion (Real.pi / β) ψ φ :=
    (hbt.trans (Metric.ball_subset_ball le3)).trans hregion
  refine ⟨hbc, hbr, ?_⟩
  exact rapidNear_frontKernel hκs hκs' hκc hκc' hb.continuous hbc hbr
    (hsheet ρ hρ hw.compact hρ0 (hwin _ le1) hw.near_one b hb
      (hbt.trans (Metric.ball_subset_ball le1)) hb1)
    (hsheet' ρ hρ hw.compact hρ0 (hwin _ le2) hw.near_one b hb
      (hbt.trans (Metric.ball_subset_ball le2)) hb1)
    (hcos ρ hρ hw.compact hρ0 (hwin _ le4))

/-- The front kernel of a wedge near a diffracted ray. -/
theorem wedgeFrontKernel : WedgeFrontKernel := by
  intro β hβ ψ hψ φ hφ hopt hopt' r r' hr hr' x₀ y₀ hx₀ hy₀ ℓ hℓ
  obtain ⟨ε, hε, h⟩ := exists_front_window hβ hψ hφ hopt hopt' hr hr' hx₀ hy₀ hℓ
  refine ⟨ε, hε, fun ρ hw b hb hbt hb1 => ?_⟩
  obtain ⟨hbc, hbr, hmain⟩ := h ρ hw b hb hbt hb1
  obtain ⟨p1, w1, -⟩ := polar_point hβ hr hψ hx₀
  obtain ⟨p2, w2, -⟩ := polar_point hβ hr' hφ hy₀
  exact tested_reduction hβ (contDiff_infty.mpr hw.smooth) hw.compact
    (wedgePairs_mem_nhds hβ w1 w2 p1 p2)
    (fun K => continuous_frontKernel hb.continuous hbc hbr K) hmain

end HearingTetrahedra.Wave.WedgeFrontKernel
