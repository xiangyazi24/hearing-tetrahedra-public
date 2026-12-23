import HearingTetrahedra.Wave.RowEvaluation.PlacedFront
import HearingTetrahedra.Wave.RowEvaluation.PoleNumerator
import HearingTetrahedra.Wave.RowEvaluation.RetracedRay
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkSection

/-!
# The front of a placed wedge at an optical azimuth

The principal value and one half of the optical wave of a placed wedge form a kernel
`poleKernel` with a smooth numerator and a smooth density on the hyperplane of the pole.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The hyperplane of the pole has measure zero. -/
theorem ae_poleCoord_ne (τ : ℝ) : ∀ᵐ v : Dir, poleCoord τ v ≠ 0 := by
  let f : Dir →ₗ[ℝ] ℝ := LinearMap.proj 1 - τ • LinearMap.proj 2
  have h1 : LinearMap.ker f ≠ ⊤ := by
    intro h
    have h2 : (![0, 1, 0] : Dir) ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at h2
    have h3 : f ![0, 1, 0] = 1 - τ * 0 := rfl
    rw [h3] at h2
    norm_num at h2
  have h2 := Measure.addHaar_submodule (volume : Measure Dir) (LinearMap.ker f) h1
  rw [ae_iff]
  refine measure_mono_null (fun v hv => ?_) h2
  exact LinearMap.mem_ker.mpr (not_not.mp hv)

variable {ν ψ φ τ a₀ T : ℝ}

/-- The front phase of a placed wedge below the bound of the cosine. -/
private theorem frontPhase_placed (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ}
    (hs : SmoothCosineBelow s T) (z : Point × Point) {v : Dir}
    (hv : v 0 ^ 2 + v 1 ^ 2 < T ∧ v 0 ^ 2 + v 2 ^ 2 < T) :
    frontPhase ψ φ (e z.1) (e z.2) v =
      dirPhase (edgeDir e s ψ) (twoShift e s ψ φ) z.1 z.2 v := by
  have hr (j : Fin 3) (hj : v 0 ^ 2 + v j ^ 2 < T) :
      s (v 0 ^ 2 + v j ^ 2) = radialCosine (v 0) (v j) := by
    rw [hs.2 _ (by rwa [abs_of_nonneg (by positivity)]), radialCosine, sub_sub]
  rw [dirPhase_two, inner_rayOut, inner_rayIn, hr 1 hv.1, hr 2 hv.2, frontPhase]

/-- **The front at an optical azimuth as a kernel with a pole.** -/
theorem front_poleKernel (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : SmoothCosineBelow s T)
    (hτ : τ = 1 ∨ τ = -1) {bc : Dir → ℝ} {n : Dir → ℂ}
    (hb : ∀ v, bc v ≠ 0 → v 0 ^ 2 + v 1 ^ 2 < T ∧ v 0 ^ 2 + v 2 ^ 2 < T)
    (hn : ∀ v, poleCoord τ v ≠ 0 → n v = twoDensity ν ψ φ bc v * (poleCoord τ v : ℂ)) (l : ℝ)
    (z : Point × Point) :
    principalFront τ ν ψ φ bc l (e z.1) (e z.2) + halfOptical τ ψ φ bc l (e z.1) (e z.2) =
      poleKernel τ (edgeDir e s ψ) (twoShift e s ψ φ) n (poleHalf τ bc) l z := by
  have h1 (v : Dir) (hv : poleCoord τ v ≠ 0) : frontIntegrand ν ψ φ bc l (e z.1) (e z.2) v =
      poleTerm τ (edgeDir e s ψ) (twoShift e s ψ φ) n l z.2 z.1 v := by
    have hv' : (poleCoord τ v : ℂ) ≠ 0 := by exact_mod_cast hv
    rw [poleTerm, hn v hv, mul_div_cancel_right₀ _ hv', frontIntegrand, twoDensity]
    by_cases h2 : bc v = 0
    · simp [h2]
    · rw [frontPhase_placed e hs z (hb v h2)]
  have h2 : ∫ v : Dir, (frontIntegrand ν ψ φ bc l (e z.1) (e z.2) v +
      frontIntegrand ν ψ φ bc l (e z.1) (e z.2) (poleReflection τ v)) / 2 =
        ∫ v, (poleTerm τ (edgeDir e s ψ) (twoShift e s ψ φ) n l z.2 z.1 v +
          poleTerm τ (edgeDir e s ψ) (twoShift e s ψ φ) n l z.2 z.1 (poleReflection τ v)) / 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_poleCoord_ne τ] with v hv
    rw [h1 v hv, h1 _ (by rw [poleCoord_reflection hτ]; exact neg_ne_zero.mpr hv)]
  have h3 : ∫ p : ℝ × ℝ, wave l (dirPhase (edgeDir e s ψ) (twoShift e s ψ φ) z.1 z.2
      (polePlane τ p)) * poleHalf τ bc p = ((τ / 2 : ℝ) : ℂ) * ∫ p : ℝ × ℝ,
        wave l (frontPhase ψ φ (e z.1) (e z.2) ![p.1, p.2, τ * p.2]) *
          ((bc ![p.1, p.2, τ * p.2] / radialCosine p.1 p.2 : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    beta_reduce
    rw [poleHalf]
    change wave l (dirPhase _ _ _ _ (polePlane τ p)) * _ = _ * (wave l (frontPhase ψ φ (e z.1)
      (e z.2) (polePlane τ p)) * ((bc (polePlane τ p) / _ : ℝ) : ℂ))
    by_cases h4 : bc (polePlane τ p) = 0
    · simp [h4]
    · rw [frontPhase_placed e hs z (hb _ h4)]
      push_cast
      ring
  rw [poleKernel, poleWave, h3, principalFront, h2, halfOptical, frontConst]
  have h4 : ((τ * l ^ 2 / (8 * Real.pi ^ 2) : ℝ) : ℂ) =
      ((l ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ((τ / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    ring
  rw [h4]
  ring

/-- A tested wave estimate gives the front, for every kernel. -/
theorem hasFront_of_tested {β δ : ℝ} {ρ : ℝ → ℝ} {K : ℝ → Point × Point → ℂ} {x₀ y₀ : Point}
    (h : ∀ N : ℕ, ∃ C : ℝ, ∀ᶠ k : ℝ in atTop, ∀ W : Point × Point → ℂ, ContDiff ℝ ∞ W →
      tsupport W ⊆ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ →
        ‖testedWave ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) ρ W k -
          ∫ z, K k z * W z‖ ≤ C / k ^ N * ∫ z, ‖W z‖) :
    HasFront ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) (fun s => (ρ s : ℂ))
      K x₀ y₀ δ := by
  intro N
  obtain ⟨C, hC⟩ := h N
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.mp hC
  refine ⟨|C|, max l₀ 1, abs_nonneg C, fun l hl W hW hs => ?_⟩
  have hl1 : 1 ≤ l := (le_max_right _ _).trans hl
  have h1 := hl₀ l ((le_max_left _ _).trans hl) W hW hs
  have h2 (q : ℝ) : ∫ t : ℝ, (ρ t : ℂ) * Complex.exp (Complex.I * (((l - q) * t : ℝ) : ℂ)) =
      timeTest (fun s => (ρ s : ℂ)) l q := by
    simp only [timeTest, wave, one_mul]
  simp only [testedWave, h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self C)
    (pow_nonneg (by linarith) N)) (integral_nonneg fun z => norm_nonneg _))

/-- **The front of a placed wedge at an optical azimuth.** Two points lie on the rays at the
azimuths `ψ` and `φ` through the edge, at the distances `Y` and `X` from it, and the longitudinal
component of the broken ray between them is `a₀`. If the azimuths are optical for the sign `τ`, then
the front has a pole with arbitrarily small support `ε₀` of its densities. The numerator is the
density of the front times the coordinate across the hyperplane, and the density on the hyperplane
is one half of the optical wave. -/
theorem exists_hasFront_pole (front : WedgeFrontPole) {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi)
    (hsin : Real.sin (Real.pi * (Real.pi / β)) ≠ 0) (hψ : ψ ∈ Ioo 0 β) (hφ : φ ∈ Ioo 0 β)
    (hτ : τ = 1 ∨ τ = -1)
    (hopt : Real.cos (Real.pi / β * (ψ - τ * φ)) = Real.cos (Real.pi * (Real.pi / β)))
    (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : SmoothCosineBelow s T) (hT : T < 1)
    (haT : a₀ ^ 2 < T) {X Y ℓ : ℝ} (hX : 0 < X) (hY : 0 < Y) {y z : Point}
    (hy : radialPart ψ (e y) = Y) (hy1 : angularPart ψ (e y) = 0)
    (hz : radialPart φ (e z) = X) (hz1 : angularPart φ (e z) = 0)
    (hℓ : ℓ = Real.sqrt ((Y + X) ^ 2 + (e y 2 - e z 2) ^ 2)) (ha : (e y 2 - e z 2) / ℓ = a₀)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (ρ₁ : ℝ → ℝ) (bc : Dir → ℝ) (n : Dir → ℂ) (δ t₁ : ℝ), 0 < δ ∧ 0 < t₁ ∧
      ContDiff ℝ ∞ ρ₁ ∧ HasCompactSupport ρ₁ ∧ (∀ u, |u - ℓ| ≤ t₁ → ρ₁ u = 1) ∧
      ContDiff ℝ ∞ bc ∧ tsupport bc ⊆ Metric.ball ![a₀, 0, 0] ε₀ ∧ bc =ᶠ[𝓝 ![a₀, 0, 0]] 1 ∧
      (∀ v, poleCoord τ v ≠ 0 →
        n v = twoDensity (Real.pi / β) ψ φ bc v * (poleCoord τ v : ℂ)) ∧
      ContDiff ℝ ∞ n ∧ tsupport n ⊆ Metric.closedBall ![a₀, 0, 0] ε₀ ∧
      ContDiff ℝ ∞ (poleHalf τ bc) ∧
      tsupport (poleHalf τ bc) ⊆ Metric.closedBall (a₀, 0) ε₀ ∧
      HasFront ((WaveModel.wedge β).modes e) (fun u => (ρ₁ u : ℂ))
        (poleKernel τ (edgeDir e s ψ) (twoShift e s ψ φ) n (poleHalf τ bc)) y z δ := by
  have hν : Real.pi / β ≠ 0 := (div_pos Real.pi_pos hβ.1).ne'
  have hreg : Real.cos (Real.pi / β * (ψ + τ * φ)) ≠ Real.cos (Real.pi * (Real.pi / β)) := by
    intro h
    rcases hτ with rfl | rfl
    · rw [one_mul] at h hopt
      exact not_both_optical hβ.1 hψ hφ hopt h
    · rw [neg_one_mul, sub_neg_eq_add] at hopt
      rw [neg_one_mul, ← sub_eq_add_neg] at h
      exact not_both_optical hβ.1 hψ hφ h hopt
  obtain ⟨ε₁, hε₁, hfront⟩ := front β hβ hsin ψ hψ φ hφ τ hτ hopt Y X hY hX (e y) (e z)
    (planePart_of_parts hy hy1) (planePart_of_parts hz hz1) ℓ hℓ
  rw [ha] at hfront
  obtain ⟨ε₂, hε₂, hnum⟩ := exists_poleNumer (a₀ := a₀) hτ (haT.trans hT) hν hsin hopt hreg
  let O : Set Dir := {v | v 0 ^ 2 + v 1 ^ 2 < T ∧ v 0 ^ 2 + v 2 ^ 2 < T}
  have hq (j : Fin 3) : Continuous fun v : Dir => v 0 ^ 2 + v j ^ 2 := by fun_prop
  have hO : IsOpen O := (isOpen_lt (hq 1) continuous_const).inter
    (isOpen_lt (hq 2) continuous_const)
  have h0 : (![a₀, 0, 0] : Dir) ∈ O := by
    change a₀ ^ 2 + 0 ^ 2 < T ∧ a₀ ^ 2 + 0 ^ 2 < T
    norm_num
    exact haT
  obtain ⟨ε₃, hε₃, hball⟩ := Metric.isOpen_iff.mp hO _ h0
  let ε := min ε₀ (min ε₁ (min ε₂ ε₃))
  have hε : 0 < ε := lt_min hε₀ (lt_min hε₁ (lt_min hε₂ hε₃))
  obtain ⟨bc, b1, _, b3, r, hr, b4⟩ := exists_cutoff (![a₀, 0, 0] : Dir) hε
  have m0 : tsupport bc ⊆ Metric.ball ![a₀, 0, 0] ε₀ :=
    b3.trans (Metric.ball_subset_ball (min_le_left _ _))
  have m1 : tsupport bc ⊆ Metric.ball ![a₀, 0, 0] ε₁ :=
    b3.trans (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
  have m2 : tsupport bc ⊆ Metric.ball ![a₀, 0, 0] ε₂ := b3.trans (Metric.ball_subset_ball
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have m3 : tsupport bc ⊆ O := (b3.trans (Metric.ball_subset_ball
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).trans hball
  have hone : bc =ᶠ[𝓝 ![a₀, 0, 0]] 1 := by
    filter_upwards [Metric.closedBall_mem_nhds _ hr] with v hv
    exact b4 v hv
  obtain ⟨n, n1, n2, n3⟩ := hnum bc b1 m2
  obtain ⟨p1, p2⟩ := poleHalf_facts hT b1 (m0.trans Metric.ball_subset_closedBall)
    fun v hv => (m3 hv).1
  obtain ⟨ρ₁, w1, t₁, ht₁, w2⟩ := exists_window ℓ hε₁
  obtain ⟨δ, hδ, hf⟩ := hfront ρ₁ w1 bc b1 m1 hone
  refine ⟨ρ₁, bc, n, δ, t₁, hδ, ht₁, contDiff_infty.mpr w1.smooth, w1.compact, w2, b1, m0, hone,
    n3, n1, n2.trans (m0.trans Metric.ball_subset_closedBall), p1, p2, ?_⟩
  have h4 := (hasFront_of_tested (K := fun l z => principalFront τ (Real.pi / β) ψ φ bc l z.1 z.2 +
    halfOptical τ ψ φ bc l z.1 z.2) hf).place e
  have h5 : (fun (l : ℝ) (z : Point × Point) =>
      principalFront τ (Real.pi / β) ψ φ bc l (e z.1) (e z.2) +
        halfOptical τ ψ φ bc l (e z.1) (e z.2)) =
          poleKernel τ (edgeDir e s ψ) (twoShift e s ψ φ) n (poleHalf τ bc) := by
    funext l z
    exact front_poleKernel e hs hτ (fun v hv => m3 (subset_tsupport bc hv)) n3 l z
  rwa [h5, AffineIsometryEquiv.symm_apply_apply, AffineIsometryEquiv.symm_apply_apply] at h4

end HearingTetrahedra.Wave.RowEvaluation
