import HearingTetrahedra.Wave.RowEvaluation.DirectionWave
import HearingTetrahedra.Wave.RowEvaluation.PathTransport

/-!
# Superpositions of plane waves that depend on a parameter

A front with a pole is cut into layers at different distances from the pole. In suitable
coordinates every layer is a superposition of plane waves with a smooth density. The directions
do not depend on the distance, while the rest of the phase and the density do. The estimates of
this file are uniform in the parameter.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The part of the phase that belongs to the parameter `p`. -/
def sliceShift (M : P × Dir → ℝ) (p : P) (x : Point × Dir) : ℝ := M (p, x.2)

/-- The superposition of plane waves at the parameter `p`. -/
def layerWave (ν : Dir → Point) (M : P × Dir → ℝ) (q : P × Dir → ℂ) (k : ℝ) (p : P)
    (y : Point) : ℂ := dirWave ν (sliceShift M p) (fun d => q (p, d)) k 0 y

/-- The part of the phase seen before a motion. -/
def layerPull (G : Point ≃ᵃⁱ[ℝ] Point) (ν : Dir → Point) (M : P × Dir → ℝ) (x : P × Dir) : ℝ :=
  M x + ⟪ν x.2, G 0⟫

variable {ν : Dir → Point} {M : P × Dir → ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The superposition at a moved point. -/
theorem layerWave_pull (G : Point ≃ᵃⁱ[ℝ] Point) (ν : Dir → Point) (M : P × Dir → ℝ)
    (q : P × Dir → ℂ) (k : ℝ) (p : P) (y : Point) :
    layerWave ν M q k p (G y) = layerWave (pullDir G ν) (layerPull G ν M) q k p y :=
  dirWave_pull G ν (sliceShift M p) _ k 0 y

/-- The part of the phase at a fixed parameter is smooth. -/
theorem contDiff_sliceShift (hM : ContDiff ℝ ∞ M) (p : P) : ContDiff ℝ ∞ (sliceShift M p) :=
  hM.comp (contDiff_const.prodMk contDiff_snd)

/-- The pulled back phase is smooth. -/
theorem contDiff_layerPull (G : Point ≃ᵃⁱ[ℝ] Point) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) : ContDiff ℝ ∞ (layerPull G ν M) :=
  hM.add ((hν.comp contDiff_snd).inner ℝ contDiff_const)

/-- The densities at the parameters are smooth, with supports in one set and with bounded
integrals. -/
theorem slice_density {q : P × Dir → ℂ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    {V : Set Dir} (hV : ∀ x ∈ tsupport q, x.2 ∈ V) :
    (∀ p, ContDiff ℝ ∞ (fun d => q (p, d)) ∧ HasCompactSupport (fun d => q (p, d)) ∧
      tsupport (fun d => q (p, d)) ⊆ V) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∫ d, ‖q (p, d)‖ ≤ C := by
  have hJ : IsCompact (Prod.snd '' tsupport q) := hc.isCompact.image continuous_snd
  have h0 (p : P) (d : Dir) (hd : d ∉ Prod.snd '' tsupport q) : q (p, d) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hd ⟨(p, d), h, rfl⟩
  have hs (p : P) : tsupport (fun d => q (p, d)) ⊆ {d | (p, d) ∈ tsupport q} :=
    closure_minimal (fun d hd => subset_tsupport q hd)
      ((isClosed_tsupport q).preimage (by fun_prop))
  obtain ⟨B, hB⟩ := hq.continuous.bounded_above_of_compact_support hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨fun p => ⟨hq.comp (contDiff_prodMk_right p), HasCompactSupport.intro hJ (h0 p),
    fun d hd => hV _ (hs p hd)⟩, B * volume.real (Prod.snd '' tsupport q), by positivity,
      fun p => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun d hd => by rw [h0 p d hd, norm_zero]]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hJ.measure_lt_top fun d _ => by
    rw [norm_norm]
    exact hB _

/-- Near a position, a parameter and a direction where the phase is not stationary, the
superpositions over nearby directions decay rapidly, uniformly in the parameter. -/
theorem exists_layer_decay [FiniteDimensional ℝ P] (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    {y₀ : Point} {p₀ : P} {d₀ : Dir}
    (h : fderiv ℝ (dirPhase ν (sliceShift M p₀) y₀ 0) d₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Set Dir, IsOpen V ∧ d₀ ∈ V ∧ ∀ q : P × Dir → ℂ, ContDiff ℝ ∞ q →
      HasCompactSupport q → (∀ x ∈ tsupport q, x.2 ∈ V) → ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧
        ∀ (y : Point) (p : P), ‖y - y₀‖ ≤ r → ‖p - p₀‖ ≤ r → ∀ k : ℝ, 1 ≤ k →
          ‖layerWave ν M q k p y‖ ≤ D / k ^ N := by
  obtain ⟨e, he⟩ : ∃ e, fderiv ℝ (dirPhase ν (sliceShift M p₀) y₀ 0) d₀ e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h (ContinuousLinearMap.ext hcon)
  let Ψ : (Point × P) × Dir → ℝ := fun x => ⟪ν x.2, x.1.1⟫ + M (x.1.2, x.2)
  have hΨ : ContDiff ℝ ∞ Ψ := ((hν.comp contDiff_snd).inner ℝ (contDiff_fst.comp contDiff_fst)).add
    (hM.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  let v : Point × P → Dir := fun _ => e
  have hv : ContDiff ℝ ∞ v := contDiff_const
  have h0 : sliceDeriv v Ψ ((y₀, p₀), d₀) ≠ 0 := by
    rw [← fderiv_slice v hΨ (y₀, p₀) d₀]
    exact he
  have hop : IsOpen {p | sliceDeriv v Ψ p ≠ 0} :=
    isOpen_ne_fun (contDiff_sliceDeriv hv hΨ).continuous continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hop _ h0
  let β : ContDiffBump ((y₀, p₀) : Point × P) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨ε / 4, by positivity, Metric.ball d₀ ε, Metric.isOpen_ball,
    Metric.mem_ball_self hε, fun q hq hqc hqs N => ?_⟩
  let g : (Point × P) × Dir → ℂ := fun x => (β x.1 : ℂ) * q (x.1.2, x.2)
  have hg : ContDiff ℝ ∞ g :=
    ((Complex.ofRealCLM.contDiff.comp β.contDiff).comp contDiff_fst).mul
      (hq.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have hJ : IsCompact (Prod.snd '' tsupport q) := hqc.isCompact.image continuous_snd
  have hgs : tsupport g ⊆ Metric.closedBall (y₀, p₀) (ε / 2) ×ˢ (Prod.snd '' tsupport q) := by
    refine closure_minimal (fun x hx => ?_) (Metric.isClosed_closedBall.prod hJ.isClosed)
    have h1 : β x.1 ≠ 0 := fun h => hx (by simp [g, h])
    have h2 : q (x.1.2, x.2) ≠ 0 := fun h => hx (by simp [g, h])
    exact ⟨Metric.ball_subset_closedBall (β.support_eq ▸ mem_support.mpr h1),
      ⟨_, subset_tsupport q h2, rfl⟩⟩
  have hgc : HasCompactSupport g :=
    ((isCompact_closedBall _ _).prod hJ).of_isClosed_subset (isClosed_tsupport _) hgs
  obtain ⟨D, hD, hb⟩ := exists_uniform_decay volume hΨ hv N hg hgc fun x hx => by
    refine hball ?_
    obtain ⟨h1, ⟨x', hx', h2⟩⟩ := hgs hx
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ((Metric.mem_closedBall.mp h1).trans_lt (by linarith)) ?_
    have h3 := hqs x' hx'
    rw [h2] at h3
    exact h3
  refine ⟨D, hD, fun y p hy hp k hk => ?_⟩
  have h1 : β (y, p) = 1 := by
    refine β.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_le hy hp
  have h2 := hb (y, p) k (one_pos.trans_le hk)
  simp only [g, h1, Complex.ofReal_one, one_mul] at h2
  exact h2

/-- Passage of a gap for directions near one direction, if the aperture is constant near the start
of its ray and zero near the starts that belong to the other images. The constant does not
depend on the rest of the phase, and on the density only through its integral. -/
theorem exists_uniform_step {W : WaveModel} (hW : W.ByImages) (e : Point ≃ᵃⁱ[ℝ] Point)
    {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hs : ∀ y, c y ≠ 0 → e y ∈ W.images.chamber) (a : ℝ) (hν : ContDiff ℝ ∞ ν) {d₀ : Dir}
    (hunit : ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1) (x₁ : Point) (g₀ : W.images.Element) {ε₀ : ℂ}
    (hε₀ : ε₀ = 0 ∨ ε₀ = 1)
    (h1 : ∀ᶠ y in 𝓝 (imageMotion W.images e g₀ x₁ - a • ν d₀), c y = ε₀)
    (h0 : ∀ g, g ≠ g₀ → ∀ᶠ y in 𝓝 (imageMotion W.images e g x₁ - a • ν d₀), c y = 0) :
    ∃ V : Set Dir, IsOpen V ∧ d₀ ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ → ℂ, ContDiff ℝ ∞ κ →
      tsupport κ ⊆ Metric.closedBall a δ → ∫ s, κ s = 1 → ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧
        ∀ M : Point × Dir → ℝ, ContDiff ℝ ∞ M → ∀ q : Dir → ℂ, ContDiff ℝ ∞ q →
          HasCompactSupport q → tsupport q ⊆ V → ∀ x z : Point, ‖x - x₁‖ ≤ δ →
            e x ∈ W.images.chamber → ∀ k : ℝ, 1 ≤ k →
              ‖gapOp (W.modes e) (timeTest κ k) (fun y => c y * dirWave ν M q k z y) x -
                ε₀ * (imageSign W.images g₀ *
                  dirWave ν M q k z (imageMotion W.images e g₀ x))‖ ≤
                    D * (∫ d, ‖q d‖) / k ^ N := by
  obtain ⟨δ, hδ, hstep⟩ := exists_gap_step hW e hc hcc hs a (ν d₀) x₁ g₀ hε₀ h1 h0
  obtain ⟨B, hB0, hB⟩ := exists_mode_bound hW e
  have hnear : ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1 ∧ ‖ν d - ν d₀‖ ≤ δ := by
    refine hunit.and ?_
    have h2 := hν.continuous.continuousAt.eventually (Metric.closedBall_mem_nhds (ν d₀) hδ)
    filter_upwards [h2] with d hd
    simpa [dist_eq_norm] using hd
  obtain ⟨V, hV, hVo, hdV⟩ := mem_nhds_iff.mp hnear
  refine ⟨V, hVo, hdV, δ, hδ, fun κ hκ hκs hκ1 N => ?_⟩
  have hκc : HasCompactSupport κ :=
    (isCompact_closedBall a δ).of_isClosed_subset (isClosed_tsupport _) hκs
  obtain ⟨D, hD, hb⟩ := hstep κ hκ.continuous hκs hκ1 N
  obtain ⟨C, _, ht⟩ := exists_test_integral hW e hκ hκc
  refine ⟨D, hD, fun M hM q hq hqc hqs x z hx hxc k hk => ?_⟩
  have hqi : Integrable q := hq.continuous.integrable_of_hasCompactSupport hqc
  obtain ⟨h2, h3⟩ := gapOp_dirWave hB0 hB (measurable_timeTest hκ.continuous hκc k) (ht k hk).1
    hc.continuous hcc hν hM hq.continuous hqc k z x
  let y := imageMotion W.images e g₀ x
  have hwc : Continuous fun d => wave k (dirPhase ν M y z d) :=
    (contDiff_wave k).continuous.comp ((contDiff_dirPhase hν hM).continuous.comp
      (by fun_prop : Continuous fun d : Dir => ((y, z), d)))
  have h4 : ε₀ * (imageSign W.images g₀ * dirWave ν M q k z y) =
      ∫ d, ε₀ * (imageSign W.images g₀ * wave k (⟪ν d, y⟫ + M (z, d))) * q d := by
    unfold dirWave
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    simp only [dirPhase]
    ring
  have h5 : Integrable fun d =>
      ε₀ * (imageSign W.images g₀ * wave k (⟪ν d, y⟫ + M (z, d))) * q d :=
    ((continuous_const.mul (continuous_const.mul hwc)).mul
      hq.continuous).integrable_of_hasCompactSupport hqc.mul_left
  rw [h3, h4, ← integral_sub h2 h5]
  refine (norm_integral_le_of_norm_le (hqi.norm.const_mul (D / k ^ N))
    (ae_of_all _ fun d => ?_)).trans_eq ?_
  · rw [← sub_mul, norm_mul]
    by_cases hd : d ∈ tsupport q
    · obtain ⟨h6, h7⟩ := hV (hqs hd)
      exact mul_le_mul_of_nonneg_right (hb (ν d) h6 h7 x hx hxc (M (z, d)) k hk) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hd]
  · rw [integral_const_mul]
    ring

end HearingTetrahedra.Wave.RowEvaluation
