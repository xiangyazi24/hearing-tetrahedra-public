import HearingTetrahedra.Wave.WedgeFrontKernel.ComplexNonstationary

/-!
# Uniform decay near one parameter

If the phase has no critical point on the support of the amplitude at one value of the
parameters, the oscillatory integral decays faster than every power of the frequency, uniformly
for nearby parameters.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

omit [FiniteDimensional ℝ Q] in
/-- An amplitude supported in a compact set for parameters near `p₀` agrees near `p₀` with
a smooth compactly supported amplitude, whose support avoids the critical points. -/
theorem exists_local_amplitude {p₀ : P} {L : Set Q} (hL : IsCompact L) {O : Set (P × Q)}
    (hO : IsOpen O) (hLO : ∀ q ∈ L, (p₀, q) ∈ O) {Φ g : P × Q → ℂ} (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hg : ContDiffOn ℝ ∞ g O) (hs : ∀ᶠ p in 𝓝 p₀, ∀ q, q ∉ L → g (p, q) = 0)
    (hn : ∀ q ∈ L, (∃ e : Q, fderiv ℝ Φ (p₀, q) (0, e) ≠ 0) ∨ g =ᶠ[𝓝 (p₀, q)] 0) :
    ∃ G : P × Q → ℂ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ tsupport G ⊆ O ∧
      (∀ z ∈ tsupport G, z.2 ∈ L ∧ ∃ e : Q, fderiv ℝ Φ z (0, e) ≠ 0) ∧
      ∀ᶠ p in 𝓝 p₀, ∀ q, G (p, q) = g (p, q) := by
  let V : Set (P × Q) :=
    {z | z ∈ O ∧ ((∃ e : Q, fderiv ℝ Φ z (0, e) ≠ 0) ∨ g =ᶠ[𝓝 z] 0)}
  have hV : ∀ q ∈ L, ∀ᶠ z in 𝓝 p₀ ×ˢ 𝓝 q, z ∈ V := by
    intro q hq
    rw [← nhds_prod_eq]
    have h1 := hO.mem_nhds (hLO q hq)
    rcases hn q hq with ⟨e, he⟩ | h0
    · have h2 : ContinuousAt (fun z => fderiv ℝ Φ z (0, e)) (p₀, q) :=
        ((hΦ.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt h1).clm_apply
          continuousAt_const
      filter_upwards [h1, h2.eventually_ne he] with z hz1 hz2
      exact ⟨hz1, Or.inl ⟨e, hz2⟩⟩
    · filter_upwards [h1, h0.eventuallyEq_nhds] with z hz1 hz2
      exact ⟨hz1, Or.inr hz2⟩
  have hV2 : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ L, (p, q) ∈ V := by
    refine hL.eventually_forall_of_forall_eventually fun q hq => ?_
    rw [nhds_prod_eq]
    exact hV q hq
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hs.and hV2)
  let ζ : ContDiffBump p₀ := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  have hζs : tsupport ζ = Metric.closedBall p₀ (δ / 2) := ζ.tsupport_eq
  have hζb : Metric.closedBall p₀ (δ / 2) ⊆ Metric.ball p₀ δ :=
    Metric.closedBall_subset_ball (by linarith)
  let G : P × Q → ℂ := fun z => ((ζ z.1 : ℝ) : ℂ) * g z
  have hGz : ∀ z : P × Q, z ∉ Metric.closedBall p₀ (δ / 2) ×ˢ L → G z = 0 := by
    intro z hz
    by_cases h1 : z.1 ∈ Metric.closedBall p₀ (δ / 2)
    · have h2 : z.2 ∉ L := fun h => hz ⟨h1, h⟩
      have h3 : g z = 0 := (hball z.1 (hζb h1)).1 z.2 h2
      simp only [G, h3, mul_zero]
    · have h3 : ζ z.1 = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rwa [hζs]
      simp only [G, h3, Complex.ofReal_zero, zero_mul]
  have hcomp : IsCompact (Metric.closedBall p₀ (δ / 2) ×ˢ L) :=
    (isCompact_closedBall p₀ (δ / 2)).prod hL
  have hGt : tsupport G ⊆ Metric.closedBall p₀ (δ / 2) ×ˢ L :=
    closure_minimal (fun z hz => by
      by_contra h
      exact hz (hGz z h)) hcomp.isClosed
  have hGV (z : P × Q) (hz : z ∈ tsupport G) : z ∈ V :=
    (hball z.1 (hζb (hGt hz).1)).2 z.2 (hGt hz).2
  have hζc : ContDiff ℝ ∞ fun z : P × Q => ((ζ z.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (ζ.contDiff.comp contDiff_fst)
  refine ⟨G, ?_, HasCompactSupport.intro hcomp fun z hz => hGz z hz, fun z hz => (hGV z hz).1,
    fun z hz => ⟨(hGt hz).2, ?_⟩, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.closedBall p₀ (δ / 2) ×ˢ L
    · have h1 : z ∈ V := (hball z.1 (hζb hz.1)).2 z.2 hz.2
      exact hζc.contDiffAt.mul (hg.contDiffAt (hO.mem_nhds h1.1))
    · have h0 : G =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hcomp.isClosed.isOpen_compl.mem_nhds hz] with y hy using hGz y hy
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · refine (hGV z hz).2.resolve_right fun h0 => ?_
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hz
    filter_upwards [h0] with y hy
    simp [G, hy]
  · filter_upwards [Metric.closedBall_mem_nhds p₀ (by linarith : (0 : ℝ) < δ / 4)] with p hp q
    have h1 : ζ p = 1 := ζ.one_of_mem_closedBall hp
    simp only [G, h1, Complex.ofReal_one, one_mul]

variable [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [μ.IsAddHaarMeasure]

/-- Uniform decay of oscillatory integrals near one value of the parameters. -/
theorem exists_local_decay {p₀ : P} {L : Set Q} (hL : IsCompact L) {O : Set (P × Q)}
    (hO : IsOpen O) (hLO : ∀ q ∈ L, (p₀, q) ∈ O) {Φ g : P × Q → ℂ} (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hg : ContDiffOn ℝ ∞ g O) (hs : ∀ᶠ p in 𝓝 p₀, ∀ q, q ∉ L → g (p, q) = 0)
    (hn : ∀ q ∈ L, (∃ e : Q, fderiv ℝ Φ (p₀, q) (0, e) ≠ 0) ∨ g =ᶠ[𝓝 (p₀, q)] 0) :
    ∃ U ∈ 𝓝 p₀, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ K : ℝ, 0 < K →
      (∀ q ∈ L, 0 ≤ (Φ (p, q)).im) → ‖∫ q, phaseExp K (Φ (p, q)) * g (p, q) ∂μ‖ ≤ C / K ^ N := by
  obtain ⟨G, hG, hGc, hGO, hGn, hGg⟩ := exists_local_amplitude hL hO hLO hΦ hg hs hn
  obtain ⟨θ, h1, -, h3, h4⟩ := exists_smooth_selector hGc.isCompact hO.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hGO)
  have hsθ : tsupport θ ⊆ O := by
    intro z hz
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (h4 z h) hz
  have hθc : ContDiff ℝ ∞ fun z => ((θ z : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp h1
  have hθs : tsupport (fun z => ((θ z : ℝ) : ℂ)) ⊆ O := by
    have h5 : support (fun z => ((θ z : ℝ) : ℂ)) ⊆ support θ := by
      intro z hz h
      exact hz (by simp [h])
    exact (closure_mono h5).trans hsθ
  let Ψ : P × Q → ℂ := fun z => ((θ z : ℝ) : ℂ) * Φ z
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_mul_of_support hO hθc hθs hΦ
  have hloc : ∀ z ∈ tsupport G, Ψ =ᶠ[𝓝 z] Φ := by
    intro z hz
    filter_upwards [h3 z hz] with y hy
    simp [Ψ, hy]
  let B := Module.finBasis ℝ Q
  have hd : ∀ z ∈ tsupport G, ∃ i, partialAt (B i) Ψ z ≠ 0 := by
    intro z hz
    obtain ⟨-, e, he⟩ := hGn z hz
    by_contra! h
    apply he
    have h5 : (fderiv ℝ Φ z ∘L ContinuousLinearMap.inr ℝ P Q) = 0 := by
      apply ContinuousLinearMap.coe_injective
      refine B.ext fun i => ?_
      have h6 := h i
      rw [partialAt, sliceDeriv, (hloc z hz).fderiv_eq] at h6
      simpa using h6
    simpa using DFunLike.congr_fun h5 e
  refine ⟨_, hGg, fun N => ?_⟩
  obtain ⟨C, hC, h⟩ := exists_complex_decay μ hΨ N hG hGc hd
  refine ⟨C, hC, fun p hp K hK him => ?_⟩
  refine (congrArg norm (integral_congr_ae (ae_of_all _ fun q => ?_))).trans_le (h p K hK ?_)
  · rw [← hp q]
    by_cases hz : (p, q) ∈ tsupport G
    · rw [(hloc _ hz).self_of_nhds]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  · intro q hq
    rw [(hloc _ hq).self_of_nhds]
    exact him q (hGn _ hq).1

/-- Uniform decay of oscillatory integrals with a real phase. -/
theorem exists_real_decay {p₀ : P} {L : Set Q} (hL : IsCompact L) {O : Set (P × Q)}
    (hO : IsOpen O) (hLO : ∀ q ∈ L, (p₀, q) ∈ O) {φ : P × Q → ℝ} {g : P × Q → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ O) (hg : ContDiffOn ℝ ∞ g O)
    (hs : ∀ᶠ p in 𝓝 p₀, ∀ q, q ∉ L → g (p, q) = 0)
    (hn : ∀ q ∈ L, (∃ e : Q, fderiv ℝ φ (p₀, q) (0, e) ≠ 0) ∨ g =ᶠ[𝓝 (p₀, q)] 0) :
    ∃ U ∈ 𝓝 p₀, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ K : ℝ, 0 < K →
      ‖∫ q, wave K (φ (p, q)) * g (p, q) ∂μ‖ ≤ C / K ^ N := by
  have h1 : ContDiffOn ℝ ∞ (fun z => ((φ z : ℝ) : ℂ)) O :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hφ
  obtain ⟨U, hU, h⟩ := exists_local_decay μ hL hO hLO h1 hg hs (fun q hq => by
    refine (hn q hq).imp_left ?_
    rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    have h2 : HasFDerivAt φ (fderiv ℝ φ (p₀, q)) (p₀, q) :=
      ((hφ.contDiffAt (hO.mem_nhds (hLO q hq))).differentiableAt (by simp)).hasFDerivAt
    have h3 : fderiv ℝ (fun z => ((φ z : ℝ) : ℂ)) (p₀, q) = _ :=
      (Complex.ofRealCLM.hasFDerivAt.comp (p₀, q) h2).fderiv
    rw [h3]
    simpa using he)
  refine ⟨U, hU, fun N => ?_⟩
  obtain ⟨C, hC, h4⟩ := h N
  refine ⟨C, hC, fun p hp K hK => ?_⟩
  refine (congrArg norm (integral_congr_ae (ae_of_all _ fun q => ?_))).trans_le
    (h4 p hp K hK fun q _ => (Complex.ofReal_im _).ge)
  simp only [wave, phaseExp]
  push_cast
  ring_nf

end HearingTetrahedra.Wave.WedgeFrontKernel
