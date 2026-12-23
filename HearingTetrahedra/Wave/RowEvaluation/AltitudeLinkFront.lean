import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkSilent
import HearingTetrahedra.Wave.RowEvaluation.EdgeWave
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkFront

/-!
# The front of the cap gap as a superposition of plane waves

The front of a placed product gap at the apex, where the two azimuths are equal, is written
with the kernel of a chain: smooth unit directions, a smooth rest of the phase which reflects
the incoming point in the cut, and the negative of the wedge density.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology ComplexConjugate RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

open Rigidity

/-- A front of the product model is transported by an isometry. -/
theorem HasFront.placeProduct {β : ℝ} {κ : ℝ → ℂ} {K : ℝ → Point × Point → ℂ} {y₀ z₀ : Point}
    {δ : ℝ} (h : HasFront ((WaveModel.edgeProduct β).modes (AffineIsometryEquiv.refl ℝ Point))
      κ K y₀ z₀ δ) (e : Point ≃ᵃⁱ[ℝ] Point) : HasFront ((WaveModel.edgeProduct β).modes e) κ
        (fun l z => K l (e z.1, e z.2)) (e.symm y₀) (e.symm z₀) δ := by
  intro N
  obtain ⟨C, l₀, hC, h1⟩ := h N
  refine ⟨C, l₀, hC, fun l hl W hW hs => ?_⟩
  let E : Point × Point → Point × Point := fun z => (e z.1, e z.2)
  let E' : Point × Point → Point × Point := fun z => (e.symm z.1, e.symm z.2)
  have hsm (f : Point ≃ᵃⁱ[ℝ] Point) : ContDiff ℝ ∞ f := by
    have h2 : (f : Point → Point) = fun z => f.linearIsometryEquiv z + f 0 := by
      funext z
      simpa using f.map_vadd 0 z
    rw [h2]
    exact f.linearIsometryEquiv.contDiff.add contDiff_const
  have hE' : ContDiff ℝ ∞ E' :=
    ((hsm e.symm).comp contDiff_fst).prodMk ((hsm e.symm).comp contDiff_snd)
  have hEE (z : Point × Point) : E' (E z) = z := by simp [E, E']
  have hmp : MeasurePreserving E ((volume : Measure Point).prod volume)
      ((volume : Measure Point).prod volume) :=
    (measurePreserving_affine e).prod (measurePreserving_affine e)
  have hemb : MeasurableEmbedding E :=
    (e.toHomeomorph.prodCongr e.toHomeomorph).measurableEmbedding
  have hint {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : Point × Point → V) :
      ∫ z, G (E z) = ∫ z, G z := hmp.integral_comp hemb G
  let W' : Point × Point → ℂ := fun z => W (E' z)
  have hW' : tsupport W' ⊆ Metric.ball y₀ δ ×ˢ Metric.ball z₀ δ := by
    refine (closure_minimal (t := E' ⁻¹' tsupport W) (fun z hz => subset_tsupport W hz)
      ((isClosed_tsupport W).preimage hE'.continuous)).trans fun z hz => ?_
    obtain ⟨h2, h3⟩ := hs hz
    rw [Metric.mem_ball, e.symm.dist_map] at h2 h3
    exact ⟨h2, h3⟩
  have h2 := h1 l hl W' (hW.comp hE') hW'
  rw [← hint fun z => K l z * W' z, ← hint fun z => ‖W' z‖] at h2
  have h3 (a : ModeIndex) := (hint fun z : Point × Point =>
    ((WaveModel.edgeProduct β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a z.1 *
      conj (((WaveModel.edgeProduct β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a z.2) *
        W' z).symm
  simp only [h3, W', hEE] at h2
  exact h2

/-- The rest of the phase of the cap gap: that of the placed wedge at the point reflected in
the cut. -/
def capShift (e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (φ : ℝ) (p : Point × Dir) : ℝ :=
  edgeShift e s φ (e.symm (flipCoord 2 (e p.1)), p.2)

/-- The rest of the phase of the cap gap is smooth. -/
theorem contDiff_capShift (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (φ : ℝ) :
    ContDiff ℝ ∞ (capShift e s φ) := by
  have hsm (f : Point ≃ᵃⁱ[ℝ] Point) : ContDiff ℝ ∞ f := by
    have h2 : (f : Point → Point) = fun z => f.linearIsometryEquiv z + f 0 := by
      funext z
      simpa using f.map_vadd 0 z
    rw [h2]
    exact f.linearIsometryEquiv.contDiff.add contDiff_const
  have hr (j : Fin 3) : ContDiff ℝ ∞ fun d : Dir => s (d 0 ^ 2 + d j ^ 2) :=
    hs.comp (by fun_prop)
  have hout : ContDiff ℝ ∞ (rayOut s φ) := by
    refine (contDiff_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact ((hr 1).mul contDiff_const).sub (by fun_prop)
    · exact ((hr 1).mul contDiff_const).add (by fun_prop)
    · exact contDiff_apply ℝ ℝ 0
  have hin : ContDiff ℝ ∞ (rayIn s φ) := by
    refine (contDiff_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact ((hr 2).mul contDiff_const).sub (by fun_prop)
    · exact ((hr 2).mul contDiff_const).add (by fun_prop)
    · exact (contDiff_apply ℝ ℝ 0).neg
  have h1 : ContDiff ℝ ∞ fun p : Point × Dir => e.symm (flipCoord 2 (e p.1)) :=
    (hsm e.symm).comp ((flipCoord 2).toContinuousLinearEquiv.contDiff.comp
      ((hsm e).comp contDiff_fst))
  have h2 : ContDiff ℝ ∞ (edgeShift e s φ) := by
    unfold edgeShift
    exact ((hout.comp contDiff_snd).inner ℝ contDiff_const).add
      ((hin.comp contDiff_snd).inner ℝ ((hsm e).comp contDiff_fst))
  exact h2.comp (h1.prodMk contDiff_snd)

/-- The reflected front kernel is the kernel of a chain with the reflected phase and the
negative density. -/
theorem neg_frontKernel_cap (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} {T : ℝ}
    (hs : SmoothCosineBelow s T) (μ φ : ℝ) {b : Dir → ℝ}
    (hb : ∀ v, b v ≠ 0 → v 0 ^ 2 + v 1 ^ 2 < T ∧ v 0 ^ 2 + v 2 ^ 2 < T) (l : ℝ)
    (z : Point × Point) :
    -frontKernel μ φ φ b l (e z.1) (flipCoord 2 (e z.2)) =
      edgeKernel (edgeDir e s φ) (capShift e s φ) (fun d => -twoDensity μ φ φ b d) l z := by
  have h := frontKernel_two e hs μ φ φ hb l (z.1, e.symm (flipCoord 2 (e z.2)))
  rw [AffineIsometryEquiv.apply_symm_apply] at h
  rw [h, edgeKernel, edgeKernel, dirWave, dirWave, ← mul_neg, ← integral_neg]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun d => ?_))
  have he : dirPhase (edgeDir e s φ) (twoShift e s φ φ) z.1 (e.symm (flipCoord 2 (e z.2))) d =
      dirPhase (edgeDir e s φ) (capShift e s φ) z.1 z.2 d := rfl
  simp only [he, mul_neg]

/-- **The front field of the chain at the apex.** For the placed product gap, with equal
azimuths, the front is the superposition of plane waves with the data above. -/
theorem exists_hasFront_capEdge (regular : ModelsRegular) {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi)
    {φ r r' : ℝ} (hφ : φ ∈ Ioo 0 β)
    (h1 : Real.cos (Real.pi / β * (φ - φ)) ≠ Real.cos (Real.pi * (Real.pi / β)))
    (h2 : Real.cos (Real.pi / β * (φ + φ)) ≠ Real.cos (Real.pi * (Real.pi / β)))
    (hr : 0 < r) (hr' : 0 < r') {x₀ y₀ : Point}
    (hx : planePart x₀ = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    (hy : planePart y₀ = (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    (hx2 : 0 < x₀ 2) (hy2 : 0 < y₀ 2)
    {ℓ : ℝ} (hℓ : ℓ = Real.sqrt ((r + r') ^ 2 + (x₀ 2 + y₀ 2) ^ 2))
    (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} {T : ℝ} (hs : SmoothCosineBelow s T)
    (haT : ((x₀ 2 + y₀ 2) / ℓ) ^ 2 < T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, WindowCutoff ρ ℓ ε → ∀ b : Dir → ℝ,
      ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball ![(x₀ 2 + y₀ 2) / ℓ, 0, 0] ε →
        b =ᶠ[𝓝 ![(x₀ 2 + y₀ 2) / ℓ, 0, 0]] 1 → ∃ δ : ℝ, 0 < δ ∧
          HasFront ((WaveModel.edgeProduct β).modes e) (fun t => (ρ t : ℂ))
            (edgeKernel (edgeDir e s φ) (capShift e s φ)
              (fun d => -twoDensity (Real.pi / β) φ φ b d)) (e.symm x₀) (e.symm y₀) δ := by
  set a := (x₀ 2 + y₀ 2) / ℓ with ha
  have hnear : ∀ᶠ v : Dir in 𝓝 ![a, 0, 0],
      v 0 ^ 2 + v 1 ^ 2 < T ∧ v 0 ^ 2 + v 2 ^ 2 < T := by
    have h (j : Fin 3) (hj : (![a, 0, 0] : Dir) j = 0) :
        ∀ᶠ v : Dir in 𝓝 ![a, 0, 0], v 0 ^ 2 + v j ^ 2 < T := by
      have hc : Continuous fun v : Dir => v 0 ^ 2 + v j ^ 2 := by fun_prop
      refine hc.continuousAt.eventually_lt_const ?_
      simpa [hj] using haT
    exact (h 1 rfl).and (h 2 rfl)
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  obtain ⟨ε, hε, h⟩ := exists_hasFront_apexCap regular hβ hφ hφ h1 h2 hr hr' hx hy hx2 hy2 hℓ
  refine ⟨min ε ε₁, lt_min hε hε₁, fun ρ hw b hb hbt hb1 => ?_⟩
  have hbs : ∀ v, b v ≠ 0 → v 0 ^ 2 + v 1 ^ 2 < T ∧ v 0 ^ 2 + v 2 ^ 2 < T := fun v hv =>
    hball v (Metric.ball_subset_ball (min_le_right _ _) (hbt (subset_tsupport _ hv)))
  obtain ⟨δ, hδ, hf⟩ := h ρ (hw.mono (min_le_left _ _)) b hb (hbt.trans (Metric.ball_subset_ball (min_le_left _ _))) hb1
  refine ⟨δ, hδ, ?_⟩
  have hp := HasFront.placeProduct hf e
  have he : (fun (l : ℝ) (z : Point × Point) =>
      -frontKernel (Real.pi / β) φ φ b l (e z.1) (flipCoord 2 (e z.2))) =
        edgeKernel (edgeDir e s φ) (capShift e s φ)
          (fun d => -twoDensity (Real.pi / β) φ φ b d) :=
    funext₂ fun l z => neg_frontKernel_cap e hs _ φ hbs l z
  rwa [he] at hp

end HearingTetrahedra.Wave.RowEvaluation
