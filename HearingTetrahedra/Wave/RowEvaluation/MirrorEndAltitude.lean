import HearingTetrahedra.Wave.RowEvaluation.AltitudeApexTieLink
import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkSection
import HearingTetrahedra.Wave.RowEvaluation.MirrorEndBase

/-!
# The integral at the base point at the vertex of an altitude band

At the vertex the incoming side is reflected in the cut, the front has the opposite densities,
and the reflection in the base has the sign `-1`; the two signs cancel.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The phase of the front at an optical azimuth is that of the cap. -/
theorem apexTieShift_eq (e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (δ : ℝ) :
    apexTieShift e s δ = capShift e s δ := rfl

/-- A function and its opposite have the same support. -/
theorem tsupport_opposite {E : Type*} [TopologicalSpace E] (f : E → ℂ) :
    tsupport (-f) = tsupport f := by
  rw [tsupport, tsupport, Function.support_neg]

/-- **The integral at the base point at the vertex of an altitude band with one tie.** The value is
that of the numerator `n` and of the density `poleHalf (-1) bc`. -/
theorem apexTieBaseValue (value : MirrorBaseValue) {e G : Point ≃ᵃⁱ[ℝ] Point} {δ a Q x L : ℝ}
    {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} (hc : MirrorConstants a Q 0 Q)
    (hf : MirrorFrame (cutPlace e) δ δ a Q 0 Q x (L - x) o p₀ (apexTurn e G)) (hL : 0 < L)
    {s : ℝ → ℝ} {T : ℝ} (hs : SmoothCosineBelow s T) (hT : T < 1) (haT : a ^ 2 < T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : ℕ) (D : EndLink r) (bc : Dir → ℝ) (n : Dir → ℂ), D.base = p₀ →
      D.frame = endFrame o → D.sign = -1 → D.turn = G → D.dir = edgeDir e s δ →
      D.shift = apexTieShift e s δ → D.numer = -n → D.plane = -poleHalf (-1) bc → D.Fits L →
      pathSign D.model D.image = -1 → tsupport bc ⊆ Metric.ball ![a, 0, 0] ε →
      bc =ᶠ[𝓝 ![a, 0, 0]] 1 → ∀ ν : ℝ, ν ≠ 0 → Real.sin (Real.pi * ν) ≠ 0 →
      Real.cos (ν * (δ + δ)) = Real.cos (Real.pi * ν) →
      (∀ u, poleCoord (-1) u ≠ 0 → n u = twoDensity ν δ δ bc u * (poleCoord (-1) u : ℂ)) →
      ∀ R₀ : ℝ, 0 < R₀ → ∃ (b₀ b₁ : Point → ℝ) (r₁ size : ℝ), IsAperture b₀ D.base R₀ ∧
        IsAperture b₁ D.base R₀ ∧ 0 < r₁ ∧ 0 < size ∧
        (∀ z ∈ Metric.ball D.base r₁, b₀ z = 1 ∧ b₁ z = 1) ∧
        ∀ (P : SectionProfile) (inner outer : ℝ), ContDiff ℝ ∞ P.step →
          ContDiff ℝ ∞ P.profile → HasCompactSupport P.profile → EndProfile P inner outer →
          outer < size → P.origin = D.base →
          (P.frame 1 = D.frame 1 ∨ P.frame 1 = -D.frame 1) →
          (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < size ∧ (∀ t ≤ -ℓ, P.step t = 0) ∧ ∀ t, ℓ ≤ t → P.step t = 1) →
          ∃ η₁ : ℝ, 0 < η₁ ∧ D.BaseValue b₀ (fun z => P.profile (P.across z) * b₁ z) P.step η₁
            (endSum L a Q 0 Q n (poleHalf (-1) bc) (∫ t, P.profile t)) := by
  obtain ⟨ε, hε, value⟩ := value (cutPlace e) (apexTurn e G) δ δ a Q 0 Q x (L - x) o p₀ hc hf
    (by linarith) s T hs hT haT
  refine ⟨ε, hε, fun r D bc n hbase hframe hsign hturn hdir hshift hnumer hplane fits hpar hbs hb1
    ν hν hsin hopt hnum R₀ hR₀ => ?_⟩
  have hn : ContDiff ℝ ∞ n := by
    have h1 := fits.numer_smooth
    rw [hnumer] at h1
    simpa using h1.neg
  obtain ⟨b₀, b₁, r₁, size, g1, g2, g3, g4, g5, g6⟩ := value r D hbase hframe hsign
    (by rw [hturn, hdir, pullDir_apex])
    (by rw [hturn, hdir, hshift, apexTieShift_eq, pullShift_apex])
    fits.numer_smooth fits.plane_smooth
    (by rw [hnumer, tsupport_opposite]; exact (tsupport_numer hn.continuous hnum).trans hbs)
    (by rw [hplane, tsupport_opposite]; exact tsupport_poleHalf hbs)
    (by
      filter_upwards [hc.numer_even hn.continuous hnum hν hsin hopt hb1] with u hu
      rw [hnumer, Pi.neg_apply, Pi.neg_apply, mul_neg, mul_neg, hu]) R₀ hR₀
  refine ⟨b₀, b₁, r₁, size, g1, g2, g3, g4, g5, fun P inner outer k1 k2 k3 k4 k5 k6 k7 k8 => ?_⟩
  obtain ⟨η₁, hη₁, h3⟩ := g6 P inner outer k1 k2 k3 k4 k5 k6 k7 k8
  refine ⟨η₁, hη₁, ?_⟩
  have h4 : (fun l => pathSign D.model D.image * endSum (x + (L - x)) a Q 0 Q D.numer D.plane
      (∫ t, P.profile t) l) = endSum L a Q 0 Q n (poleHalf (-1) bc) (∫ t, P.profile t) := by
    funext l
    have e1 (u : ℝ) : endFirst a Q 0 Q (-n) u = -endFirst a Q 0 Q n u := by
      rw [endFirst, endFirst, fderiv_neg, neg_apply, mul_neg]
    have e2 (u : ℝ) : endPlane a Q 0 Q (-poleHalf (-1) bc) u =
        -endPlane a Q 0 Q (poleHalf (-1) bc) u := by
      rw [endPlane, endPlane, Pi.neg_apply, mul_neg]
    rw [hpar, hnumer, hplane, add_sub_cancel, endSum, endSum]
    simp only [e1, e2, neg_mul, mul_neg, integral_neg]
    ring
  rwa [h4] at h3

end HearingTetrahedra.Wave.RowEvaluation
