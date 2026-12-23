import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkFront
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkSection
import HearingTetrahedra.Wave.RowEvaluation.PathTransport

/-!
# The section data at the apex

The closed orbit at the apex meets the cut of the product model and one mirror. The reflection in
the cut sits in the rest of the phase of the first gap. It is moved into the placement of the
incoming side, and then the data is that of a two-mirror orbit with equal azimuths.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The placement of the incoming side: the placement followed by the reflection in the cut. -/
def cutPlace (e : Point ≃ᵃⁱ[ℝ] Point) : Point ≃ᵃⁱ[ℝ] Point :=
  e.trans (flipCoord 2).toAffineIsometryEquiv

/-- The motion of the whole orbit, the reflection in the cut included. -/
def apexTurn (e G : Point ≃ᵃⁱ[ℝ] Point) : Point ≃ᵃⁱ[ℝ] Point :=
  (G.trans e).trans (cutPlace e).symm

/-- The incoming placement after the whole motion is the outgoing placement after the images. -/
theorem cutPlace_apexTurn (e G : Point ≃ᵃⁱ[ℝ] Point) (x : Point) :
    cutPlace e (apexTurn e G x) = e (G x) := by
  simp [apexTurn]

/-- The directions seen before the whole motion. -/
theorem pullDir_apex (e G : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (φ : ℝ) :
    pullDir (apexTurn e G) (edgeDir (cutPlace e) s φ) = pullDir G (edgeDir e s φ) := by
  funext d
  have h : ∀ x, (cutPlace e).linearIsometryEquiv ((apexTurn e G).linearIsometryEquiv x) =
      e.linearIsometryEquiv (G.linearIsometryEquiv x) := by
    intro x
    have h1 := (cutPlace e).map_vsub (apexTurn e G x) (apexTurn e G 0)
    have h2 := (apexTurn e G).map_vsub x 0
    have h3 := e.map_vsub (G x) (G 0)
    have h4 := G.map_vsub x 0
    simp only [vsub_eq_sub, sub_zero, cutPlace_apexTurn] at h1 h2 h3 h4
    rw [h2, h1, ← h3, ← h4]
  apply (apexTurn e G).linearIsometryEquiv.injective
  apply (cutPlace e).linearIsometryEquiv.injective
  simp only [pullDir, edgeDir]
  rw [h (G.linearIsometryEquiv.symm _)]
  simp only [LinearIsometryEquiv.apply_symm_apply]

/-- The rest of the phase seen before the whole motion. -/
theorem pullShift_apex (e G : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (φ : ℝ) :
    pullShift (apexTurn e G) (edgeDir (cutPlace e) s φ) (twoShift (cutPlace e) s φ φ) =
      pullShift G (edgeDir e s φ) (capShift e s φ) := by
  funext p
  have hin (f : Point ≃ᵃⁱ[ℝ] Point) (x v : Point) :
      ⟪f.linearIsometryEquiv.symm v, x⟫ = ⟪v, f x⟫ - ⟪v, f 0⟫ := by
    have h := f.map_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at h
    rw [← inner_sub_right, ← h, ← f.linearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
  have hcap : e (e.symm (flipCoord 2 (e p.1))) = cutPlace e p.1 := by
    simp [cutPlace]
  simp only [pullShift, edgeDir, twoShift, capShift, edgeShift, hcap]
  rw [hin, hin, cutPlace_apexTurn]
  ring

/-- **The section data at the apex.** A frame at a point of the orbit, matched on the incoming
side with the placement reflected in the cut, gives the data of the base integral for the
directions and phase of the cap gap. -/
theorem exists_sectionData_apex {e G : Point ≃ᵃⁱ[ℝ] Point} {φ a Q X Y T : ℝ}
    {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point}
    (h : MirrorFrame (cutPlace e) φ φ a Q 0 Q X Y o p₀ (apexTurn e G)) (hQ : 0 < Q)
    (haQ : a ^ 2 + Q ^ 2 = 1) (hT : a ^ 2 < T) (hT1 : T < 1) {s : ℝ → ℝ}
    (hs : SmoothCosineBelow s T) (hXY : X + Y ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : Dir → ℂ, ContDiff ℝ ∞ q →
      tsupport q ⊆ Metric.closedBall (![a, 0, 0] : Dir) ρ →
      ∃ χ : Plane × ℝ → Dir, ∃ J : Plane × ℝ → ℂ, ∃ Ψ ζ : Plane × ℝ → ℝ, ∃ ε : ℝ,
        SectionData o p₀ (pullDir G (edgeDir e s φ))
          (pullShift G (edgeDir e s φ) (capShift e s φ)) q χ J Ψ ζ ε ∧
        ∀ u : ℝ, |u| < ε →
          χ (0, u) = mirrorClosed a Q 0 Q u ∧
          Ψ (0, u) = (X + Y) * Real.sqrt (1 - u ^ 2) ∧
          J (0, u) = (((Q * Real.sqrt (1 - u ^ 2) - a * 0 * u / Q) ^ 2 /
            (2 * Q * (1 - u ^ 2)) : ℝ) : ℂ) ∧
          ⟪pullDir G (edgeDir e s φ) (mirrorClosed a Q 0 Q u), o 0⟫ = Real.sqrt (1 - u ^ 2) := by
  have hc : MirrorConstants a Q 0 Q := ⟨hQ, hQ, by ring, haQ⟩
  have := h.exists_sectionData hc hT hT1 hs hXY
  rwa [pullDir_apex, pullShift_apex] at this

end HearingTetrahedra.Wave.RowEvaluation
