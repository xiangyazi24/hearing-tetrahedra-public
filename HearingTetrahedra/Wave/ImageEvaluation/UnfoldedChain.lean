import HearingTetrahedra.Wave.ImageEvaluation.IsolatedChain
import HearingTetrahedra.Wave.ImageEvaluation.GroupUnfolding
import HearingTetrahedra.Wave.RowEvaluation.GapOperator

/-!
# Chains of image models near an isolated closed line

A chain of gaps treated by images is a signed sum of chains of free waves with the motions of the
groups. If only one choice of motions unfolds the tuples in the support of the weight to a straight
closed line, and this line is isolated, the trace of the chain is a constant multiple of the pure
oscillation up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ}

/-- The motions of the marks for a choice of one group element in every gap. -/
def chainMotion (I : Fin (m + 1) → ImageGroup) (e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    (γ : ∀ j, (I j).Element) (j : Fin (m + 1)) : Point ≃ᵃⁱ[ℝ] Point :=
  imageMotion (I j) (e j) (γ j)

private theorem motion_sub (G : Point ≃ᵃⁱ[ℝ] Point) (x y : Point) :
    G.linearIsometryEquiv (x - y) = G x - G y := by
  rw [motion_apply G x, motion_apply G y, map_sub]
  abel

/-- The term of one choice of group elements is the trace of a chain of free waves, if the marks in
the support of the weight lie in the chambers. -/
theorem unfoldedTrace_eq_freeChain (I : Fin (m + 1) → ImageGroup)
    (e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (γ : ∀ j, (I j).Element) {w : MarkedPoint m → ℂ}
    (hcut : ∀ z, w z ≠ 0 → chamberCut I e z.1 = 1) (k : ℝ) :
    unfoldedTrace I e γ w k = freeChain (chainMotion I e γ) w k := by
  let R (j : Fin (m + 1)) : Point ≃ₗᵢ[ℝ] Point := (e j).linearIsometryEquiv
  let T : (Fin (m + 1) → Point) ≃ᵐ (Fin (m + 1) → Point) :=
    MeasurableEquiv.piCongrRight fun j => (R j).toHomeomorph.toMeasurableEquiv
  have hT : MeasurePreserving T := volume_preserving_pi fun j => (R j).measurePreserving
  have hTa (ξ : Fin (m + 1) → Point) (j) : T ξ j = R j (ξ j) := rfl
  rw [unfoldedTrace, freeChain, ← hT.integral_comp T.measurableEmbedding]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  have h1 (j : Fin (m + 1)) :
      planeWave (R j (ξ j)) ((I j).action (γ j) (e j (x (j + 1))) - e j (x j)) =
        planeWave (ξ j) (gapVector (chainMotion I e γ) x j) := by
    have h2 : (I j).action (γ j) (e j (x (j + 1))) - e j (x j) =
        R j (gapVector (chainMotion I e γ) x j) := by
      simp only [R, gapVector, motion_sub, chainMotion, imageMotion]
      congr 1
      exact ((e j).apply_symm_apply _).symm
    rw [h2, planeWave, planeWave, LinearIsometryEquiv.inner_map_map]
  simp only [hTa, h1, LinearIsometryEquiv.norm_map]
  by_cases hx : ∃ s, w (x, s) ≠ 0
  · obtain ⟨s, hs⟩ := hx
    rw [hcut _ hs, one_mul]
  · push Not at hx
    have h3 : delayTransform w (fun j => k - ‖ξ j‖) x = 0 := by
      rw [delayTransform]
      simp only [hx, zero_mul, integral_zero]
    rw [h3, mul_zero, mul_zero]

/-- A chain of reflection groups whose choices of group elements do not unfold any tuple in the
support of the weight has a rapidly decaying trace. -/
theorem rapidDecay_groupChain (I : Fin (m + 1) → ImageGroup)
    (e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {w : MarkedPoint m → ℂ} (hw : JointTest w)
    (hcut : ∀ z, w z ≠ 0 → chamberCut I e z.1 = 1)
    (hnot : ∀ γ, ∀ z ∈ tsupport w, ∀ ν, ¬ UnfoldsAlong (chainMotion I e γ) ν z) :
    RapidDecay (chainTrace (fun j => placedGap (I j) (e j)) w) := by
  classical
  have h1 : RapidDecay fun k => ∑ γ, chainSign I γ * freeChain (chainMotion I e γ) w k :=
    RapidDecay.sum _ fun γ _ => rapidDecay_const_mul _ (rapidDecay_freeChain _ hw (hnot γ))
  refine (congrArg RapidDecay (funext fun k => ?_)).mp h1
  rw [groupTrace_eq_unfolded I e hw k]
  simp only [unfoldedTrace_eq_freeChain _ e _ hcut]

/-- **A chain of image models near an isolated closed line.** One choice `γ₀` of group elements has
the isolated closed line with directions `ν`; the other choices do not unfold any tuple in the
support of the weight. -/
theorem exists_image_chain (I : Fin (m + 1) → ImageGroup)
    (e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {w : MarkedPoint m → ℂ} (hw : JointTest w)
    (hcut : ∀ z, w z ≠ 0 → chamberCut I e z.1 = 1)
    (hpos : ∀ z ∈ tsupport w, 0 < ∑ j, z.2 j) (γ₀ : ∀ j, (I j).Element)
    (hother : ∀ γ, γ ≠ γ₀ → ∀ z ∈ tsupport w, ∀ ν,
      ¬ UnfoldsAlong (chainMotion I e γ) ν z)
    {ν : Fin (m + 1) → Point} (hν : ∀ j, ‖ν j‖ = 1)
    (hM : ∀ j, (chainMotion I e γ₀ j).linearIsometryEquiv (ν (j + 1)) = ν j)
    (hiso : ∀ x : Fin (m + 1) → Point, (∀ j,
      (chainMotion I e γ₀ j).linearIsometryEquiv (x (j + 1)) = x j) →
        ∃ c : ℝ, x = c • ν)
    (hL : 0 < lineLength (chainMotion I e γ₀) ν)
    {h : (Fin (m + 1) → ℝ) → ℂ} (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {r₁ : ℝ} (h0 : ∀ z ≤ -r₁, f z = 0) (h1 : ∀ z, r₁ ≤ z → f z = 1)
    (i₀ i₁ : Fin (m + 1)) (q₀ q₁ : Point)
    (hmodel : ∀ z, UnfoldsAlong (chainMotion I e γ₀) ν z →
      w =ᶠ[𝓝 z] fun z => (lineStep ν f i₀ i₁ q₀ q₁ z.1 : ℂ) * h z.2) :
    ∃ C : ℂ, RapidDecay fun k => chainTrace (fun j => placedGap (I j) (e j)) w k -
      C * wave k (lineLength (chainMotion I e γ₀) ν) := by
  classical
  obtain ⟨C, hC⟩ := exists_isolated_chain hν hM hiso hL hh hhc hf h0 h1 i₀ i₁ q₀ q₁ hw hpos hmodel
  have hrest : RapidDecay fun k => ∑ γ ∈ Finset.univ.erase γ₀,
      chainSign I γ * freeChain (chainMotion I e γ) w k :=
    RapidDecay.sum _ fun γ hγ => rapidDecay_const_mul _
      (rapidDecay_freeChain _ hw (hother γ (Finset.ne_of_mem_erase hγ)))
  refine ⟨chainSign I γ₀ * C, ?_⟩
  refine (congrArg RapidDecay (funext fun k => ?_)).mp
    ((rapidDecay_const_mul (chainSign I γ₀) hC).add hrest)
  rw [groupTrace_eq_unfolded I e hw k]
  simp only [unfoldedTrace_eq_freeChain _ e _ hcut]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ₀)]
  ring

end HearingTetrahedra.Wave.ImageEvaluation
