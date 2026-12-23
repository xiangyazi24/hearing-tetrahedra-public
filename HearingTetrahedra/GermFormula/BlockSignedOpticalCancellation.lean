import HearingTetrahedra.GermFormula.BlockSurvivalInclusion

/-! # Signed image cancellation without assuming positivity of the
optical representative

A bounded endpoint test has finite single-wall mass at each fixed
starting point. The algebra with positive and negative parts then
proves positivity on the retained window by testing the negative
part itself. No subtraction of infinite measures is used.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory Set
open scoped ENNReal

/-- Positive/negative-part form of the pointwise image cancellation. -/
theorem signed_image_balance {F W A B K : ℝ}
    (hF : 0≤F) (hW : 0≤W) (hA : 0≤A) (hB : 0≤B)
    (he : K+A+B=F+W) :
    ENNReal.ofReal K+ENNReal.ofReal A+ENNReal.ofReal B =
      ENNReal.ofReal F+ENNReal.ofReal W+ENNReal.ofReal (-K) := by
  by_cases hK : 0≤K
  · have hn : ENNReal.ofReal (-K)=0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [hn,add_zero,← ENNReal.ofReal_add hF hW,
      ← ENNReal.ofReal_add hK hA,← ENNReal.ofReal_add (add_nonneg hK hA) hB,he]
  · have hK' : K≤0 := le_of_lt (lt_of_not_ge hK)
    rw [ENNReal.ofReal_eq_zero.mpr hK',zero_add,← ENNReal.ofReal_add hA hB,
      ← ENNReal.ofReal_add hF hW,
      ← ENNReal.ofReal_add (add_nonneg hF hW) (neg_nonneg.mpr hK')]
    congr 1
    linarith

/-- On a bounded endpoint test the finite common wall mass cancels.
This identifies the positive part with hit mass plus negative
part, rather than presuming a sign for the analytic representative. -/
theorem signed_hit_balance {H A B F W Kp Kn : ℝ≥0∞}
    (ha : A≠⊤) (hb : B≠⊤)
    (h₁ : H+A+B=F+W) (h₂ : Kp+A+B=F+W+Kn) :
    Kp=H+Kn := by
  have h := h₂.trans (congrArg (fun x : ℝ≥0∞ => x+Kn) h₁.symm)
  exact (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr ⟨ha,hb⟩)).mp
    (by simpa only [add_assoc,add_left_comm,add_comm] using h)

/-- Test the negative-support separately. The positive-part density
then vanishes identically. This is what permits the final nonnegative
LIntegral formula without a prior optical sign theorem. -/
theorem signed_negative_test_zero {H Kn : ℝ≥0∞} (h : 0=H+Kn) :
    H=0 ∧ Kn=0 := by
  have hsum : H+Kn=0 := h.symm
  exact add_eq_zero.mp hsum

/-- Abstract section-level conclusion. The hypothesis is obtained by adding the exact wall and
wedge densities for the original shared path and testing their inclusion-exclusion balance. It
suffices to prove it at bounded measurable tests; no regularity or sign of the optical formula
beyond measurability is required. -/
theorem signed_density_of_bounded_balance
    {X : Type*} [MeasurableSpace X] {mu nu : Measure X}
    (K : X → ℝ) (hK : Measurable K)
    (h : ∀ g : X → ℝ≥0∞, Measurable g → (∀ x, g x≤1) →
      (∫⁻ x, ENNReal.ofReal (K x)*g x ∂nu) =
        (∫⁻ x, g x ∂mu)+(∫⁻ x, ENNReal.ofReal (-K x)*g x ∂nu)) :
    mu = nu.withDensity (fun x => ENNReal.ofReal (K x)) := by
  let S := {x | K x<0}
  have hS : MeasurableSet S := measurableSet_lt hK measurable_const
  have hn : (∫⁻ x in S, ENNReal.ofReal (-K x) ∂nu)=0 := by
    let g : X → ℝ≥0∞ := S.indicator (fun _ => 1)
    have hg : Measurable g := measurable_const.indicator hS
    have hg₁ (x : X) : g x≤1 := by
      by_cases hx : x∈S <;> simp [g,hx]
    have hh := h g hg hg₁
    have hz : (∫⁻ x, ENNReal.ofReal (K x)*g x ∂nu)=0 := by
      rw [← lintegral_zero]
      apply lintegral_congr
      intro x
      by_cases hx : x∈S
      · have hx' : K x<0 := hx
        simp [g,hx,ENNReal.ofReal_eq_zero.mpr hx'.le]
      · simp [g,hx]
    rw [hz] at hh
    have h0 := (signed_negative_test_zero hh).2
    rw [← h0,← lintegral_indicator hS]
    apply lintegral_congr
    intro x
    by_cases hx : x∈S <;> simp [g,hx]
  have hae : ∀ᵐ x ∂nu, 0≤K x := by
    have h0 := (lintegral_eq_zero_iff' (hK.neg.ennreal_ofReal).aemeasurable).mp hn
    have hzero : ∀ᵐ x ∂nu.restrict S, False := by
      filter_upwards [h0,ae_restrict_mem hS] with x hx hxS
      have hp : 0 < ENNReal.ofReal (-K x) :=
        ENNReal.ofReal_pos.mpr (neg_pos.mpr (show K x<0 from hxS))
      exact hp.ne' hx
    have hsnull : nu S=0 := by
      have HH : (nu.restrict S) Set.univ=0 := by
        simpa only [ae_iff,not_false_eq_true,Set.ofPred_true] using hzero
      simpa [Measure.restrict_apply_univ] using HH
    rw [ae_iff]
    simpa [S,not_le] using hsnull
  ext T hT
  let g : X → ℝ≥0∞ := T.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hT
  have hg₁ (x : X) : g x≤1 := by by_cases hx : x∈T <;> simp [g,hx]
  have hh := h g hg hg₁
  have hn' : (∫⁻ x, ENNReal.ofReal (-K x)*g x ∂nu)=0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [hae] with x hx
    simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx)]
  rw [hn',add_zero] at hh
  rw [withDensity_apply _ hT]
  have hm : (∫⁻ x, g x ∂mu)=mu T := by
    unfold g
    rw [lintegral_indicator hT]
    simp
  rw [hm] at hh
  rw [← hh,← lintegral_indicator hT]
  apply lintegral_congr
  intro x
  by_cases hx : x∈T <;> simp [g,hx]

end HearingTetrahedra.GermFormula.BlockAmplitude
