import HearingTetrahedra.Wave.LocalModel.WedgeComparison

/-!
# Regularity of the wedge modes from the Parseval identity and a trace bound

A mode family is regular if its modes are locally square integrable, the third power of its
resolvent is locally of trace class, and Bessel's inequality holds. For the modes of wedges and
cut wedges the first property holds because the modes are continuous, the third follows from the
Parseval identity, and the second needs to be known only for the modes in standard coordinates.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- The local trace of the third power of the resolvent of a family is finite. -/
def LocalTraceBound (F : GapModes) : Prop :=
  ∀ R, Integrable (fun a => F.mass R a * ((1 + F.frequency a ^ 2) ^ 3)⁻¹) F.measure

/-- Continuous modes are locally square integrable. -/
private theorem local_sq_of_continuous {F : GapModes} (hc : ∀ a, Continuous (F.mode a))
    (a : ModeIndex) (R : ℝ) :
    IntegrableOn (fun x => ‖F.mode a x‖ ^ 2) (Metric.closedBall (0 : Point) R) :=
  ((hc a).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)

/-- The mass of the modes depends measurably on the mode. -/
private theorem measurable_mass (F : GapModes) (R : ℝ) :
    AEStronglyMeasurable (F.mass R) F.measure := by
  apply StronglyMeasurable.aestronglyMeasurable
  apply StronglyMeasurable.integral_prod_right (f := fun a x => ‖F.mode a x‖ ^ 2)
  exact (F.measurable_mode.norm.pow_const 2).stronglyMeasurable

/-- The local trace bound does not depend on the placement of the model. -/
theorem LocalTraceBound.placed {M : WaveModel} (h : LocalTraceBound (standardModes M))
    (hc : ∀ a, Continuous ((standardModes M).mode a)) (e : Point ≃ᵃⁱ[ℝ] Point) :
    LocalTraceBound (M.modes e) := by
  intro R
  let R' : ℝ := R + ‖e 0‖
  have hsub : Metric.closedBall (0 : Point) R ⊆ e ⁻¹' Metric.closedBall 0 R' := by
    intro x hx
    rw [mem_preimage, mem_closedBall_zero_iff]
    have h1 : dist (e x) (e 0) = dist x 0 := e.dist_map x 0
    have h2 := mem_closedBall_zero_iff.mp hx
    rw [dist_eq_norm, dist_zero_right] at h1
    have h3 := norm_le_norm_sub_add (e x) (e 0)
    linarith
  have hmass (a : ModeIndex) : (M.modes e).mass R a ≤ (standardModes M).mass R' a := by
    have h1 := local_sq_of_continuous hc a R'
    have h2 : MeasurePreserving e volume volume := measurePreserving_affine e
    have h3 : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    have h4 : ∫ x in e ⁻¹' Metric.closedBall 0 R', ‖(standardModes M).mode a (e x)‖ ^ 2 =
        ∫ x in Metric.closedBall 0 R', ‖(standardModes M).mode a x‖ ^ 2 :=
      h2.setIntegral_preimage_emb h3 (fun x => ‖(standardModes M).mode a x‖ ^ 2)
        (Metric.closedBall 0 R')
    change ∫ x in Metric.closedBall 0 R, ‖(standardModes M).mode a (e x)‖ ^ 2 ≤
      ∫ x in Metric.closedBall 0 R', ‖(standardModes M).mode a x‖ ^ 2
    rw [← h4]
    exact setIntegral_mono_set ((h2.integrableOn_comp_preimage h3).mpr h1)
      (.of_forall fun x => sq_nonneg _) hsub.eventuallyLE
  have hm : Measurable fun a => ((1 + (M.modes e).frequency a ^ 2) ^ 3)⁻¹ :=
    (((M.modes e).measurable_frequency.pow_const 2).const_add 1 |>.pow_const 3).inv
  refine (h R').mono' ((measurable_mass (M.modes e) R).mul hm.aestronglyMeasurable)
    (.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg ((M.modes e).mass_nonneg R a) (by positivity))]
  exact mul_le_mul_of_nonneg_right (hmass a) (by positivity)

/-- A model with continuous modes that represents the Dirichlet form of its domain and
satisfies the local trace bound is regular in every placement. -/
theorem regular_of_represents {M : WaveModel} (hM : M.Valid) (hR : ModelRepresents M)
    (hc : ∀ a, Continuous ((standardModes M).mode a)) (h : LocalTraceBound (standardModes M))
    (e : Point ≃ᵃⁱ[ℝ] Point) : (M.modes e).Regular where
  local_sq := local_sq_of_continuous fun a => (hc a).comp e.continuous
  trace := h.placed hc e
  bessel := (hR e ⟨M.placedDomain e, (isOpen_domain hM).preimage e.continuous⟩ rfl).bessel

/-- Regularity of the modes of wedges and cut wedges follows from their Parseval identities
and the local trace bounds in standard coordinates. -/
theorem wedgeModesRegular_of_parseval
    (hw : ∀ (β : ℝ) (hβ : (WaveModel.wedge β).Valid),
      ParsevalOn (standardModes (.wedge β)) (modelOpens hβ))
    (he : ∀ (β : ℝ) (hβ : (WaveModel.edgeProduct β).Valid),
      ParsevalOn (standardModes (.edgeProduct β)) (modelOpens hβ))
    (tw : ∀ β ∈ Ioo 0 Real.pi, LocalTraceBound (standardModes (.wedge β)))
    (te : ∀ β ∈ Ioo 0 Real.pi, LocalTraceBound (standardModes (.edgeProduct β))) :
    WedgeModesRegular := fun β hβ e =>
  ⟨regular_of_represents (M := .wedge β) hβ (modelRepresents_wedge hβ (hw β hβ))
      (fun a => (isEigenfunction_standardWedge hβ a).continuous) (tw β hβ) e,
    regular_of_represents (M := .edgeProduct β) hβ (modelRepresents_edgeProduct hβ (he β hβ))
      (fun a => (isEigenfunction_standardEdgeProduct hβ a).continuous) (te β hβ) e⟩

end HearingTetrahedra.Wave.LocalModel
