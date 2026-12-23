import HearingTetrahedra.GermFormula.PlanarEventualLimit
import HearingTetrahedra.GermFormula.CrossingEndpoint
import HearingTetrahedra.GermFormula.BlockPlanarCells

/-!
# The large-time readout of the polar measure

The whole finite-time density can have image transitions outside the strict windows. Only
eventual nonnegativity and integrability of the window-local representative are required to read
its large-time limit.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Finiteness of the original record integral proves finiteness of
the eventual nonnegative polar density after exact measure transport. -/
theorem eventual_polar_representation (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (h : BlockPolarDensity D U K)
    (hm : ∀ n, Measurable (fun z : ShellPoint => K n z.1 z.2.1 z.2.2.1 z.2.2.2))
    (hK : UniformCrossingAsymptotic K ‖D.q‖ D.nu
      (Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi))
      (Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi))) :
    ∀ᶠ n in atTop, (crossingMass D U n).toReal =
      D.lam^2*D.area*nestedIntegral (polarDensity D U K n) := by
  filter_upwards [polarDensity_eventually_nonneg D U K hK,
    eventually_gt_atTop (0:ℕ)] with n hnn hn
  let f : ShellPoint → ℝ := fun z =>
    polarDensity D U K n z.1 z.2.1 z.2.2.1 z.2.2.2
  have ha : 0<D.area := sqrt_pos.mpr D.area_pos
  have hb : 0<D.lam^2*D.area := mul_pos (sq_pos_of_pos D.lam_pos) ha
  have he : crossingMass D U n =
      ENNReal.ofReal (D.lam^2*D.area)*(∫⁻ z, ENNReal.ofReal (f z) ∂shellMeasure) := by
    rw [crossingMass_polarMeasure,h n hn,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  have hfin : (∫⁻ z, ENNReal.ofReal (f z) ∂shellMeasure) ≠ ⊤ := by
    intro ht
    have hm := crossingMass_ne_top D U n
    rw [he,ht,ENNReal.mul_top (by
      exact ENNReal.ofReal_ne_zero_iff.mpr hb)] at hm
    exact hm rfl
  have hmeas : Measurable f := polarDensity_measurable D U K n (hm n)
  have hi : Integrable f shellMeasure := by
    refine ⟨hmeas.aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)).2 (lt_top_iff_ne_top.mpr hfin)
  rw [he,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.le,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn) hi.aestronglyMeasurable]
  rw [← nested_eq_shellIntegral _ hi]

/-- The exact kernel limit from the density of any chosen
uniform optical representative. -/
theorem planarKernelLimit_of_density
    (h : ∀ (D : PlanarBlock) (U : OpticalWindows D),
      ∃ K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ,
        BlockPolarDensity D U K ∧
        (∀ n, Measurable (fun z : ShellPoint => K n z.1 z.2.1 z.2.2.1 z.2.2.2)) ∧
        UniformCrossingAsymptotic K ‖D.q‖ D.nu
          (Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi))
          (Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi))) : PlanarKernelLimit := by
  apply planarKernelLimit_of_eventual_polar
  intro D U
  obtain ⟨K,hD,hm,hK⟩ := h D U
  exact ⟨K,eventual_polar_representation D U K hD hm hK,hm,hK⟩

end HearingTetrahedra.GermFormula.BlockAmplitude
