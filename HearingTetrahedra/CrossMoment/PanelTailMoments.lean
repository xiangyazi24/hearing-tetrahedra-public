import HearingTetrahedra.CrossMoment.BridgeDurationMaxima

/-! # Integrability and tail conventions for the panel maxima
The same panel carries both directions. Only its one-coordinate marginal laws are used here;
there is no independence hypothesis. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace
namespace HearingTetrahedra.CrossMoment.PanelTailMoments
open BridgeLaw BridgeReadingTransport BridgeWedgeReading BridgeDurationMaxima

private theorem tape_aemeas : AEMeasurable sampleTape P₀ :=
  (pi_tape_ident (raw_pre (axis_unit 0))).aemeasurable_fst

theorem high_nonneg_ae (a : E) : ∀ᵐ r ∂panelLaw, 0 ≤ high a r := by
  change ∀ᵐ r ∂P₀.map sampleTape, 0 ≤ high a r
  apply (ae_map_iff tape_aemeas (measurableSet_le measurable_const (high_meas a))).2
  exact ae_of_all _ fun ω => by
    simpa only [sampleTape,high_raw] using lineMax_nonneg a ω

/-- Finite fourth moment for one unit direction. On the canonical space
the maximum is pointwise nonnegative and its rate-four exponential is
integrable by the exact Gaussian tail. -/
theorem high_fourth {a : E} (ha : ‖a‖=1) :
    Integrable (fun r => high a r ^ 4) panelLaw := by
  have hex : Integrable (fun ω => Real.exp (4*lineMax a ω)) P₀ :=
    integrable_exp_of_tail (P:=P₀) (measurable_lineMax a) (lineMax_nonneg a)
      (C:=1) (c:=1) one_pos zero_le_one (fun u hu => by
        rw [← ofReal_measureReal,measure_lineMax_gt ha hu,one_mul,one_mul])
      (by norm_num : (0:ℝ) ≤ 4)
  have h4 : Integrable (fun ω => lineMax a ω ^ 4) P₀ := by
    apply hex.mono' ((measurable_lineMax a).pow_const 4).aestronglyMeasurable
    apply ae_of_all
    intro ω
    let x := lineMax a ω
    have hx : 0 ≤ x := lineMax_nonneg a ω
    change ‖x^4‖ ≤ Real.exp (4*x)
    rw [Real.norm_of_nonneg (pow_nonneg hx _)]
    calc
      x^4 ≤ (Real.exp x)^4 :=
        pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x]) _
      _ = Real.exp (4*x) := by
        rw [show (4:ℝ)*x = (x+x)+(x+x) by ring]
        simp only [Real.exp_add]
        ring
  change Integrable (fun r => high a r ^ 4) (P₀.map sampleTape)
  apply (integrable_map_measure ((high_meas a).pow_const 4).aestronglyMeasurable tape_aemeas).2
  simpa only [Function.comp_def,sampleTape,high_raw] using h4

/-- Positive levels are non-atoms: ≥ and > give the same exact tail. -/
theorem high_tail_ge {a : E} (ha : ‖a‖=1) (u : ℝ) (hu : 0<u) :
    panelLaw.real {r | u ≤ high a r} = Real.exp (-u^2) := by
  have hne : ∀ᵐ r ∂panelLaw, high a r ≠ u := ae_iff.mpr (by
    simpa only [not_not] using high_no_atom ha hu)
  have he : {r : Tape | u ≤ high a r} =ᵐ[panelLaw] {r | u < high a r} := by
    filter_upwards [hne] with r hr
    exact propext hr.symm.le_iff_lt
  exact (congrArg ENNReal.toReal (measure_congr he)).trans (high_tail ha hu.le)

end HearingTetrahedra.CrossMoment.PanelTailMoments
