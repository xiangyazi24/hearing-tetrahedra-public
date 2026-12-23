import HearingTetrahedra.GermFormula.BlockCellRecentring
import HearingTetrahedra.GermFormula.BlockThresholdLayers
import HearingTetrahedra.GermFormula.BlockPlanarDomination

/-!
# A single integrable majorant on path times physical threshold

The first hit belongs to the unit cell even when its earliest rational
witness does not exist. This allows the long-interval estimate to be
used for the second label only, as required by strict inward drift.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory Set Real BridgeLaw
open scoped ENNReal InnerProductSpace

def recordUpper (D : PlanarBlock) (w : TwoPaths BlockPlane) :=
  emax D.lam D.a D.q (-D.h) (Icc 0 1) w
def recordPast (D : PlanarBlock) (w : TwoPaths BlockPlane) :=
  emax D.lam D.a D.q (-D.h) (Iic 0) w
def recordOther (D : PlanarBlock) (w : TwoPaths BlockPlane) :=
  emax D.lam D.b D.q (-D.h) univ w

private theorem max_at_zero_le (D : PlanarBlock) (a : BlockPlane) {T : Set ℚ}
    (hT : 0∈T) (w : TwoPaths BlockPlane) :
    1 ≤ emax D.lam a D.q (-D.h) T w := by
  refine le_iSup_of_le (⟨0,hT⟩:T) ?_
  simp [value,motion_zero]

theorem record_bounds_ae (D : PlanarBlock) :
    ∀ᵐ w ∂twoPathLaw BlockPlane, recordUpper D w ≠ ⊤ ∧ recordOther D w ≠ ⊤ := by
  have hm : Measurable (fun w => recordUpper D w * recordOther D w) :=
    (measurable_emax _ _ _ _ _).mul (measurable_emax _ _ _ _ _)
  filter_upwards [ae_lt_top hm (planar_record_envelope_finite D).ne] with w hw
  have h1 : 1 ≤ recordUpper D w := max_at_zero_le D _ (by norm_num) w
  have h2 : 1 ≤ recordOther D w := max_at_zero_le D _ (mem_univ _) w
  constructor
  · intro hh
    simp only [hh, ENNReal.top_mul (ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 1).trans_le h2)),
      lt_self_iff_false] at hw
  · intro hh
    simp only [hh, ENNReal.mul_top (ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 1).trans_le h1)),
      lt_self_iff_false] at hw

def rectangleEnvelope (D : PlanarBlock) (w : TwoPaths BlockPlane) (u : BlockPlane) : ℝ≥0∞ :=
  belowWeight D.lam (recordUpper D w) ⟪D.a,u⟫_ℝ * belowWeight D.lam (recordOther D w) ⟪D.b,u⟫_ℝ

theorem measurable_rectangleEnvelope (D : PlanarBlock) :
    Measurable (Function.uncurry (rectangleEnvelope D)) := by
  have ma (a : BlockPlane) : Measurable (fun z : TwoPaths BlockPlane × BlockPlane => positiveExp (D.lam*⟪a,z.2⟫_ℝ)) := by
    unfold positiveExp
    fun_prop
  have mu : Measurable (fun z : TwoPaths BlockPlane × BlockPlane => recordUpper D z.1) := (measurable_emax _ _ _ _ _).comp measurable_fst
  have mv : Measurable (fun z : TwoPaths BlockPlane × BlockPlane => recordOther D z.1) := (measurable_emax _ _ _ _ _).comp measurable_fst
  exact ((ma D.a).ite (measurableSet_le (ma D.a) mu) measurable_const).mul
    ((ma D.b).ite (measurableSet_le (ma D.b) mv) measurable_const)

theorem cutWeight_le_rectangle (D : PlanarBlock) (U : OpticalWindows D) (N j : ℕ)
    (w : TwoPaths BlockPlane) (u : BlockPlane) :
    cutWeight D U N j (cutSample D j w) u ≤ rectangleEnvelope D w u := by
  classical
  unfold cutWeight
  split_ifs with h
  · obtain ⟨_,⟨⟨r,hr,hr'⟩,hm⟩,⟨s,_,hs'⟩⟩ := h
    have hk : 0 ≤ r.val := by
      rcases hm with h0|hm
      · subst j
        have := mem_Ici.mp r.prop
        simpa using this
      · by_contra hn
        exact hm ⟨r,le_of_lt (lt_of_not_ge hn),hr'⟩
    have hU : positiveExp (D.lam*⟪D.a,u⟫_ℝ) ≤ recordUpper D w :=
      (positiveExp_mono (mul_le_mul_of_nonneg_left hr' D.lam_pos.le)).trans <|
        le_iSup_of_le (⟨r.val,hk,hr⟩ : Icc (0:ℚ) 1) le_rfl
    have hV : positiveExp (D.lam*⟪D.b,u⟫_ℝ) ≤ recordOther D w :=
      (positiveExp_mono (mul_le_mul_of_nonneg_left hs' D.lam_pos.le)).trans <|
        le_iSup_of_le (⟨s.val,mem_univ _⟩ : (univ:Set ℚ)) le_rfl
    have e : positiveExp (D.lam*⟪D.a+D.b,u⟫_ℝ) =
        positiveExp (D.lam*⟪D.a,u⟫_ℝ) * positiveExp (D.lam*⟪D.b,u⟫_ℝ) := by
      unfold positiveExp
      rw [inner_add_left,mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    unfold rectangleEnvelope belowWeight
    rw [e,if_pos hU,if_pos hV]
  · exact zero_le

/-- Fubini-domain finite domination, not a bound obtained by multiplying
two expectations. -/
theorem rectangleEnvelope_integrable (D : PlanarBlock) :
    (∫⁻ z, rectangleEnvelope D z.1 z.2 ∂(twoPathLaw BlockPlane).prod volume) < ⊤ := by
  let C := ENNReal.ofReal D.area⁻¹ * (ENNReal.ofReal D.lam⁻¹)^2
  have hc : C ≠ ⊤ := by dsimp [C]; finiteness
  rw [lintegral_prod (fun z : TwoPaths BlockPlane × BlockPlane => rectangleEnvelope D z.1 z.2)
    (measurable_rectangleEnvelope D).aemeasurable]
  have eq : ∀ᵐ w ∂twoPathLaw BlockPlane, (∫⁻ u, rectangleEnvelope D w u) =
      C*(recordUpper D w*recordOther D w) := by
    filter_upwards [record_bounds_ae D] with w hw
    unfold rectangleEnvelope
    rw [joint_threshold_integral D (measurable_belowWeight _ _) (measurable_belowWeight _ _),
      lintegral_belowWeight D.lam_pos hw.1,lintegral_belowWeight D.lam_pos hw.2]
    dsimp [C]
    ring
  have hm : Measurable (fun w => recordUpper D w * recordOther D w) :=
    (measurable_emax _ _ _ _ _).mul (measurable_emax _ _ _ _ _)
  rw [lintegral_congr_ae eq,lintegral_const_mul C hm]
  exact ENNReal.mul_lt_top hc.lt_top (planar_record_envelope_finite D)

def limitingStrip (D : PlanarBlock) (w : TwoPaths BlockPlane) (u : BlockPlane) : ℝ≥0∞ :=
  stripWeight D.lam (recordPast D w) (recordUpper D w) ⟪D.a,u⟫_ℝ *
    belowWeight D.lam (recordOther D w) ⟪D.b,u⟫_ℝ

theorem measurable_limitingStrip (D : PlanarBlock) :
    Measurable (Function.uncurry (limitingStrip D)) := by
  have ma (a : BlockPlane) : Measurable (fun z : TwoPaths BlockPlane × BlockPlane => positiveExp (D.lam*⟪a,z.2⟫_ℝ)) := by
    unfold positiveExp
    fun_prop
  have mu : Measurable (fun z : TwoPaths BlockPlane × BlockPlane => recordUpper D z.1) := (measurable_emax _ _ _ _ _).comp measurable_fst
  have mp : Measurable (fun z : TwoPaths BlockPlane × BlockPlane => recordPast D z.1) := (measurable_emax _ _ _ _ _).comp measurable_fst
  have mv : Measurable (fun z : TwoPaths BlockPlane × BlockPlane => recordOther D z.1) := (measurable_emax _ _ _ _ _).comp measurable_fst
  exact ((ma D.a).ite ((measurableSet_lt mp (ma D.a)).inter (measurableSet_le (ma D.a) mu))
      measurable_const).mul ((ma D.b).ite (measurableSet_le (ma D.b) mv) measurable_const)

/-- After the threshold integral the scale is exactly reciprocal to
the scale multiplying the crossing mass. -/
theorem limitingStrip_mass (D : PlanarBlock) :
    (∫⁻ z, limitingStrip D z.1 z.2 ∂(twoPathLaw BlockPlane).prod volume) =
      ENNReal.ofReal D.area⁻¹ * (ENNReal.ofReal D.lam⁻¹)^2 * D.amplitude := by
  classical
  rw [lintegral_prod (fun z : TwoPaths BlockPlane × BlockPlane => limitingStrip D z.1 z.2)
    (measurable_limitingStrip D).aemeasurable]
  have eq : ∀ᵐ w ∂twoPathLaw BlockPlane, (∫⁻ u, limitingStrip D w u) =
      (ENNReal.ofReal D.area⁻¹ * (ENNReal.ofReal D.lam⁻¹)^2)*
        ((recordUpper D w-recordPast D w)*recordOther D w) := by
    filter_upwards [record_bounds_ae D] with w hw
    unfold limitingStrip
    rw [planar_record_strip D _ hw.1 hw.2]
    ring
  have hpair : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  have hm : Measurable (fun w => (recordUpper D w-recordPast D w)*recordOther D w) :=
    ((measurable_emax _ _ _ _ _).sub (measurable_emax _ _ _ _ _)).mul (measurable_emax _ _ _ _ _)
  rw [lintegral_congr_ae eq,lintegral_const_mul _ hm,
    PlanarBlock.amplitude,hpair,pair_blockMoment (show (0:Fin 2) ≠ 1 by decide)]
  simp [recordUpper,recordPast,recordOther]
end HearingTetrahedra.GermFormula.BlockAmplitude
