import HearingTetrahedra.GermFormula.BlockLogTailLaw
import HearingTetrahedra.GermFormula.BlockRecord

/-!
# Singleton record on the two independent Wiener halves

Only the two longitudinal drift identities enter. No projected process law,
maximum distribution or integrability property is assumed. The reference
payoff is integrated after identifying both path marginals.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Set MeasureTheory ProbabilityTheory BridgeLaw
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One compensatively drifted half, with its rational observation set. -/
def blockMax (x : E) (J : Set ℚ) (ω : BridgeSpace E) : ℝ≥0∞ :=
  ⨆ r : J, positiveExp (⟪motion (r.val:ℝ) ω,x⟫_ℝ-‖x‖^2*(r.val:ℝ))

theorem blockMax_measurable (x : E) (J : Set ℚ) : Measurable (blockMax x J) := by
  unfold blockMax positiveExp
  apply Measurable.iSup
  intro r
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem blockMax_one_le (x : E) {J : Set ℚ} (h : 0 ∈ J) (ω : BridgeSpace E) :
    1 ≤ blockMax x J ω := by
  apply le_iSup_of_le (⟨0,h⟩ : J)
  simp

private theorem future_law {x : E} (hx : x ≠ 0) :
    (bridgeProb E).map (blockMax x (Icc 0 1)) =
      (bridgeProb ℝ).map (fun ω => positiveExp (motionMax (‖x‖^2) ω)) := by
  apply law_from_positive_logtails (blockMax_measurable _ _)
    (show Measurable (fun ω : BridgeSpace ℝ => positiveExp (motionMax (‖x‖^2) ω)) from
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_motionMax _)))
    (blockMax_one_le _ (left_mem_Icc.mpr zero_le_one)) (fun z => by
      simpa using positiveExp_mono (motionMax_nonneg (‖x‖^2) z))
  intro b hb
  have he : {ω : BridgeSpace E | positiveExp b < blockMax x (Icc 0 1) ω} =
      segmentCross x 1 b := by
    ext ω
    simp only [Set.mem_ofPred_eq,blockMax,lt_iSup_iff,positiveExp_lt,segmentCross,Nat.cast_one]
    constructor
    · rintro ⟨r,h⟩; exact ⟨r.val,r.prop,h⟩
    · rintro ⟨r,hr,h⟩; exact ⟨⟨r,hr⟩,h⟩
  rw [he]
  simpa only [positiveExp_lt,Nat.cast_one,one_mul] using segment_real_eq_motionMax hx one_pos hb

private theorem backward_law {x : E} (hx : x ≠ 0) :
    (bridgeProb E).map (blockMax x (Ici 0)) =
      (expMeasure 1).map (fun y => positiveExp (max y 0)) := by
  have := isProbabilityMeasure_expMeasure (r:=1) one_pos
  apply law_from_positive_logtails (blockMax_measurable _ _) (by
    unfold positiveExp; fun_prop)
    (blockMax_one_le _ self_mem_Ici) (fun y => by simpa using positiveExp_mono (le_max_right y 0))
  intro b hb
  have he : {ω : BridgeSpace E | positiveExp b < blockMax x (Ici 0) ω} = pastCross x b := by
    ext ω
    simp only [Set.mem_ofPred_eq,blockMax,lt_iSup_iff,positiveExp_lt,pastCross]
    constructor
    · rintro ⟨r,h⟩; exact ⟨r.val,r.prop,h⟩
    · rintro ⟨r,hr,h⟩; exact ⟨⟨r,hr⟩,h⟩
  rw [he,past_true_marginal hx hb,exp_upper_real b hb]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem forward_eq (a vmin vplus : E) (lam : ℝ)
    (hv : lam*⟪a,vplus⟫_ℝ = -‖lam • a‖^2) (ω : TwoPaths E) :
    emax lam a vmin vplus (Icc 0 1) ω = blockMax (lam • a) (Icc 0 1) ω.2 := by
  unfold emax blockMax positiveExp
  apply iSup_congr
  intro r
  congr 2
  simp only [value,if_neg (not_lt.mpr r.prop.1),inner_add_right,real_inner_smul_right,
    real_inner_comm (motion _ _) a]
  nlinarith only [congrArg (fun q:ℝ => (r.val:ℝ)*q) hv]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem backward_obs (a vmin vplus : E) (lam : ℝ)
    (hv : lam*⟪a,vmin⟫_ℝ = ‖lam • a‖^2) (ω : TwoPaths E) (r : ℚ) (hr : 0 ≤ r) :
    lam * ⟪a,value vmin vplus (-r) ω⟫_ℝ =
      ⟪motion (r:ℝ) ω.1,lam • a⟫_ℝ-‖lam • a‖^2*(r:ℝ) := by
  rcases hr.eq_or_lt with h | h
  · subst r; simp [value]
  · simp only [value,if_pos (neg_lt_zero.mpr h),Rat.cast_neg,neg_neg,inner_add_right,
      real_inner_smul_right,real_inner_comm (motion _ _) a]
    nlinarith only [congrArg (fun q:ℝ => (r:ℝ)*q) hv]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem backward_eq (a vmin vplus : E) (lam : ℝ)
    (hv : lam*⟪a,vmin⟫_ℝ = ‖lam • a‖^2) (ω : TwoPaths E) :
    emax lam a vmin vplus (Iic 0) ω = blockMax (lam • a) (Ici 0) ω.1 := by
  apply le_antisymm
  · apply iSup_le
    intro r
    have hr0 : r.val ≤ 0 := r.prop
    let t : Ici (0:ℚ) := ⟨-r.val,mem_Ici.mpr (by linarith)⟩
    apply le_iSup_of_le t
    obtain h := backward_obs a vmin vplus lam hv ω t.val t.prop
    simp only [t,neg_neg] at h
    simp only [positiveExp,h]
    exact le_rfl
  · apply iSup_le
    intro t
    have ht0 : 0 ≤ t.val := t.prop
    apply le_iSup_of_le (⟨-t.val,mem_Iic.mpr (by linarith)⟩ : Iic (0:ℚ))
    simp only [positiveExp,backward_obs a vmin vplus lam hv ω t.val t.prop]
    exact le_rfl

/-- The singleton amplitude is `‖λ a‖²`, which is half the variance
per unit time of the projected path. A common two-sided Wiener path is used on each side,
and only the visibly stated drift equations and nonzero speed are required. -/
theorem singleton_record {ι : Type*} [DecidableEq ι] (i : ι) (a : ι → E)
    (lam : ℝ) (vmin vplus : E) (hx : lam • a i ≠ 0)
    (hm : lam*⟪a i,vmin⟫_ℝ = ‖lam • a i‖^2)
    (hp : lam*⟪a i,vplus⟫_ℝ = -‖lam • a i‖^2) :
    blockMoment {i} i a lam vmin vplus = ENNReal.ofReal (‖lam • a i‖^2) := by
  let x := lam • a i
  let t := ‖x‖^2
  let F := blockMax x (Icc 0 1)
  let P := blockMax x (Ici 0)
  let FM := fun ω : BridgeSpace ℝ => positiveExp (motionMax t ω)
  let PM := fun y : ℝ => positiveExp (max y 0)
  let diff := fun p : ℝ≥0∞ × ℝ≥0∞ => p.2-p.1
  have md : Measurable diff := measurable_snd.sub measurable_fst
  have hF : Measurable F := blockMax_measurable _ _
  have hP : Measurable P := blockMax_measurable _ _
  have hFM : Measurable FM :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_motionMax _))
  have hPM : Measurable PM := by dsimp [PM,positiveExp]; fun_prop
  have := isProbabilityMeasure_expMeasure (r:=1) one_pos
  have ht : 0 < t := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [singleton_blockMoment]
  simp_rw [forward_eq _ _ _ _ hp,backward_eq _ _ _ _ hm]
  change (∫⁻ z, diff (Prod.map P F z) ∂((bridgeProb E).prod (bridgeProb E))) = _
  calc
    _ = ∫⁻ w, diff w ∂(((bridgeProb E).map P).prod ((bridgeProb E).map F)) := by
      rw [Measure.map_prod_map _ _ hP hF,lintegral_map md (hP.prodMap hF)]
    _ = ∫⁻ w, diff w ∂(((expMeasure 1).map PM).prod ((bridgeProb ℝ).map FM)) := by
      rw [show (bridgeProb E).map P = _ from backward_law hx,
        show (bridgeProb E).map F = _ from future_law hx]
    _ = ∫⁻ z, diff (Prod.map PM FM z) ∂((expMeasure 1).prod (bridgeProb ℝ)) := by
      rw [Measure.map_prod_map _ _ hPM hFM,lintegral_map md (hPM.prodMap hFM)]
    _ = ∫⁻ z : BridgeSpace ℝ × ℝ, positiveExp (motionMax t z.1)-positiveExp (max z.2 0)
          ∂((bridgeProb ℝ).prod (expMeasure 1)) := by
      rw [← Measure.prod_swap (μ:=bridgeProb ℝ) (ν:=expMeasure 1),
        lintegral_map (f := fun z => diff (Prod.map PM FM z)) (md.comp (hPM.prodMap hFM))
          measurable_swap]
      rfl
    _ = ENNReal.ofReal t := by
      rw [← independent_record_value ht]
      apply lintegral_congr_ae
      have h : ∀ᵐ z : BridgeSpace ℝ × ℝ ∂((bridgeProb ℝ).prod (expMeasure 1)), 0 ≤ z.2 :=
        (Measure.quasiMeasurePreserving_snd (μ:=bridgeProb ℝ) (ν:=expMeasure 1)).ae exp_nonnegative_ae
      filter_upwards [h] with z hz
      rw [max_eq_left hz,ENNReal.ofReal_sub _ (exp_nonneg _)]
      rfl

end HearingTetrahedra.GermFormula.BlockAmplitude
