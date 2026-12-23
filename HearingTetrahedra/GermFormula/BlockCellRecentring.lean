import HearingTetrahedra.GermFormula.BlockCutMotion
import HearingTetrahedra.GermFormula.BlockPlanarCells
import Mathlib.MeasureTheory.Group.Measure

/-!
# Recentring every individual first-visit cell

This is an exact identity before limits, including the cell containing
time zero. Both cutoff endpoints and both visits are functions of the
same tilted path. Translation preserves threshold volume.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory Set Real BridgeLaw InnerProductGeometry
open scoped ENNReal InnerProductSpace

def endpointTime (j N : ℕ) : CutTimes j :=
  ⟨(N:ℚ)-j,by change -(j:ℚ) ≤ N-j; linarith [show 0 ≤ (N:ℚ) by positivity]⟩

def cutVisit {j : ℕ} (T : ℚ) (a u : BlockPlane) (p : CutTimes j → BlockPlane) : Prop :=
  ∃ s : CutTimes j, s.val ≤ T ∧ ⟪a,u⟫_ℝ ≤ ⟪a,p s⟫_ℝ

def cutWeight (D : PlanarBlock) (U : OpticalWindows D) (N j : ℕ)
    (p : CutTimes j → BlockPlane) (u : BlockPlane) : ℝ≥0∞ := by
  classical
  exact if crossingCut D U N (u - p (endpointTime j 0)) (u - p (endpointTime j N)) ∧
      (cutVisit 1 D.a u p ∧ (j=0 ∨ ¬cutVisit 0 D.a u p)) ∧
      cutVisit ((N:ℚ)-j) D.b u p then
    positiveExp (D.lam*⟪D.a+D.b,u⟫_ℝ) else 0

private theorem cut_endpoint (D : PlanarBlock) (j N : ℕ) (w : BridgeSpace BlockPlane) :
    cutMotion D j w (endpointTime j N) = forwardMotion D N w - forwardMotion D j w := by
  unfold cutMotion endpointTime
  push_cast
  abel_nf

theorem cutVisit_iff_crossed (D : PlanarBlock) (j t : ℕ)
    (w : BridgeSpace BlockPlane) (a u : BlockPlane) :
    cutVisit ((t:ℚ)-j) a u (cutMotion D j w) ↔
    crossed D t a (u+forwardMotion D j w) w := by
  constructor
  · rintro ⟨s,hs,h⟩
    have hs0 : -(j:ℚ) ≤ s.val := mem_Ici.mp s.prop
    refine ⟨(j:ℚ)+s.val, ⟨by linarith, by linarith⟩,?_⟩
    rw [Rat.cast_add,Rat.cast_natCast,inner_add_right]
    change _ ≤ ⟪a,forwardMotion D ((j:ℝ)+(s.val:ℝ)) w-forwardMotion D j w⟫_ℝ at h
    rw [inner_sub_right] at h
    linarith
  · rintro ⟨s,⟨hs,ht⟩,h⟩
    let r : CutTimes j := ⟨s-j,by change -(j:ℚ) ≤ s-j; linarith⟩
    refine ⟨r,by dsimp [r]; linarith,?_⟩
    rw [inner_add_right] at h
    have ht' : (j:ℝ)+(r.val:ℝ) = (s:ℝ) := by dsimp [r]; push_cast; ring
    change _ ≤ ⟪a, forwardMotion D ((j:ℝ)+(r.val:ℝ)) w-forwardMotion D j w⟫_ℝ
    rw [ht',inner_sub_right]
    linarith

private theorem measurableSet_crossing_pair {Ω : Type*} [MeasurableSpace Ω]
    (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ)
    {x y : Ω → BlockPlane} (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {z | crossingCut D U N (x z) (y z)} := by
  simp only [crossingCut,Set.ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals apply measurableSet_lt <;> (try unfold InnerProductGeometry.angle) <;> fun_prop

theorem measurable_cutWeight (D : PlanarBlock) (U : OpticalWindows D) (N j : ℕ) :
    Measurable (Function.uncurry (cutWeight D U N j)) := by
  classical
  have measVisit (t : ℚ) (a : BlockPlane) :
      MeasurableSet {z : (CutTimes j → BlockPlane) × BlockPlane | cutVisit t a z.2 z.1} := by
    have e : {z : (CutTimes j → BlockPlane) × BlockPlane | cutVisit t a z.2 z.1} =
        ⋃ s : CutTimes j, ⋃ _ : s.val ≤ t, {z : (CutTimes j → BlockPlane) × BlockPlane | ⟪a,z.2⟫_ℝ ≤ ⟪a,z.1 s⟫_ℝ} := by
      ext z; simp [cutVisit]
    rw [e]
    refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => measurableSet_le ?_ ?_
    · fun_prop
    · exact (continuous_const.inner continuous_id).measurable.comp
        ((measurable_pi_apply s).comp measurable_fst)
  have mc : MeasurableSet {z : (CutTimes j → BlockPlane) × BlockPlane | crossingCut D U N
      (z.2 - z.1 (endpointTime j 0)) (z.2-z.1 (endpointTime j N))} := by
    have m (k : ℕ) : Measurable (fun z : (CutTimes j → BlockPlane) × BlockPlane =>
        z.2 - z.1 (endpointTime j k)) :=
      measurable_snd.sub ((measurable_pi_apply _).comp measurable_fst)
    exact measurableSet_crossing_pair D U N (m 0) (m N)
  unfold Function.uncurry cutWeight
  apply Measurable.ite
  · simp only [Set.ofPred_and,Set.ofPred_or]
    exact mc.inter (((measVisit 1 D.a).inter
      ((MeasurableSet.const _).union (measVisit 0 D.a).compl)).inter (measVisit _ D.b))
  · unfold positiveExp
    fun_prop
  · exact measurable_const

private theorem translated_weight (D : PlanarBlock) (U : OpticalWindows D) (N j : ℕ)
    (w : BridgeSpace BlockPlane) (u : BlockPlane) :
    cellWeight D U N j w (u+forwardMotion D j w) =
      positiveExp (D.lam*⟪D.a+D.b,forwardMotion D j w⟫_ℝ) *
        cutWeight D U N j (cutMotion D j w) u := by
  classical
  have c (t : ℕ) (a : BlockPlane) := (cutVisit_iff_crossed D j t w a u).symm
  have hp : ((j+1:ℕ):ℚ)-j=1 := by push_cast; ring
  unfold cellWeight cutWeight firstVisitCell
  rw [c (j+1) D.a,c j D.a,c N D.b,hp,sub_self,cut_endpoint,cut_endpoint]
  simp only [Nat.cast_zero,forwardMotion,motion_zero,zero_smul,sub_zero]
  rw [show u-(motion (N:ℝ) w-(N:ℝ) • D.h-(motion (j:ℝ) w-(j:ℝ) • D.h)) =
      u+(motion (j:ℝ) w-(j:ℝ) • D.h)-(motion (N:ℝ) w-(N:ℝ) • D.h) by abel]
  rw [mul_ite,mul_zero]
  unfold positiveExp
  simp only [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,inner_add_right,mul_add]
  try simp only [zero_sub,sub_neg_eq_add]
  refine if_congr Iff.rfl ?_ rfl
  rw [add_comm]

theorem measurable_cutMotion (D : PlanarBlock) (j : ℕ) : Measurable (cutMotion D j) := by
  apply measurable_pi_iff.mpr
  intro s
  unfold cutMotion forwardMotion
  fun_prop

theorem measurable_cutSample (D : PlanarBlock) (j : ℕ) : Measurable (cutSample D j) :=
  measurable_pi_iff.mpr fun _s => measurable_value _ _ _

/-- Exact integral identity for each individual cell. Both labels use
the same product-space sample after tilting at j. -/
theorem cell_integral_eq_cut (D : PlanarBlock) (U : OpticalWindows D) (N j : ℕ) :
    (∫⁻ w, ∫⁻ x : BlockPlane, cellWeight D U N j w x ∂volume ∂bridgeProb BlockPlane) =
      ∫⁻ w, ∫⁻ u : BlockPlane, cutWeight D U N j (cutSample D j w) u ∂volume
        ∂twoPathLaw BlockPlane := by
  let K := fun p : CutTimes j → BlockPlane => ∫⁻ u, cutWeight D U N j p u
  have mK : Measurable K := (measurable_cutWeight D U N j).lintegral_prod_right'
  let b := timeBasis BlockPlane
  let g := cutVector D j
  have hI : ∀ᵐ w ∂bridgeProb BlockPlane, (∫⁻ x : BlockPlane, cellWeight D U N j w x) =
      tiltWeight b g w*K (cutMotion D j w) := by
    filter_upwards [tiltWeight_eq_endpoint D j] with w hw
    have mW : Measurable (cellWeight D U N j w) :=
      (measurable_cellWeight D U N j).of_uncurry_left
    have mU : Measurable (cutWeight D U N j (cutMotion D j w)) :=
      (measurable_cutWeight D U N j).of_uncurry_left
    calc
      _ = ∫⁻ u : BlockPlane, cellWeight D U N j w (u+forwardMotion D j w) := by
        exact ((measurePreserving_add_right (volume : Measure BlockPlane)
          (forwardMotion D j w)).lintegral_comp mW).symm
      _ = _ := by
        simp_rw [translated_weight]
        rw [lintegral_const_mul _ mU,hw]
  rw [lintegral_congr_ae hI]
  change (∫⁻ w, tiltWeight b g w*(K ∘ cutMotion D j) w ∂bridgeProb BlockPlane) = _
  refine (lintegral_withDensity_eq_lintegral_mul _ (measurable_tiltWeight _ _)
    (mK.comp (measurable_cutMotion D j))).symm.trans ?_
  change (∫⁻ w, K (cutMotion D j w) ∂tiltedNoiseLaw b g) = _
  rw [← lintegral_map mK (measurable_cutMotion D j),map_cutMotion,
    lintegral_map mK (measurable_cutSample D j)]
end HearingTetrahedra.GermFormula.BlockAmplitude
