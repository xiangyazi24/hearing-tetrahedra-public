import HearingTetrahedra.GermFormula.BlockPlanarCrossing
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# First-visit cells of a planar Brownian crossing

A cell is attributed to the first *integer prefix having a witness*, not the
first rational time of hitting (there need not be such a rational time).
The first cell includes time zero. The two visits use the same sample.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open MeasureTheory Set BridgeLaw InnerProductGeometry
open scoped ENNReal BigOperators InnerProductSpace

theorem crossed_time_mono (D : PlanarBlock) {m n : ℕ} (hmn : m ≤ n)
    (a x : BlockPlane) (w : BridgeSpace BlockPlane) :
    crossed D m a x w → crossed D n a x w := by
  rintro ⟨s, ⟨hs, hm⟩, h⟩
  exact ⟨s, ⟨hs, hm.trans (by exact_mod_cast hmn)⟩, h⟩

/-- The integer cell holding a new pivot visit, with left-boundary repeats
owned by the earlier cell. -/
def firstVisitCell (D : PlanarBlock) (j : ℕ) (x : BlockPlane)
    (w : BridgeSpace BlockPlane) : Prop :=
  crossed D (j+1) D.a x w ∧ (j = 0 ∨ ¬crossed D j D.a x w)

/-- Exact partition before any null-set or continuous-path identification. -/
theorem crossed_iff_unique_cell (D : PlanarBlock) {N : ℕ} (hN : 0 < N)
    (x : BlockPlane) (w : BridgeSpace BlockPlane) :
    crossed D N D.a x w ↔ ∃! j : ℕ, j < N ∧ firstVisitCell D j x w := by
  classical
  constructor
  · intro h
    have ex : ∃ i : ℕ, i < N ∧ crossed D (i+1) D.a x w := by
      refine ⟨N-1, by omega, ?_⟩
      simpa [Nat.sub_add_cancel hN] using h
    let j := Nat.find ex
    have hj : j < N ∧ crossed D (j+1) D.a x w := Nat.find_spec ex
    have first : ∀ i, i < j → ¬(i < N ∧ crossed D (i+1) D.a x w) :=
      fun i hi => Nat.find_min ex hi
    have hj0 : j = 0 ∨ ¬crossed D j D.a x w := by
      by_cases hz : j = 0
      · exact Or.inl hz
      · right
        intro hjc
        have hpred : j-1+1 = j := by omega
        exact first (j-1) (by omega) ⟨by omega, by simpa only [hpred] using hjc⟩
    refine ⟨j, ⟨hj.1,hj.2,hj0⟩, ?_⟩
    rintro i ⟨hi, hui, hno⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact first i hlt ⟨hi,hui⟩
    · rcases hno with hz | hmiss
      · omega
      · exact hmiss (crossed_time_mono D (by omega : j+1 ≤ i) D.a x w hj.2)
  · rintro ⟨j, ⟨hj,h,_⟩, _⟩
    exact crossed_time_mono D (by omega : j+1 ≤ N) D.a x w h

open scoped Classical in
/-- Crossing integrand with the physical cutoff and both labels. -/
def cellWeight (D : PlanarBlock) (U : OpticalWindows D) (N j : ℕ)
    (w : BridgeSpace BlockPlane) (x : BlockPlane) : ℝ≥0∞ :=
  if crossingCut D U N x (x-forwardMotion D N w) ∧
      firstVisitCell D j x w ∧ crossed D N D.b x w then
    ENNReal.ofReal (Real.exp (D.lam * ⟪D.a+D.b,x⟫_ℝ)) else 0

private theorem measurableSet_crossing {Ω : Type*} [MeasurableSpace Ω]
    (D : PlanarBlock) (N : ℕ) (a : BlockPlane) {x : Ω → BlockPlane}
    {w : Ω → BridgeSpace BlockPlane} (hx : Measurable x) (hw : Measurable w) :
    MeasurableSet {z | crossed D N a (x z) (w z)} := by
  have h : {z | crossed D N a (x z) (w z)} = ⋃ s : ℚ, ⋃ _ : s ∈ Icc 0 (N:ℚ),
      {z | ⟪a,x z⟫_ℝ ≤ ⟪a,forwardMotion D (s:ℝ) (w z)⟫_ℝ} := by
    ext z
    simp [crossed]
  rw [h]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => measurableSet_le ?_ ?_
  · fun_prop
  · unfold forwardMotion
    fun_prop

private theorem measurableSet_firstVisit {Ω : Type*} [MeasurableSpace Ω]
    (D : PlanarBlock) (j : ℕ) {x : Ω → BlockPlane}
    {w : Ω → BridgeSpace BlockPlane} (hx : Measurable x) (hw : Measurable w) :
    MeasurableSet {z | firstVisitCell D j (x z) (w z)} := by
  by_cases hj : j = 0
  · simpa [firstVisitCell,hj] using measurableSet_crossing D 1 D.a hx hw
  · simpa only [firstVisitCell,hj,false_or,Set.ofPred_and,← Set.compl_ofPred] using
      (measurableSet_crossing D (j+1) D.a hx hw).inter
        (measurableSet_crossing D j D.a hx hw).compl

private theorem measurableSet_cut {Ω : Type*} [MeasurableSpace Ω]
    (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ)
    {x y : Ω → BlockPlane} (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {z | crossingCut D U N (x z) (y z)} := by
  simp only [crossingCut,Set.ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals apply measurableSet_lt <;> (try unfold InnerProductGeometry.angle) <;> fun_prop

theorem measurable_cellWeight (D : PlanarBlock) (U : OpticalWindows D) (N j : ℕ) :
    Measurable (Function.uncurry (cellWeight D U N j)) := by
  classical
  unfold Function.uncurry cellWeight
  apply Measurable.ite
  · simp only [Set.ofPred_and]
    apply MeasurableSet.inter
    · apply measurableSet_cut D U N measurable_snd
      unfold forwardMotion
      fun_prop
    · exact (measurableSet_firstVisit D j measurable_snd measurable_fst).inter
        (measurableSet_crossing D N D.b measurable_snd measurable_fst)
  · fun_prop
  · fun_prop

private theorem lintegral_lintegral_finsetSum {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν] (s : Finset ℕ)
    (f : ℕ → α → β → ℝ≥0∞) (hf : ∀ j, Measurable (Function.uncurry (f j))) :
    (∫⁻ w, ∫⁻ x, ∑ j ∈ s, f j w x ∂ν ∂μ) = ∑ j ∈ s, ∫⁻ w, ∫⁻ x, f j w x ∂ν ∂μ := by
  have inner (w : α) : (∫⁻ x, ∑ j ∈ s, f j w x ∂ν) = ∑ j ∈ s, ∫⁻ x, f j w x ∂ν :=
    lintegral_finsetSum _ fun j _ => (hf j).comp (measurable_const.prodMk measurable_id)
  simp_rw [inner]
  exact lintegral_finsetSum _ fun j _ => (hf j).lintegral_prod_right'

theorem crossingMass_eq_cell_sum (D : PlanarBlock) (U : OpticalWindows D)
    {N : ℕ} (hN : 0 < N) :
    crossingMass D U N = ENNReal.ofReal (D.lam^2 * D.area) *
      ∑ j ∈ Finset.range N, ∫⁻ w, ∫⁻ x, cellWeight D U N j w x ∂volume
        ∂(bridgeProb BlockPlane) := by
  classical
  unfold crossingMass
  congr 1
  have eqsum (w : BridgeSpace BlockPlane) (x : BlockPlane) :
      (if crossingCut D U N x (x-forwardMotion D N w) ∧
        crossed D N D.a x w ∧ crossed D N D.b x w then
        ENNReal.ofReal (Real.exp (D.lam * ⟪D.a+D.b,x⟫_ℝ)) else 0) =
      ∑ j ∈ Finset.range N, cellWeight D U N j w x := by
    by_cases hc : crossingCut D U N x (x-forwardMotion D N w)
    · by_cases hb : crossed D N D.b x w
      · by_cases ha : crossed D N D.a x w
        · rcases (crossed_iff_unique_cell D hN x w).mp ha with ⟨i, ⟨hi, hv⟩, huniq⟩
          rw [Finset.sum_eq_single i]
          · simp [cellWeight,hc,hb,ha,hv]
          · intro j hj hne
            have hn : ¬ firstVisitCell D j x w :=
              fun h => hne (huniq j ⟨Finset.mem_range.mp hj,h⟩)
            simp [cellWeight,hn]
          · simp [Finset.mem_range.mpr hi]
        · rw [if_neg (by tauto)]
          symm
          apply Finset.sum_eq_zero
          intro j hj
          have hn : ¬ firstVisitCell D j x w := fun h =>
            ha (crossed_time_mono D (Finset.mem_range.mp hj) D.a x w h.1)
          simp [cellWeight,hn]
      · simp [cellWeight,hb]
    · simp [cellWeight,hc]
  exact (lintegral_congr fun w => lintegral_congr fun x => eqsum w x).trans
    (lintegral_lintegral_finsetSum _ _ _ _ (measurable_cellWeight D U N))

/-- Every finite crossing mass is finite simply because the *first*
threshold is confined to a bounded ball. No independence or moment
estimate for the second label is necessary here. -/
theorem crossingMass_ne_top (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ) :
    crossingMass D U N ≠ ⊤ := by
  classical
  let R : ℝ := 3 * ‖D.q‖ * N / 4
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (D.lam * (‖D.a+D.b‖ * R)))
  let B := Metric.ball (0 : BlockPlane) R
  have hlim : C * volume B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  have major (w : BridgeSpace BlockPlane) :
      (∫⁻ x : BlockPlane, (if crossingCut D U N x (x-forwardMotion D N w) ∧
        crossed D N D.a x w ∧ crossed D N D.b x w then
        ENNReal.ofReal (Real.exp (D.lam * ⟪D.a+D.b,x⟫_ℝ)) else 0) ∂volume) ≤ C * volume B := by
    refine le_trans (lintegral_mono (g := B.indicator (fun _ => C)) fun x => ?_)
      (lintegral_indicator_const_le B C)
    split_ifs with h
    · have hx : ‖x‖ < R := h.1.2.1
      have hxB : x ∈ B := by simpa [B,Metric.mem_ball,dist_zero_right] using hx
      rw [Set.indicator_of_mem hxB]
      apply ENNReal.ofReal_le_ofReal
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)))
        D.lam_pos.le)
    · exact zero_le
  exact ne_of_lt ((lintegral_mono major).trans_lt (by simpa [lintegral_const] using hlim))

end HearingTetrahedra.GermFormula.BlockAmplitude
