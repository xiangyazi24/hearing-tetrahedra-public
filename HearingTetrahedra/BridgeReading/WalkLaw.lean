import HearingTetrahedra.BridgeLaw.GridLaw
import HearingTetrahedra.BridgeReading.HalfLine

/-!
# Projections of the grid law

The projections of the bridge on finitely many vectors are read from one Gaussian
walk whose steps are the projected steps.  For a unit vector the projected walk is
the real Gaussian walk.  The probability that the projected bridge stays below a
level on a grid is therefore a killed density divided by the free one.
-/

noncomputable section

open MeasureTheory Module ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeLaw

/-- Taking loops commutes with linear maps. -/
theorem loop_map {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : V →ₗ[ℝ] W) {n : ℕ} (d : Fin n → V)
    (j : Fin n) : loop (fun i => T (d i)) j = T (loop d j) := by
  have h (i : Fin (n + 1)) : Fin.partialSum (fun i => T (d i)) i = T (Fin.partialSum d i) := by
    refine Fin.induction ?_ (fun k hk => ?_) i
    · simp
    · rw [Fin.partialSum_succ, Fin.partialSum_succ, hk, map_add]
  rw [loop, loop, h, h, map_sub, map_smul]

/-- The weight of a walk through the positions `z`, ending at zero. -/
def pathWeight (h : ℝ) {m : ℕ} (z : Fin (m + 1) → ℝ) : ℝ≥0∞ :=
  (∏ i : Fin m, gaussDensity h (z i.succ - z i.castSucc)) * gaussDensity h (z (Fin.last m))

/-- The path weight is measurable. -/
@[fun_prop]
theorem measurable_pathWeight (h : ℝ) (m : ℕ) : Measurable (pathWeight h (m := m)) := by
  unfold pathWeight
  fun_prop

/-- The killed density is the integral of the path weight over the surviving paths. -/
theorem halfLine_eq_lintegral (b h : ℝ) : ∀ (m : ℕ) (x : ℝ),
    halfLine b h m x = ∫⁻ y : Fin m → ℝ, pathWeight h (Fin.cons x y : Fin (m + 1) → ℝ) *
      (Set.univ.pi fun _ : Fin m => Iic b).indicator 1 y := by
  intro m
  induction m with
  | zero =>
      intro x
      rw [volume_pi, Measure.pi_of_empty, lintegral_dirac, halfLine, pathWeight]
      simp
  | succ m ih =>
      intro x
      have hI (k : ℕ) : MeasurableSet (Set.univ.pi fun _ : Fin k => Iic b) :=
        MeasurableSet.univ_pi fun _ => measurableSet_Iic
      have hG : Measurable fun y : Fin (m + 1) → ℝ =>
          pathWeight h (Fin.cons x y : Fin (m + 2) → ℝ) *
            (Set.univ.pi fun _ : Fin (m + 1) => Iic b).indicator 1 y :=
        ((measurable_pathWeight h (m + 1)).comp (measurable_cons (m + 1) x)).mul
          (measurable_one.indicator (hI _))
      rw [halfLine, volume_pi, lintegral_pi_cons _ hG, ← lintegral_indicator measurableSet_Iic]
      refine lintegral_congr fun y => ?_
      have hw (z : Fin m → ℝ) :
          pathWeight h (Fin.cons x (Fin.cons y z : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ) =
            gaussDensity h (y - x) * pathWeight h (Fin.cons y z : Fin (m + 1) → ℝ) := by
        unfold pathWeight
        rw [Fin.prod_univ_succ, ← Fin.succ_last]
        simp [mul_assoc]
      simp_rw [hw]
      have hmy : Measurable fun z : Fin m → ℝ => pathWeight h (Fin.cons y z : Fin (m + 1) → ℝ) *
          (Set.univ.pi fun _ : Fin m => Iic b).indicator 1 z :=
        ((measurable_pathWeight h m).comp (measurable_cons m y)).mul
          (measurable_one.indicator (hI _))
      by_cases hy : y ∈ Iic b
      · rw [indicator_of_mem hy, ih, ← lintegral_const_mul _ hmy, volume_pi]
        refine lintegral_congr fun z => ?_
        have hs : (Set.univ.pi fun _ : Fin (m + 1) => Iic b).indicator
            (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) (Fin.cons y z) = (Set.univ.pi fun _ : Fin m => Iic b).indicator 1 z := by
          have hy' : y ≤ b := hy
          simp only [indicator, mem_univ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
            mem_Iic, hy', true_and, Pi.one_apply]
        rw [hs, mul_assoc]
      · rw [indicator_of_notMem hy]
        refine (lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z => ?_)).symm
        have hs : (Fin.cons y z : Fin (m + 1) → ℝ) ∉
            Set.univ.pi fun _ : Fin (m + 1) => Iic b := fun hz => hy (by simpa using hz 0 trivial)
        rw [indicator_of_notMem hs, mul_zero, Pi.zero_apply]

/-- The cyclic product over a based loop is its path weight. -/
theorem prod_based_eq (h : ℝ) {m : ℕ} (y : Fin m → ℝ) :
    ∏ i, gaussDensity h (based y (finRotate (m + 1) i) - based y i) = pathWeight h (based y) := by
  rw [Fin.prod_univ_castSucc, pathWeight]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  · rw [finRotate_last, based, Fin.cons_zero, zero_sub, gaussDensity_neg]

/-- The probability that a real Gaussian loop stays below a nonnegative level. -/
theorem measure_loop_le {b h : ℝ} (hb : 0 ≤ b) (hh : 0 < h) (m : ℕ) :
    Measure.pi (fun _ : Fin (m + 1) => gaussMeasure ℝ h) {d | ∀ j, loop d j ≤ b} =
      ENNReal.ofReal ((4 * Real.pi * ((m + 1 : ℕ) * h)) ^ ((1 : ℝ) / 2)) * halfLine b h m 0 := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).withDensity (gaussDensity h)) :=
    isProbabilityMeasure_gaussMeasure hh
  let R : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ => Iic b
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have hF : Measurable (R.indicator (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞)) := measurable_one.indicator hR
  have hS : {d : Fin (m + 1) → ℝ | ∀ j, loop d j ≤ b} = loop ⁻¹' R := by
    ext d
    simp only [R, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Iic]
  have hw := lintegral_pi_withDensity (volume : Measure ℝ) (measurable_gaussDensity h)
    (fun _ => ENNReal.ofReal_lt_top) (m + 1) (hF.comp measurable_loop)
  have hl := lintegral_loop hh hF
  rw [finrank_self, Nat.cast_one] at hl
  rw [hS, ← lintegral_indicator_one (measurable_loop hR), halfLine_eq_lintegral]
  refine Eq.trans ?_ (hw.trans (hl.trans ?_))
  · rfl
  · congr 1
    refine lintegral_congr fun y => ?_
    rw [prod_based_eq]
    congr 1
    simp only [R, based, indicator, mem_univ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
      mem_Iic, hb, true_and, Pi.one_apply]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V]

/-- The projection of the heat kernel on a unit vector is the real heat kernel. -/
theorem map_inner_gaussMeasure {s : ℝ} (hs : 0 < s) {a : V} (ha : ‖a‖ = 1) :
    (gaussMeasure V s).map (fun x => ⟪a, x⟫) = gaussMeasure ℝ s := by
  have := isProbabilityMeasure_gaussMeasure (V := V) hs
  have := isProbabilityMeasure_gaussMeasure (V := ℝ) hs
  have hm : Measurable fun x : V => ⟪a, x⟫ := by fun_prop
  have : IsProbabilityMeasure ((gaussMeasure V s).map fun x => ⟪a, x⟫) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun r => ?_)
  rw [charFun_apply, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have h := charFun_gaussMeasure hs (r • a)
  rw [charFun_apply] at h
  rw [charFun_gaussMeasure hs, ← mul_one ‖r‖, ← ha, ← norm_smul, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [real_inner_smul_right, real_inner_comm x a, inner_real, mul_comm r]

/-- The probability that the bridge projected on a unit vector stays below a
nonnegative level at the grid times. -/
theorem measure_bridge_le {a : V} (ha : ‖a‖ = 1) {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    bridgeProb V {ω | ∀ j : Fin (m + 1), ⟪a, bridge ((j : ℝ) / (m + 1 : ℕ)) ω⟫ ≤ b} =
      ENNReal.ofReal ((4 * Real.pi) ^ ((1 : ℝ) / 2)) * halfLine b (1 / (m + 1 : ℕ)) m 0 := by
  have hn : m + 1 ≠ 0 := Nat.succ_ne_zero m
  have hs : (0 : ℝ) < 1 / (m + 1 : ℕ) := by positivity
  have := isProbabilityMeasure_gaussMeasure (V := V) hs
  have := isProbabilityMeasure_gaussMeasure (V := ℝ) hs
  have hm : Measurable fun x : V => ⟪a, x⟫ := by fun_prop
  have hR : MeasurableSet {d : Fin (m + 1) → ℝ | ∀ j, loop d j ≤ b} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le ((measurable_pi_apply j).comp measurable_loop) measurable_const
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin (m + 1) => gaussMeasure V (1 / (m + 1 : ℕ)))
    (f := fun _ x => ⟪a, x⟫) fun _ => hm.aemeasurable
  simp_rw [map_inner_gaussMeasure hs ha] at hpi
  have hmp : Measurable fun (x : Fin (m + 1) → V) i => ⟪a, x i⟫ := by fun_prop
  have h := measure_loop_le hb hs m
  rw [← hpi, Measure.map_apply hmp hR, ← map_gridIncrement one_pos hn,
    Measure.map_apply (measurable_gridIncrement 1 (m + 1)) (hmp hR)] at h
  rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hn), mul_one] at h
  rw [← h]
  congr 1
  ext ω
  refine forall_congr' fun j => ?_
  have hl := loop_map (innerSL ℝ a).toLinearMap (gridIncrement 1 (m + 1) ω) j
  rw [loop_gridIncrement 1 hn, Real.sqrt_one] at hl
  beta_reduce at hl
  rw [one_smul] at hl
  exact Iff.of_eq (congrArg (· ≤ b) hl.symm)

end HearingTetrahedra.BridgeLaw
