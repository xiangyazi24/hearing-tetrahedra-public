import HearingTetrahedra.LowContactFormula.PairFormula
import HearingTetrahedra.LowContactFormula.TripleInterlaced

/-!
# The coefficient formula with three contacts

The coefficients of the bridge moments of a tetrahedron whose largest cumulative ball has a retained
triangle with one merged pair are the Gaussian moments of the explicit profile of the branch.
-/

noncomputable section

open Filter Finset MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open HearingTetrahedra.HeatPairs (wedgeDenominator wedgeKernel)
open TetraGram CumulativeOrders ContactTypes LowContact LowContactGerm BridgeLaw BridgeGerm
  GermFormula.BlockAmplitude InsertionGerm InnerProductGeometry HeatPairs

/-! ### The profile of the branch -/

/-- The profile of the branch is analytic at the origin. -/
theorem analyticAt_branchGerm {K : TripleKey} (H : K.Admissible) :
    AnalyticAt ℝ (branchGerm K) 0 := by
  have hω (ν : ℝ) (y : ℝ) : AnalyticAt ℝ (wedgeDenominator ν) y := by
    have h : ContDiff ℝ ω (wedgeDenominator ν) :=
      (Real.contDiff_cos.comp (contDiff_const.mul Real.contDiff_arctan)).sub contDiff_const
    exact h.contDiffAt.analyticAt
  have hne (y : ℝ) (hy : |y| < wedgePole K.nu) : wedgeDenominator K.nu y ≠ 0 :=
    (denominator_pos_of_abs_lt H.one_lt H.lt_two hy).ne'
  have hU (y : ℝ) (hy : |y| < wedgePole K.nu) : AnalyticAt ℝ (wedgeKernel K.nu) y :=
    analyticAt_const.div (hω K.nu y) (hne y hy)
  have hB : |K.offset| < wedgePole K.nu := by
    rw [abs_of_nonneg H.offset_nonneg]
    exact H.offset_lt
  have h1 : AnalyticAt ℝ (fun w => wedgeKernel K.nu (K.offset + K.scale * w)) 0 := by
    refine AnalyticAt.fun_comp (g := wedgeKernel K.nu) ?_
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
    simp only [mul_zero, add_zero]
    exact hU _ hB
  have h2 : AnalyticAt ℝ (fun w => wedgeKernel K.nu (K.offset - K.scale * w)) 0 := by
    refine AnalyticAt.fun_comp (g := wedgeKernel K.nu) ?_
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    simp only [mul_zero, sub_zero]
    exact hU _ hB
  exact analyticAt_const.sub ((h1.add h2).div_const (c := 2))

/-- The profile of the branch is measurable. -/
theorem measurable_branchGerm (K : TripleKey) : Measurable (branchGerm K) := by
  have h := measurable_wedgeKernel K.nu
  unfold branchGerm
  exact measurable_const.sub (((h.comp (by fun_prop)).add (h.comp (by fun_prop))).div_const 2)

/-! ### The steps of a labelled tetrahedron -/

/-- The two numbers of the profile in terms of inner products. -/
theorem tripleKey_squares {v : Face → Point} (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face) :
    (tripleKey v σ).offset * √(gramMinor (steps v (σ 0)) (steps v (σ 1))) *
        gramMinor (steps v (σ 2)) (steps v (σ 3)) =
      |⟪steps v (σ 2), steps v (σ 3)⟫ * crossMinor (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2))
        (steps v (σ 3))| ∧
    (tripleKey v σ).scale ^ 2 * (gramMinor (steps v (σ 0)) (steps v (σ 1)) *
        gramMinor (steps v (σ 2)) (steps v (σ 3)) ^ 2) =
      ‖steps v (σ 2)‖ ^ 2 * ‖steps v (σ 3)‖ ^ 2 * (gramMinor (steps v (σ 0)) (steps v (σ 1)) *
        gramMinor (steps v (σ 2)) (steps v (σ 3)) - crossMinor (steps v (σ 0)) (steps v (σ 1))
          (steps v (σ 2)) (steps v (σ 3)) ^ 2) := by
  have hG : 0 < gramMinor (steps v (σ 0)) (steps v (σ 1)) :=
    minor_pos hv (σ.injective.ne (by decide))
  have hM : 0 < gramMinor (steps v (σ 2)) (steps v (σ 3)) :=
    minor_pos hv (σ.injective.ne (by decide))
  have m := steps_angle_mem hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))
  have hs := Real.sin_pos_of_pos_of_lt_pi m.1 m.2
  have hle := skewCosSq_le_one (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))
  have e₁ := sin_angle_mul_norm_mul_norm (steps v (σ 2)) (steps v (σ 3))
  have e₂ := cos_angle_mul_norm_mul_norm (steps v (σ 2)) (steps v (σ 3))
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← pow_two] at e₁
  have hskew : skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3)) =
      crossMinor (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3)) ^ 2 /
        (gramMinor (steps v (σ 0)) (steps v (σ 1)) *
          gramMinor (steps v (σ 2)) (steps v (σ 3))) := rfl
  have e₁' : Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) *
      (‖steps v (σ 2)‖ * ‖steps v (σ 3)‖) = √(gramMinor (steps v (σ 2)) (steps v (σ 3))) := e₁
  have ho : (tripleKey v σ).offset =
      √(skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))) *
        |Real.cos (angle (steps v (σ 2)) (steps v (σ 3)))| /
          Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) := rfl
  have hc : (tripleKey v σ).scale =
      √(1 - skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))) /
        Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) := rfl
  have hsG := Real.sqrt_pos.mpr hG
  have hsM := Real.sqrt_pos.mpr hM
  have qG := Real.sq_sqrt hG.le
  have qM := Real.sq_sqrt hM.le
  have hn : 0 < ‖steps v (σ 2)‖ * ‖steps v (σ 3)‖ := by
    refine (by positivity : 0 ≤ ‖steps v (σ 2)‖ * ‖steps v (σ 3)‖).lt_of_ne fun h => ?_
    rw [← h, mul_zero] at e₁'
    exact hsM.ne e₁'
  constructor
  · have hroot : √(skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))) =
        |crossMinor (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))| /
          (√(gramMinor (steps v (σ 0)) (steps v (σ 1))) *
            √(gramMinor (steps v (σ 2)) (steps v (σ 3)))) := by
      rw [hskew, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_mul hG.le]
    rw [ho, hroot, ← e₂, abs_mul, abs_mul, abs_of_pos hn]
    generalize gramMinor (steps v (σ 0)) (steps v (σ 1)) = G at *
    generalize gramMinor (steps v (σ 2)) (steps v (σ 3)) = M at *
    generalize Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) = S at *
    generalize ‖steps v (σ 2)‖ * ‖steps v (σ 3)‖ = n at *
    have h3 : M = √M * (S * n) := by rw [e₁', ← pow_two, qM]
    nth_rewrite 2 [h3]
    field_simp
  · have h3 : gramMinor (steps v (σ 2)) (steps v (σ 3)) =
        Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) ^ 2 *
          (‖steps v (σ 2)‖ ^ 2 * ‖steps v (σ 3)‖ ^ 2) := by
      rw [← qM, ← e₁']
      ring
    rw [hc, div_pow, Real.sq_sqrt (sub_nonneg.mpr hle), hskew]
    have h4 : ‖steps v (σ 2)‖ ^ 2 * ‖steps v (σ 3)‖ ^ 2 =
        gramMinor (steps v (σ 2)) (steps v (σ 3)) /
          Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) ^ 2 := by
      rw [eq_div_iff (by positivity), mul_comm, ← h3]
    rw [h4]
    field_simp

/-- The steps of a labelling with a retained triangle. -/
theorem tripleSteps_of_chart {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (P : TripleChart v σ) : TripleSteps fun i => steps v (σ i) where
  sum := relabel_balance v σ
  merged := P.merged
  retained := P.retained
  before := P.before
  after := P.after
  merged_minor := minor_pos hv (σ.injective.ne (by decide))
  retained_minor := minor_pos hv (σ.injective.ne (by decide))
  strict := by
    rw [← (tripleKey_squares hv σ).1]
    exact mul_lt_mul_of_pos_right P.strict (minor_pos hv (σ.injective.ne (by decide)))

/-- Common dilations of the steps. -/
theorem TripleSteps.smul {a b : Fin 4 → Point} (P : TripleSteps b) {s : ℝ} (hs : 0 < s)
    (h : ∀ i, a i = s • b i) : TripleSteps a := by
  have hin (x y : Point) : ⟪s • x, s • y⟫ = s ^ 2 * ⟪x, y⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [h]
  · rw [← smul_add, ← smul_add, ← smul_add, P.sum, smul_zero]
  · rw [hin]
    exact mul_pos (by positivity) P.merged
  · rw [hin]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) P.retained
  · rw [← smul_add, hin]
    exact mul_nonneg (by positivity) P.before
  · rw [← smul_add, hin]
    exact mul_nonneg (by positivity) P.after
  · rw [gramMinor_smul]
    exact mul_pos (by positivity) P.merged_minor
  · rw [gramMinor_smul]
    exact mul_pos (by positivity) P.retained_minor
  · rw [hin, hin, gramMinor_smul, crossMinor_smul,
      show s ^ 2 * ⟪b 2, b 3⟫ * (s ^ 4 * crossMinor (b 0) (b 1) (b 2) (b 3)) =
        s ^ 6 * (⟪b 2, b 3⟫ * crossMinor (b 0) (b 1) (b 2) (b 3)) by ring,
      show s ^ 2 * ⟪b 0, b 1⟫ * (s ^ 4 * gramMinor (b 2) (b 3)) =
        s ^ 6 * (⟪b 0, b 1⟫ * gramMinor (b 2) (b 3)) by ring, abs_mul,
      abs_of_pos (by positivity : 0 < s ^ 6)]
    exact mul_lt_mul_of_pos_left P.strict (by positivity)

/-! ### The separating orders -/

/-- If the triangle is not right-angled at the merged side, the separating orders have a smaller
radius. -/
theorem interlaced_row_lt {v : Face → Point} (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face}
    (P : TripleSteps fun i => steps v (σ i))
    (h₁ : ⟪steps v (σ 2), steps v (σ 2) + steps v (σ 3)⟫ ≠ 0)
    (h₂ : ⟪steps v (σ 3), steps v (σ 2) + steps v (σ 3)⟫ ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hRs : R ^ 2 = ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 *
      (‖steps v (σ 2)‖ ^ 2 * ‖steps v (σ 3)‖ ^ 2) /
        (4 * gramMinor (steps v (σ 2)) (steps v (σ 3)))) :
    ∃ g : Row (cumulativeOrdersOfSteps (steps v ∘ (pairSwap.trans σ)) 2), g.radius < R := by
  let g := fun k =>
    Classical.choice (row_exists (cumulativeOrdersOfSteps (steps v ∘ (pairSwap.trans σ)) k))
  refine ⟨g 2, ?_⟩
  let x : Fin 4 → Point := fun i => steps v (σ i)
  have hx : x 0 + x 1 + x 2 + x 3 = 0 := relabel_balance v σ
  have h01 : x 0 + x 1 = -(x 2 + x 3) := by
    rw [eq_neg_iff_add_eq_zero, ← hx]
    abel
  have c₁ : 0 < ⟪x 2, x 2 + x 3⟫ := lt_of_le_of_ne P.before (Ne.symm h₁)
  have c₂ : 0 < ⟪x 3, x 2 + x 3⟫ := lt_of_le_of_ne P.after (Ne.symm h₂)
  have hZY : x 2 + x 3 - -x 0 = -x 1 := by
    rw [sub_neg_eq_add, eq_neg_iff_add_eq_zero, ← hx]
    abel
  have hI : AffineIndependent ℝ (![0, x 2, x 2 + x 3, -x 0] : Face → Point) := by
    have h := areaChart_independent v hv (pairSwap.trans σ)
    have e0 : pairSwap 0 = 2 := by decide
    have e1 : pairSwap 1 = 3 := by decide
    have e2 : pairSwap 2 = 0 := by decide
    simp only [supportChart, Equiv.trans_apply, e0, e1, e2] at h
    exact h
  have hmin (k : Fin 3) : MinimumRadius (cumulativeOrders (x 2 + x 3) (x 2) (-x 0) k)
      (g k).radius := by
    have e0 : pairSwap 0 = 2 := by decide
    have e1 : pairSwap 1 = 3 := by decide
    have e2 : pairSwap 2 = 0 := by decide
    have h := (g k).minimum
    have e3 : cumulativeOrdersOfSteps (steps v ∘ (pairSwap.trans σ)) k =
        cumulativeOrders (x 2 + x 3) (x 2) (-x 0) k := by
      simp only [cumulativeOrdersOfSteps, Function.comp_apply, Equiv.trans_apply, e0, e1, e2]
      rfl
    generalize (g k).radius = r at h ⊢
    rwa [e3] at h
  rcases P.retained.eq_or_lt with hz | hz
  · -- a right angle opposite to the merged side
    have hz' : ⟪x 2, x 3⟫ = 0 := hz
    have h3 := diameter_gap_physical PlanarComparison.diameter_comparison hI
      ((midpoint_inner_le_iff (x 2) (x 2 + x 3)).mpr (by rw [add_sub_cancel_left, hz']))
      ((midpoint_inner_le_iff (-x 0) (x 2 + x 3)).mpr (by
        rw [hZY, inner_neg_neg]
        exact P.merged.le)) (hmin 2)
    refine h3.trans_le (le_of_eq ?_)
    refine (sq_eq_sq₀ (by positivity) hR).mp ?_
    have h4 : gramMinor (x 2) (x 3) = ‖x 2‖ ^ 2 * ‖x 3‖ ^ 2 := by
      rw [gramMinor, hz']
      ring
    have h5 := P.retained_minor
    have h6 : 0 < ‖x 2‖ ^ 2 * ‖x 3‖ ^ 2 := by rw [← h4]; exact h5
    rw [hRs]
    change _ = ‖x 0 + x 1‖ ^ 2 * (‖x 2‖ ^ 2 * ‖x 3‖ ^ 2) / (4 * gramMinor (x 2) (x 3))
    rw [h4, h01, norm_neg, mul_div_mul_right _ _ h6.ne', div_pow]
    norm_num
  · -- an acute triangle
    have hz' : ⟪x 2, x 3⟫ < 0 := hz
    have d₁ : x 2 + x 3 - 0 - (x 2 + x 3) = 0 := by abel
    have u₁ : (0 : Point) - (x 2 + x 3) = x 0 + x 1 := by rw [h01, zero_sub]
    have u₂ : x 2 - (x 2 + x 3) = -lastStep x true := by
      change _ = -x 3
      abel
    let p : Fin 3 → Point := ![0, x 2, x 2 + x 3]
    have T : TriangleData p 2 0 1 := by
      have k₁ : p 0 - p 2 = x 0 + x 1 := u₁
      have k₂ : p 1 - p 2 = -lastStep x true := u₂
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, fun l => ?_⟩ <;> rw [k₁, k₂]
      · exact P.side_minor_pos true
      · exact P.cut_nonneg true
      · exact P.gap_nonneg true
      · exact P.last_nonneg true
      · fin_cases l
        · change 0 ≤ 2 * ⟪_, p 0 - p 2⟫ - ‖p 0 - p 2‖ ^ 2
          rw [k₁, centerOffset_left (P.side_minor_pos true), sub_self]
        · change 0 ≤ 2 * ⟪_, p 1 - p 2⟫ - ‖p 1 - p 2‖ ^ 2
          rw [k₂, centerOffset_right (P.side_minor_pos true), sub_self]
        · change 0 ≤ 2 * ⟪_, p 2 - p 2⟫ - ‖p 2 - p 2‖ ^ 2
          rw [sub_self, inner_zero_right, norm_zero]
          norm_num
    have k₁ : p 0 - p 2 = x 0 + x 1 := u₁
    have k₂ : p 1 - p 2 = -lastStep x true := u₂
    have hcut : ⟪x 0 + x 1, -lastStep x true⟫ = ⟪x 3, x 2 + x 3⟫ := P.inner_cut true
    have hgap : ‖x 0 + x 1‖ ^ 2 - ⟪x 0 + x 1, -lastStep x true⟫ = ⟪x 2, x 2 + x 3⟫ :=
      P.inner_gap true
    have hlast : ‖-lastStep x true‖ ^ 2 - ⟪x 0 + x 1, -lastStep x true⟫ = -⟪x 2, x 3⟫ :=
      P.inner_last true
    have w₂ : 0 < T.ball.weight 2 := T.ball_weight_k.mpr (by rw [k₁, k₂, hcut]; exact c₂)
    have w₀ : 0 < T.ball.weight 0 := T.ball_weight_f.mpr (by rw [k₁, k₂, hgap]; exact c₁)
    have w₁ : 0 < T.ball.weight 1 := T.ball_weight_g.mpr (by
      rw [k₁, k₂, hlast]
      linarith)
    have hw (i : Fin 3) : 0 < T.ball.weight i := by fin_cases i <;> assumption
    have hball : PositiveBall p T.ball.center T.ball.radius :=
      ⟨fun i => T.ball.touches i (hw i), T.ball.weight, hw, T.ball.weight_sum, rfl⟩
    have hcenter : T.ball.center - (x 2 + x 3) = centerOffset (x 0 + x 1) (-lastStep x true) := by
      have h3 := T.center_sub 2
      rw [k₁, k₂, sub_self, sub_zero] at h3
      exact h3
    have hrad : T.ball.radius = ‖centerOffset (x 0 + x 1) (-lastStep x true)‖ := by
      change ‖centerOffset (p 0 - p 2) (p 1 - p 2)‖ = _
      rw [k₁, k₂]
    have hin (y z : Point) (hy : y = x 2 + x 3 + z)
        (hz : 0 < 2 * ⟪centerOffset (x 0 + x 1) (-lastStep x true), z⟫ - ‖z‖ ^ 2) :
        ‖y - T.ball.center‖ ≤ T.ball.radius := by
      have h3 : y - T.ball.center = z - centerOffset (x 0 + x 1) (-lastStep x true) := by
        rw [← hcenter, hy]
        abel
      rw [h3, hrad]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sub_sq_real, real_inner_comm]
      linarith
    have hy₀ : ‖-x 0 - T.ball.center‖ ≤ T.ball.radius := by
      refine hin _ (x 1) ?_ (P.inside_slack false true)
      rw [neg_eq_iff_add_eq_zero, ← hx]
      abel
    have hy₁ : ‖x 2 + x 3 - -x 0 - T.ball.center‖ ≤ T.ball.radius :=
      hin _ (x 0) (by abel) (P.inside_slack true true)
    have h3 := (triangle_pair_gap PlanarComparison.triangle_comparison hI hball hy₀ hy₁
      (fun k => (g k).radius) hmin).2.2
    refine h3.trans_le (le_of_eq ?_)
    refine (sq_eq_sq₀ T.ball.radius_nonneg hR).mp ?_
    rw [hrad, norm_sq_centerOffset (P.side_minor_pos true), hRs, P.side_minor]
    have h4 : x 0 + x 1 - -lastStep x true = -x 2 := by
      change x 0 + x 1 - -x 3 = -x 2
      rw [sub_neg_eq_add, eq_neg_iff_add_eq_zero, ← hx]
      abel
    change ‖x 0 + x 1‖ ^ 2 * ‖-lastStep x true‖ ^ 2 * ‖x 0 + x 1 - -lastStep x true‖ ^ 2 / _ =
      ‖x 0 + x 1‖ ^ 2 * (‖x 2‖ ^ 2 * ‖x 3‖ ^ 2) / _
    rw [h4, norm_neg, norm_neg]
    change ‖x 0 + x 1‖ ^ 2 * ‖x 3‖ ^ 2 * ‖x 2‖ ^ 2 / _ = _
    rw [mul_assoc, mul_comm (‖x 3‖ ^ 2)]

/-- **Coefficient formula with three contacts**, from the two limits of the planar crossing. -/
theorem tripleGermExpansion_of_limits (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) :
    TripleGermExpansion := by
  intro v σ hv _ C
  have hV := volume_pos v hv
  set s := (3 * TetraGram.volume v)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have ha (i : Fin 4) : labelledStep v σ i = s • steps v (σ i) := labelledStep_eq v σ i
  have P₀ := tripleSteps_of_chart hv C
  have P : TripleSteps (labelledStep v σ) := P₀.smul hs0 ha
  have H := tripleKey_admissible hv C
  have hRm : Rigidity.cumulativeRadius v = s * rawMaximum v := by
    have h2 : Rigidity.cumulativeRadius v = rawMaximum v / (3 * TetraGram.volume v) := rfl
    rw [h2, hs, div_eq_mul_inv, mul_comm]
  have hM := P₀.retained_minor
  have m := steps_angle_mem hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))
  have hsin := Real.sin_pos_of_pos_of_lt_pi m.1 m.2
  have e₁ := sin_angle_mul_norm_mul_norm (steps v (σ 2)) (steps v (σ 3))
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← pow_two] at e₁
  have hMs : gramMinor (steps v (σ 2)) (steps v (σ 3)) =
      Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) ^ 2 *
        (‖steps v (σ 2)‖ ^ 2 * ‖steps v (σ 3)‖ ^ 2) := by
    rw [← Real.sq_sqrt hM.le, show √(gramMinor (steps v (σ 2)) (steps v (σ 3))) =
      Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) * (‖steps v (σ 2)‖ * ‖steps v (σ 3)‖) from
        e₁.symm]
    ring
  have hA : 0 < ‖steps v (σ 0) + steps v (σ 1)‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    have h1 := P₀.merged
    rw [eq_neg_of_add_eq_zero_right h, inner_neg_right] at h1
    linarith [real_inner_self_nonneg (F := Point) (x := steps v (σ 0))]
  have hraw : 0 < rawMaximum v := by
    have h1 := C.radius
    by_contra h
    have h2 : 2 * rawMaximum v * Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hsin.le
    linarith
  have hRs₀ : rawMaximum v ^ 2 = ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 *
      (‖steps v (σ 2)‖ ^ 2 * ‖steps v (σ 3)‖ ^ 2) /
        (4 * gramMinor (steps v (σ 2)) (steps v (σ 3))) := by
    rw [C.radius, hMs]
    have h2 : ‖steps v (σ 2)‖ ≠ 0 := norm_ne_zero_iff.mpr (steps_ne_zero hv _)
    have h3 : ‖steps v (σ 3)‖ ≠ 0 := norm_ne_zero_iff.mpr (steps_ne_zero hv _)
    field_simp
    ring
  have hnorm (x : Point) : ‖s • x‖ ^ 2 = s ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hin (x y : Point) : ⟪s • x, s • y⟫ = s ^ 2 * ⟪x, y⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hRs : Rigidity.cumulativeRadius v ^ 2 = ‖labelledStep v σ 0 + labelledStep v σ 1‖ ^ 2 *
      (‖labelledStep v σ 2‖ ^ 2 * ‖labelledStep v σ 3‖ ^ 2) /
        (4 * gramMinor (labelledStep v σ 2) (labelledStep v σ 3)) := by
    rw [hRm, mul_pow, hRs₀, ha, ha, ha, ha, ← smul_add, hnorm, hnorm, hnorm, gramMinor_smul]
    field_simp
  have hR : 0 < Rigidity.cumulativeRadius v := by rw [hRm]; positivity
  have hopen : reciprocalOpening (labelledStep v σ 0) (labelledStep v σ 1) =
      (tripleKey v σ).nu := by
    rw [ha, ha, reciprocalOpening, angle_smul_smul hs0.ne']
    rfl
  have ho : 0 ≤ (tripleKey v σ).offset := H.offset_nonneg
  obtain ⟨q₁, q₂⟩ := tripleKey_squares hv σ
  have hother : ∀ τ ∉ pairOrders, (∃ B : EnclosingBall fun l : Fin (3 + 1) =>
      orderPoint (labelledStep v σ) τ l, B.radius ≤ Rigidity.cumulativeRadius v) ∧
        EvenOrder (labelledStep v σ) (Rigidity.cumulativeRadius v) τ := by
    intro τ hτ
    by_cases h : ⟪steps v (σ 2), steps v (σ 2) + steps v (σ 3)⟫ = 0 ∨
        ⟪steps v (σ 3), steps v (σ 2) + steps v (σ 3)⟫ = 0
    · refine P.interlaced_of_right (linearIndependent_labelledStep hv σ) hR.le hRs ?_ hτ
      rw [ha, ha, ← smul_add, hin, hin]
      exact h.imp (fun h => by rw [h, mul_zero]) fun h => by rw [h, mul_zero]
    · rw [not_or] at h
      obtain ⟨g, hg⟩ := interlaced_row_lt hv P₀ h.1 h.2 hraw.le hRs₀
      obtain ⟨B, hB⟩ := exists_interlaced_row hv σ g hτ
      have hlt : B.radius < Rigidity.cumulativeRadius v := by
        rw [hB, hRm]
        exact mul_lt_mul_of_pos_left hg hs0
      exact ⟨⟨B, hlt.le⟩, evenOrder_of_small (sum_labelledStep hv σ) B hlt⟩
  have hval (w : ℝ) : pairDensity (labelledStep v σ 0) (labelledStep v σ 1)
      ((tripleKey v σ).offset + (tripleKey v σ).scale * w) +
        pairDensity (labelledStep v σ 0) (labelledStep v σ 1)
          ((tripleKey v σ).offset - (tripleKey v σ).scale * w) =
      2 * branchGerm (tripleKey v σ) w := by
    rw [ha, ha, pairDensity_smul _ _ hs0]
    change (tripleKey v σ).bisector - wedgeKernel (tripleKey v σ).nu _ +
      ((tripleKey v σ).bisector - wedgeKernel (tripleKey v σ).nu _) = _
    rw [branchGerm]
    ring
  obtain ⟨κ, hκ, hcoef⟩ := P.coefficients hr hk (labelledStep_ne_zero hv σ)
    (linearIndependent_labelledStep hv σ) (by rw [hopen]; exact H.one_lt)
    (by rw [hopen]; exact H.lt_two) hR hRs hother (analyticAt_branchGerm H)
    (measurable_branchGerm _) (b₀ := (tripleKey v σ).offset) (d₀ := (tripleKey v σ).scale)
    (by
      have h1 := congrArg (· ^ 2) q₁
      simp only [mul_pow, Real.sq_sqrt P₀.merged_minor.le, sq_abs] at h1
      rw [ha, ha, ha, ha, gramMinor_smul, gramMinor_smul, crossMinor_smul, hin]
      linear_combination s ^ 12 * h1)
    (by
      rw [ha, ha, ha, ha, gramMinor_smul, gramMinor_smul, crossMinor_smul, hnorm, hnorm]
      linear_combination s ^ 12 * q₂) hval
  refine ⟨κ, hκ, fun c hc k => hcoef c (fun J => ?_) k⟩
  refine expandsThrough_of_reading ?_
  simp only [labelledStep, normalizedMoment_relabel]
  rw [funext (normalizedMoment_faceStep v hv), ← funext (HeatTrace.heat_readings hv).2.2]
  exact hc J

end HearingTetrahedra.LowContactFormula
