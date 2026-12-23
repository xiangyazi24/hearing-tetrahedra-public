import HearingTetrahedra.BridgeGerm.OrderDensity
import HearingTetrahedra.BridgeGerm.SingleAnchor

/-!
# The limit of the contribution of one order

The sum over all anchors in one order, divided by its polynomial scale and by the maximal
exponential, converges to the integral of the limiting density of that order.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- The expected product of record increments relative to the maximal exponential. -/
def normalizedTerm (a : Fin (n + 1) → V) (R : ℝ) (N : ℕ) (t : Fin (n + 1) → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (rate N a t - N * R ^ 2)) * amplitude N a t

/-- The scales of the first anchor and of the displacements. -/
def anchorScale (n N : ℕ) : Fin (n + 1) → ℝ := Fin.cons (N : ℝ) fun _ => √(N : ℝ)

/-- A summand vanishes unless the point is in the box and has the given order. -/
theorem orderTerm_eq_zero {f : (Fin (n + 1) → ℕ) → ℝ≥0∞} {N : ℕ} {g : Fin (n + 1) → ℤ}
    (h : ¬(InBox N g ∧ σ = Tuple.sort (relative g))) : orderTerm f σ N g = 0 := by
  rw [orderTerm]
  exact if_neg h

/-- The value of a summand in the box. -/
theorem orderTerm_eq {f : (Fin (n + 1) → ℕ) → ℝ≥0∞} {N : ℕ} {g : Fin (n + 1) → ℤ}
    (h : InBox N g ∧ σ = Tuple.sort (relative g)) : orderTerm f σ N g = f (turned N g) := by
  rw [orderTerm]
  exact if_pos h

omit [FiniteDimensional ℝ V] in
/-- The quadratic form of the scaled displacement. -/
theorem directionForm_scaledPoint (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (y : Fin (n + 1) → ℝ) {N : ℕ} (hN : 0 < N) :
    directionForm a (fun j => scaledPoint B y N j.succ - N * optimum B j) / N =
      directionForm a (displacement B y N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
  have h1 : (fun j => (scaledPoint B y N j.succ : ℝ) - N * optimum B j) =
      fun j => √N * displacement B y N j := by
    funext j
    rw [displacement, mul_div_cancel₀ _ h0]
  rw [h1, directionForm_smul, Real.sq_sqrt hN0.le, mul_div_cancel_left₀ _ hN0.ne']

variable [MeasurableSpace V] [BorelSpace V]

/-- The summands are dominated by an integrable Gaussian weight. -/
theorem exists_orderTerm_bound (ha : ∑ i, a i = 0) (hb : LinearIndependent ℝ fun j => a (Fin.succ j))
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ} (hR : B.radius ≤ R) :
    ∃ bound : (Fin (n + 1) → ℝ) → ℝ≥0∞, ∫⁻ y, bound y ≠ ⊤ ∧
      ∀ (N : ℕ), 0 < N → ∀ y, orderTerm (normalizedTerm a R N) σ N (scaledPoint B y N) ≤ bound y := by
  obtain ⟨C, hC, hCle⟩ := exists_amplitude_le a
  obtain ⟨κ, hκ, hcoer⟩ := exists_coercive hb
  let h : (Fin n → ℝ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (κ * n)) * C * ENNReal.ofReal (Real.exp (-(κ / 2 * ∑ j, z j ^ 2)))
  refine ⟨fun y => (Set.Icc (0 : ℝ) 1).indicator 1 (y 0) * h fun j => y j.succ, ?_,
    fun N hN y => ?_⟩
  · rw [lintegral_first_mul_rest (measurable_one.indicator measurableSet_Icc)
      (by fun_prop), lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    simp only [h]
    rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
      (lintegral_exp_neg_sum_sq_ne_top (by positivity))
  by_cases hbox : InBox N (scaledPoint B y N) ∧ σ = Tuple.sort (relative (scaledPoint B y N))
  swap
  · rw [orderTerm_eq_zero hbox]
    exact zero_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : y 0 ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := hbox.1 0
    rw [scaledPoint_zero] at h1
    have h2 : (0 : ℝ) ≤ N * y 0 := by exact_mod_cast Int.floor_nonneg.mp h1.1
    have h3 : N * y 0 < (N : ℤ) := Int.floor_lt.mp h1.2
    push_cast at h3
    exact ⟨nonneg_of_mul_nonneg_right h2 hN0, by nlinarith⟩
  beta_reduce
  rw [orderTerm_eq hbox, normalizedTerm, Set.indicator_of_mem hy, Pi.one_apply, one_mul]
  simp only [h]
  rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    (hCle N _ fun i => Nat.mod_lt _ hN)
  rw [rate_turned hN ha B hbox.1 hbox.2, directionForm_scaledPoint B y hN]
  have h1 : 0 ≤ ∑ k, orderGap N (fun j => (scaledPoint B y N j.succ : ℝ)) σ k * B.slack k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (gap_nonneg_of_sort hbox.1 hbox.2 k) (B.slack_nonneg k)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ B.radius_nonneg hR 2) hN0.le
  have h3 := hcoer (displacement B y N)
  have h4 : ∑ j : Fin n, (y j.succ ^ 2 / 2 - 1) ≤ ∑ j, displacement B y N j ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [displacement, div_pow, Real.sq_sqrt hN0.le, scaledPoint_succ]
    exact sq_floor_ge hN _ _
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 hκ.le
  change _ ≤ directionForm a (displacement B y N) at h3
  linarith

/-- The summands converge for almost every value of the parameters. -/
theorem tendsto_orderTerm_scaledPoint (hn : 0 < n) (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ y : Fin (n + 1) → ℝ, Tendsto (fun N : ℕ =>
      orderTerm (normalizedTerm a R N) σ N (scaledPoint (B σ) y N)) atTop
        (𝓝 ((Set.Icc (0 : ℝ) 1).indicator 1 (y 0) *
          orderDensity (B σ) R fun j => y j.succ)) := by
  obtain ⟨C, hC, hCle⟩ := exists_amplitude_le a
  filter_upwards [ae_gap_ne_zero hn σ, ae_first_ne 0, ae_first_ne 1,
    ae_all_iff.mpr fun j : Fin n => ae_first_ne (n := n) (1 - optimum (B σ) j)] with y hg h0 h1 hopt
  have hNpos : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
  by_cases hy : y 0 ∈ Set.Icc (0 : ℝ) 1
  swap
  · rw [Set.indicator_of_notMem hy, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hNpos] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    refine (orderTerm_eq_zero fun h => hy ?_).symm
    have h2 := h.1 0
    rw [scaledPoint_zero] at h2
    have h3 : (0 : ℝ) ≤ N * y 0 := by exact_mod_cast Int.floor_nonneg.mp h2.1
    have h4 : N * y 0 < (N : ℤ) := Int.floor_lt.mp h2.2
    push_cast at h4
    exact ⟨nonneg_of_mul_nonneg_right h3 hN0, by nlinarith⟩
  rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
  have hy0 : 0 < y 0 := lt_of_le_of_ne hy.1 (Ne.symm h0)
  have hy1 : y 0 < 1 := lt_of_le_of_ne hy.2 h1
  by_cases hcone : (fun j => y (Fin.succ j)) ∈ gapCone (B σ)
  swap
  · rw [orderDensity, if_neg fun h => hcone h.2]
    simp only [gapCone, Set.mem_ofPred_eq, not_forall, not_le] at hcone
    obtain ⟨k, hk, hk'⟩ := hcone
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gap_neg (B σ) hk hk'] with N hN
    exact (orderTerm_eq_zero fun h => absurd (gap_nonneg_of_sort h.1 h.2 k) (not_le.mpr hN)).symm
  have hpos (k : Fin (n + 1)) (hk : (B σ).weight k = 0) : 0 < orderGap 0 (fun j => y j.succ) σ k :=
    lt_of_le_of_ne (hcone k hk) (Ne.symm (hg k))
  have hgap := tendsto_gap_atTop (B σ) hpos
  have hgaps (d : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ k,
      d ≤ orderGap N (fun j => (scaledPoint (B σ) y N j.succ : ℝ)) σ k :=
    eventually_all.mpr fun k => (hgap k).eventually_ge_atTop d
  have hfirst : ∀ᶠ N : ℕ in atTop, 0 ≤ scaledPoint (B σ) y N 0 ∧ scaledPoint (B σ) y N 0 < N := by
    filter_upwards [hNpos] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [scaledPoint_zero]
    refine ⟨Int.floor_nonneg.mpr (by positivity), Int.floor_lt.mpr ?_⟩
    push_cast
    nlinarith
  have hbox : ∀ᶠ N : ℕ in atTop, InBox N (scaledPoint (B σ) y N) ∧
      σ = Tuple.sort (relative (scaledPoint (B σ) y N)) := by
    filter_upwards [hfirst, hgaps 1] with N h2 h3
    exact inBox_and_sort_of_gaps h2 h3
  have hform : Tendsto (fun N => directionForm a (displacement (B σ) y N)) atTop
      (𝓝 (directionForm a fun j => y j.succ)) :=
    ((continuous_directionForm a).tendsto _).comp
      (tendsto_pi_nhds.mpr (tendsto_displacement (B σ) y))
  have hrate : ∀ᶠ N : ℕ in atTop, rate N a (turned N (scaledPoint (B σ) y N)) - N * R ^ 2 =
      -(N * (R ^ 2 - (B σ).radius ^ 2)) -
        ∑ k, orderGap N (fun j => (scaledPoint (B σ) y N j.succ : ℝ)) σ k * (B σ).slack k -
          directionForm a (displacement (B σ) y N) := by
    filter_upwards [hbox, hNpos] with N h2 hN
    rw [rate_turned hN ha (B σ) h2.1 h2.2, directionForm_scaledPoint (B σ) y hN]
    ring
  by_cases hcontact : HasFullContact (B σ) R
  · rw [orderDensity, if_pos ⟨hcontact, hcone⟩, mul_comm]
    have hslack (k : Fin (n + 1)) : (B σ).slack k = 0 := by
      rcases ((B σ).weight_nonneg k).eq_or_lt with hw | hw
      · exact hcontact.2 k hw.symm
      · exact (B σ).slack_eq_zero hw
    have hrate' : ∀ᶠ N : ℕ in atTop, rate N a (turned N (scaledPoint (B σ) y N)) - N * R ^ 2 =
        -directionForm a (displacement (B σ) y N) := by
      filter_upwards [hrate] with N h2
      rw [h2, hcontact.1]
      simp [hslack]
    have hsep : Separates (fun N => N) fun N => turned N (scaledPoint (B σ) y N) := by
      intro d
      have hends (i : Fin (n + 1)) : ∀ᶠ N : ℕ in atTop,
          d ≤ turned N (scaledPoint (B σ) y N) i ∧ turned N (scaledPoint (B σ) y N) i + d < N := by
        obtain ⟨hl0, hls⟩ := tendsto_scaledPoint_div (B σ) y
        have hcast0 : ∀ᶠ N : ℕ in atTop,
            (((scaledPoint (B σ) y N 0).toNat : ℕ) : ℝ) = scaledPoint (B σ) y N 0 := by
          filter_upwards [hfirst] with N h2
          exact_mod_cast Int.toNat_of_nonneg h2.1
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [turned, Fin.cons_zero, add_zero]
          refine eventually_mod_away (θ := y 0) (hl0.congr' ?_) hy0 hy1.ne (by linarith) d
          filter_upwards [hcast0] with N h2
          rw [h2]
        · simp only [turned, Fin.cons_succ]
          have hm := optimum_mem (B σ) j
          refine eventually_mod_away (θ := y 0 + optimum (B σ) j) ((hl0.add (hls j)).congr' ?_)
            (by linarith [hm.1]) (fun h => hopt j (by linarith)) (by linarith [hm.2]) d
          filter_upwards [hcast0, hbox] with N h2 h3
          rw [Nat.cast_add, h2, relative_cast h3.1, add_div]
      filter_upwards [eventually_all.mpr hends, hbox, hgaps d] with N h2 h3 h4
      refine ⟨h2, fun i l hil => ?_⟩
      have h5 : ∀ k, (d : ℝ) ≤
          orderGap N (fun j => ((relative (scaledPoint (B σ) y N) j : ℕ) : ℝ)) σ k := by
        simpa only [relative_cast h3.1] using h4
      have h6 := h3.1 0
      have hN : 0 < N := by omega
      have hcons (i : Fin (n + 1)) :
          (Fin.cons 0 (relative (scaledPoint (B σ) y N)) : Fin (n + 1) → ℕ) i < N := by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hN
        · simpa using relative_lt h3.1 j
      exact turned_separated (by omega) (hcons i) (hcons l) (relative_separated h5 hil)
    have hamp := tendsto_amplitude a ha0 tendsto_id hsep (F := fun N => N * R ^ 2)
      (D := directionForm a (fun j => y j.succ) + 1)
      (Eventually.of_forall fun N s hs => rate_le ha B hR hs) (by
        filter_upwards [hrate', hform.eventually (gt_mem_nhds (lt_add_one _))] with N h2 h3
        change (N : ℝ) * R ^ 2 - _ ≤ rate N a (turned N (scaledPoint (B σ) y N))
        linarith)
    simp_rw [anchorConst_eq (ha0 _)] at hamp
    have hexp : Tendsto (fun N => ENNReal.ofReal (Real.exp
        (-directionForm a (displacement (B σ) y N)))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (-directionForm a fun j => y j.succ)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp hform.neg)
    refine (ENNReal.Tendsto.mul hexp (Or.inr (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top))
      hamp (Or.inr ENNReal.ofReal_ne_top)).congr' ?_
    filter_upwards [hbox, hrate'] with N h2 h3
    rw [orderTerm_eq h2, normalizedTerm, h3]
    rfl
  · rw [orderDensity, if_neg fun h => hcontact h.1]
    have hdefect : ∃ e : ℕ → ℝ, Tendsto e atTop atTop ∧ ∀ᶠ N : ℕ in atTop,
        rate N a (turned N (scaledPoint (B σ) y N)) - N * R ^ 2 ≤ -e N := by
      have hform0 (N : ℕ) : 0 ≤ directionForm a (displacement (B σ) y N) := sq_nonneg _
      have hsq := pow_le_pow_left₀ (B σ).radius_nonneg (hR σ) 2
      by_cases hrad : (B σ).radius = R
      · have : ∃ k, (B σ).weight k = 0 ∧ (B σ).slack k ≠ 0 := by
          by_contra! h
          exact hcontact ⟨hrad, h⟩
        obtain ⟨k, -, hk⟩ := this
        have hk' : 0 < (B σ).slack k := lt_of_le_of_ne ((B σ).slack_nonneg k) (Ne.symm hk)
        refine ⟨_, (hgap k).atTop_mul_const hk', ?_⟩
        filter_upwards [hrate, hbox] with N h2 h3
        have h4 := Finset.single_le_sum (f := fun k =>
          orderGap N (fun j => (scaledPoint (B σ) y N j.succ : ℝ)) σ k * (B σ).slack k)
          (fun k _ => mul_nonneg (gap_nonneg_of_sort h3.1 h3.2 k) ((B σ).slack_nonneg k))
          (Finset.mem_univ k)
        have h5 : 0 ≤ (N : ℝ) * (R ^ 2 - (B σ).radius ^ 2) :=
          mul_nonneg N.cast_nonneg (sub_nonneg.mpr hsq)
        rw [h2]
        linarith [hform0 N]
      · have h2 : 0 < R ^ 2 - (B σ).radius ^ 2 :=
          sub_pos.mpr (pow_lt_pow_left₀ (lt_of_le_of_ne (hR σ) hrad) (B σ).radius_nonneg two_ne_zero)
        refine ⟨_, tendsto_natCast_atTop_atTop.atTop_mul_const h2, ?_⟩
        filter_upwards [hrate, hbox] with N h3 h4
        have h5 : 0 ≤ ∑ k, orderGap N (fun j => (scaledPoint (B σ) y N j.succ : ℝ)) σ k *
            (B σ).slack k := Finset.sum_nonneg fun k _ =>
          mul_nonneg (gap_nonneg_of_sort h4.1 h4.2 k) ((B σ).slack_nonneg k)
        rw [h3]
        linarith [hform0 N]
    obtain ⟨e, he, hle⟩ := hdefect
    have hexp : Tendsto (fun N => ENNReal.ofReal (Real.exp (-e N)) * C) atTop (𝓝 0) := by
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp he)
      simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hC)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hbox, hle, hNpos] with N h2 h3 hN
    rw [orderTerm_eq h2, normalizedTerm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h3))
      (hCle N _ fun i => Nat.mod_lt _ hN)

end HearingTetrahedra.BridgeGerm
