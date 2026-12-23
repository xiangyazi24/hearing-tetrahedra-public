import HearingTetrahedra.ContactRate.LoopScore

/-!
# Exponential moments on refined grids

The exponential moment of the score of a refined walk is at most a constant times
the sum over the coarse sampling times of the exponential moments of the linear
scores.  The constant depends only on the four directions, not on the number of
cells and not on the refinement.
-/

noncomputable section

open MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.ContactRate

open BridgeLaw

/-- An exponential of a sum of eight nonnegative terms is at most the sum of the
exponentials of eight times each term. -/
theorem exp_sum_pairs_le (y z : Fin 4 → ℝ) :
    Real.exp (∑ i, (y i + z i)) ≤ ∑ i, (Real.exp (8 * y i) + Real.exp (8 * z i)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => max (y i) (z i))
    (Finset.univ_nonempty (α := Fin 4))
  have h1 : ∑ i, (y i + z i) ≤ 8 * max (y k) (z k) := by
    calc ∑ i, (y i + z i) ≤ ∑ _i : Fin 4, 2 * max (y k) (z k) :=
          Finset.sum_le_sum fun i hi => by
            have := hk i hi
            linarith [le_max_left (y i) (z i), le_max_right (y i) (z i)]
      _ = 8 * max (y k) (z k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
          ring
  refine (Real.exp_le_exp.mpr h1).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => Real.exp (8 * y i) + Real.exp (8 * z i))
    (fun i _ => by positivity) (Finset.mem_univ k))
  rcases max_choice (y k) (z k) with h | h
  · rw [h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [h]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N L : ℕ}

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- The increments inside a cell are measurable. -/
@[fun_prop]
theorem measurable_block (m : Fin N) :
    Measurable fun d : Fin (N * L) → V => block d m :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- The oscillation is measurable. -/
theorem measurable_oscillation (a : Fin 4 → V) (t : Fin 4 → Fin N) :
    Measurable fun d : Fin (N * L) → V => oscillation a t d := by
  unfold oscillation
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_runMax (a i) L).comp (measurable_block (t i))).add (measurable_runMax _ _)

/-- The exponential of the score is measurable. -/
theorem measurable_exp_score (a : Fin 4 → V) {n : ℕ} :
    Measurable fun d : Fin n → V => ENNReal.ofReal (Real.exp (score a d)) := by
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  unfold score
  refine Finset.measurable_sum _ fun i _ => Measurable.iSup fun j => ?_
  have h1 := measurable_partialSum (V := V) j.castSucc
  have h2 := measurable_partialSum (V := V) (Fin.last n)
  unfold loop
  fun_prop

/-- The exponential moment of the oscillation is bounded independently of the grids. -/
theorem lintegral_exp_oscillation (hN : 0 < N) (hL : 0 < L) (a : Fin 4 → V) (t : Fin 4 → Fin N) :
    ∫⁻ d, ENNReal.ofReal (Real.exp (oscillation a t d))
        ∂Measure.pi (fun _ : Fin (N * L) => gaussMeasure V (1 / L)) ≤
      ENNReal.ofReal (∑ i, 2 * (1 + Real.exp (256 * ‖a i‖ ^ 2))) := by
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hs : (0 : ℝ) < 1 / L := by positivity
  have := isProbabilityMeasure_gaussMeasure (V := V) hs
  let P : Measure (Fin (N * L) → V) := Measure.pi fun _ => gaussMeasure V (1 / L)
  have h8 (c : V) (n : ℕ) (d : Fin n → V) : 8 * runMax c d = runMax ((8 : ℝ) • c) d :=
    (runMax_smul (by norm_num) c d).symm
  have h1 (i : Fin 4) : ∫⁻ d, ENNReal.ofReal (Real.exp (8 * runMax (a i) (block d (t i)))) ∂P ≤
      ENNReal.ofReal (1 + Real.exp (256 * ‖a i‖ ^ 2)) := by
    have hm : P.map (fun d => block d (t i)) = Measure.pi fun _ : Fin L => gaussMeasure V (1 / L) :=
      map_select (gaussMeasure V (1 / L)) (f := fun l : Fin L => finProdFinEquiv (t i, l))
        fun l k h => congrArg Prod.snd (finProdFinEquiv.injective h)
    have h := lintegral_exp_runMax hs ((8 : ℝ) • a i) L
    rw [← hm, lintegral_map (by fun_prop) (measurable_block (t i))] at h
    simp_rw [h8]
    refine h.trans (le_of_eq ?_)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_one_div_cancel hL'.ne']
    congr 3
    ring
  have h2 (i : Fin 4) : ∫⁻ d, ENNReal.ofReal (Real.exp (8 * runMax (-(N : ℝ)⁻¹ • a i) d)) ∂P ≤
      ENNReal.ofReal (1 + Real.exp (256 * ‖a i‖ ^ 2)) := by
    simp_rw [h8]
    refine (lintegral_exp_runMax hs _ (N * L)).trans ?_
    refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl (Real.exp_le_exp.mpr ?_))
    have he : 4 * (((N * L : ℕ) : ℝ) * (1 / L)) * ‖(8 : ℝ) • -(N : ℝ)⁻¹ • a i‖ ^ 2 =
        (N : ℝ)⁻¹ * (256 * ‖a i‖ ^ 2) := by
      rw [norm_smul, norm_smul, norm_neg, norm_inv, Real.norm_natCast, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      push_cast
      field_simp
      ring
    rw [he]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hN')
  calc _ ≤ ∫⁻ d, ∑ i, (ENNReal.ofReal (Real.exp (8 * runMax (a i) (block d (t i)))) +
        ENNReal.ofReal (Real.exp (8 * runMax (-(N : ℝ)⁻¹ • a i) d))) ∂P := by
        refine lintegral_mono fun d => ?_
        refine (ENNReal.ofReal_le_ofReal (exp_sum_pairs_le _ _)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
        exact Finset.sum_congr rfl fun i _ =>
          ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le
    _ = ∑ i, (∫⁻ d, ENNReal.ofReal (Real.exp (8 * runMax (a i) (block d (t i)))) ∂P +
          ∫⁻ d, ENNReal.ofReal (Real.exp (8 * runMax (-(N : ℝ)⁻¹ • a i) d)) ∂P) := by
        have hb (i : Fin 4) : Measurable fun d : Fin (N * L) → V => runMax (a i) (block d (t i)) :=
          (measurable_runMax (a i) L).comp (measurable_block (t i))
        rw [lintegral_finsetSum _ fun i _ => by fun_prop]
        exact Finset.sum_congr rfl fun i _ => lintegral_add_left (by fun_prop) _
    _ ≤ ∑ i, (ENNReal.ofReal (1 + Real.exp (256 * ‖a i‖ ^ 2)) +
          ENNReal.ofReal (1 + Real.exp (256 * ‖a i‖ ^ 2))) :=
        Finset.sum_le_sum fun i _ => add_le_add (h1 i) (h2 i)
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

/-- The constant in the comparison of a refined grid with the coarse sampling times. -/
def cellConstant (a : Fin 4 → V) : ℝ :=
  Real.exp (4 * (∑ i, ‖a i‖) * ∑ i, ‖a i‖) * ∑ i, 2 * (1 + Real.exp (256 * ‖a i‖ ^ 2))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The comparison constant is positive. -/
theorem cellConstant_pos (a : Fin 4 → V) : 0 < cellConstant a :=
  mul_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty)

/-- The exponential moment of the refined score is bounded by the coarse sampling sum. -/
theorem lintegral_exp_score_le (hN : 0 < N) (hL : 0 < L) (a : Fin 4 → V) :
    ∫⁻ d, ENNReal.ofReal (Real.exp (score a d))
        ∂Measure.pi (fun _ : Fin (N * L) => gaussMeasure V (1 / L)) ≤
      ENNReal.ofReal (cellConstant a *
        ∑ t : Fin 4 → Fin N, Real.exp (∑ m, ‖loopCoeff a t m‖ ^ 2)) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hs : (0 : ℝ) < 1 / L := by positivity
  have := isProbabilityMeasure_gaussMeasure (V := V) hs
  let P : Measure (Fin (N * L) → V) := Measure.pi fun _ => gaussMeasure V (1 / L)
  let c (t : Fin 4 → Fin N) : Fin (N * L) → V := loopCoeff a fun i => fine hL (t i)
  let A : ℝ := ∑ i, ‖a i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hF (t : Fin 4 → Fin N) :
      Measurable fun d : Fin (N * L) → V => ENNReal.ofReal (Real.exp (oscillation a t d)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_oscillation a t))
  have hen (t : Fin 4 → Fin N) :
      1 / (L : ℝ) * ∑ l, ‖c t l‖ ^ 2 = ∑ m, ‖loopCoeff a t m‖ ^ 2 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [c, loopCoeff_fine, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
  have hcell (t : Fin 4 → Fin N) :
      ∫⁻ d, ENNReal.ofReal (Real.exp (∑ l, ⟪c t l, d l⟫)) *
          ENNReal.ofReal (Real.exp (oscillation a t d)) ∂P ≤
        ENNReal.ofReal (cellConstant a * Real.exp (∑ m, ‖loopCoeff a t m‖ ^ 2)) := by
    rw [lintegral_tilt hs (c t) (hF t), hen, mul_comm (cellConstant a),
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ ∫⁻ d, ENNReal.ofReal (Real.exp (4 * A * A)) *
          ENNReal.ofReal (Real.exp (oscillation a t d)) ∂P := by
          refine lintegral_mono fun d => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have h := oscillation_add_le hN hL a t d (fun l => (2 * (1 / (L : ℝ))) • c t l)
            (M := 2 * A) (by positivity) fun l => by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              calc 2 * (1 / (L : ℝ)) * ‖c t l‖ ≤ 2 * (1 / (L : ℝ)) * A :=
                    mul_le_mul_of_nonneg_left (norm_loopCoeff_le a _ l) (by positivity)
                _ = 2 * A / L := by ring
          refine h.trans (le_of_eq ?_)
          change _ + 2 * (2 * A) * A = _
          ring
      _ = ENNReal.ofReal (Real.exp (4 * A * A)) *
            ∫⁻ d, ENNReal.ofReal (Real.exp (oscillation a t d)) ∂P := lintegral_const_mul _ (hF t)
      _ ≤ _ := by
          rw [cellConstant, ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact mul_le_mul' le_rfl (lintegral_exp_oscillation hN hL a t)
  calc _ ≤ ∫⁻ d, ∑ t : Fin 4 → Fin N, ENNReal.ofReal (Real.exp (∑ l, ⟪c t l, d l⟫)) *
          ENNReal.ofReal (Real.exp (oscillation a t d)) ∂P := by
        refine lintegral_mono fun d => ?_
        obtain ⟨t, ht⟩ := score_le hN hL a d
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun t : Fin 4 → Fin N => ENNReal.ofReal (Real.exp (∑ l, ⟪c t l, d l⟫)) *
            ENNReal.ofReal (Real.exp (oscillation a t d))) (fun _ _ => zero_le)
          (Finset.mem_univ t))
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ht)
    _ = ∑ t : Fin 4 → Fin N, ∫⁻ d, ENNReal.ofReal (Real.exp (∑ l, ⟪c t l, d l⟫)) *
          ENNReal.ofReal (Real.exp (oscillation a t d)) ∂P :=
        lintegral_finsetSum _ fun t _ => Measurable.mul (by fun_prop) (hF t)
    _ ≤ ∑ t : Fin 4 → Fin N,
          ENNReal.ofReal (cellConstant a * Real.exp (∑ m, ‖loopCoeff a t m‖ ^ 2)) :=
        Finset.sum_le_sum fun t _ => hcell t
    _ = _ := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun t _ =>
          (mul_pos (cellConstant_pos a) (Real.exp_pos _)).le]

end HearingTetrahedra.ContactRate
