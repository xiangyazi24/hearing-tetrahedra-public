import HearingTetrahedra.BridgeLaw.Moments
import HearingTetrahedra.BridgeLaw.MaximumTail

/-!
# Exponential tilts and running maxima of a Gaussian walk

An exponential tilt of independent Gaussian increments is a translation.  The
running maximum of a walk of unit duration has an exponential moment which does
not depend on the number of steps.  A block of increments has the law of a walk.
-/

noncomputable section

open MeasureTheory Module ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.ContactRate

open BridgeLaw

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
/-- A partial sum as a sum over all indices. -/
theorem partialSum_eq_sum {n : ℕ} (d : Fin n → V) (j : Fin (n + 1)) :
    Fin.partialSum d j = ∑ l : Fin n, if (l : ℕ) < j then d l else 0 := by
  refine Fin.induction ?_ (fun k hk => ?_) j
  · simp
  · rw [Fin.partialSum_succ, hk]
    have h (l : Fin n) : (if (l : ℕ) < (k.succ : Fin (n + 1)) then d l else 0) =
        (if (l : ℕ) < (k.castSucc : Fin (n + 1)) then d l else 0) +
          if l = k then d l else 0 := by
      rw [Fin.val_succ, Fin.val_castSucc]
      rcases lt_trichotomy (l : ℕ) k with h | h | h
      · rw [if_pos (by omega), if_pos h, if_neg (fun he => by rw [he] at h; omega), add_zero]
      · rw [if_pos (by omega), if_neg (by omega), if_pos (Fin.ext h), zero_add]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (fun he => by rw [he] at h; omega),
          add_zero]
    simp_rw [h, Finset.sum_add_distrib]
    simp

/-- The largest value of a walk in the direction `a`, with the starting point included. -/
def runMax (a : V) {n : ℕ} (d : Fin n → V) : ℝ := ⨆ j : Fin (n + 1), ⟪a, Fin.partialSum d j⟫

/-- A value of the walk is at most its running maximum. -/
theorem le_runMax (a : V) {n : ℕ} (d : Fin n → V) (j : Fin (n + 1)) :
    ⟪a, Fin.partialSum d j⟫ ≤ runMax a d :=
  le_ciSup (Set.finite_range fun j : Fin (n + 1) => ⟪a, Fin.partialSum d j⟫).bddAbove j

/-- The running maximum is nonnegative. -/
theorem runMax_nonneg (a : V) {n : ℕ} (d : Fin n → V) : 0 ≤ runMax a d := by
  simpa using le_runMax a d 0

/-- The running maximum is subadditive in the increments. -/
theorem runMax_add_le (a : V) {n : ℕ} (d h : Fin n → V) :
    runMax a (d + h) ≤ runMax a d + runMax a h := by
  refine ciSup_le fun j => ?_
  have he : Fin.partialSum (d + h) j = Fin.partialSum d j + Fin.partialSum h j := by
    simp only [partialSum_eq_sum, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  rw [he, inner_add_right]
  exact add_le_add (le_runMax a d j) (le_runMax a h j)

/-- The running maximum for bounded increments. -/
theorem runMax_le (a : V) {n : ℕ} {h : Fin n → V} {M : ℝ} (hM : 0 ≤ M) (hh : ∀ l, ‖h l‖ ≤ M) :
    runMax a h ≤ ‖a‖ * (n * M) := by
  refine ciSup_le fun j => (real_inner_le_norm _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
  rw [partialSum_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _l : Fin n, M := Finset.sum_le_sum fun l _ => by
        split_ifs
        · exact hh l
        · rwa [norm_zero]
    _ = n * M := by simp

/-- The running maximum is positively homogeneous in the direction. -/
theorem runMax_smul {c : ℝ} (hc : 0 ≤ c) (a : V) {n : ℕ} (d : Fin n → V) :
    runMax (c • a) d = c * runMax a d := by
  simp only [runMax, real_inner_smul_left, Real.mul_iSup_of_nonneg hc]

end Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The running maximum is measurable. -/
@[fun_prop]
theorem measurable_runMax (a : V) (n : ℕ) : Measurable (runMax a (n := n)) :=
  Measurable.iSup fun j => (by fun_prop : Measurable fun x : V => ⟪a, x⟫).comp
    (measurable_partialSum j)

/-- An exponential tilt of independent increments is a translation. -/
theorem lintegral_tilt {n : ℕ} {s : ℝ} (hs : 0 < s) (c : Fin n → V) {F : (Fin n → V) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ d, ENNReal.ofReal (Real.exp (∑ l, ⟪c l, d l⟫)) * F d
        ∂Measure.pi (fun _ => gaussMeasure V s) =
      ENNReal.ofReal (Real.exp (s * ∑ l, ‖c l‖ ^ 2)) *
        ∫⁻ d, F (d + fun l => (2 * s) • c l) ∂Measure.pi (fun _ => gaussMeasure V s) := by
  have : IsProbabilityMeasure ((volume : Measure V).withDensity (gaussDensity s)) :=
    isProbabilityMeasure_gaussMeasure hs
  let h : Fin n → V := fun l => (2 * s) • c l
  have hd (d : Fin n → V) : (∏ l, gaussDensity s (d l)) *
      (ENNReal.ofReal (Real.exp (∑ l, ⟪c l, d l⟫)) * F d) =
        ENNReal.ofReal (Real.exp (s * ∑ l, ‖c l‖ ^ 2)) *
          ((∏ l, gaussDensity s ((d - h) l)) * F d) := by
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [Real.exp_sum, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [gaussDensity, gaussDensity, ← ENNReal.ofReal_mul (gaussKernel_nonneg hs _),
      gaussKernel_mul_exp hs, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    rfl
  have hg : Measurable fun d : Fin n → V =>
      ENNReal.ofReal (Real.exp (∑ l, ⟪c l, d l⟫)) * F d := by fun_prop
  have hk : Measurable fun d : Fin n → V => F (d + h) := hF.comp (measurable_id.add_const h)
  have h1 := lintegral_pi_withDensity (volume : Measure V) (measurable_gaussDensity s)
    (fun _ => ENNReal.ofReal_lt_top) n hg
  have h2 := lintegral_pi_withDensity (volume : Measure V) (measurable_gaussDensity s)
    (fun _ => ENNReal.ofReal_lt_top) n hk
  refine h1.trans ?_
  rw [lintegral_congr hd, lintegral_const_mul _ (by fun_prop)]
  refine congrArg _ (Eq.trans ?_ h2.symm)
  rw [← lintegral_add_right_eq_self _ h]
  exact lintegral_congr fun d => by rw [add_sub_cancel_right]

/-- Selecting increments by an injective map keeps the law of independent increments. -/
theorem map_select {ι κ E : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {f : κ → ι} (hf : Function.Injective f) :
    (Measure.pi fun _ : ι => μ).map (fun d k => d (f k)) = Measure.pi fun _ : κ => μ := by
  have h := (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ x => x)
    fun _ => aemeasurable_id).precomp hf
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map
    (fun k => (measurable_pi_apply (f k)).aemeasurable)).1 h
  refine h1.trans ?_
  congr 1
  funext k
  exact (measurePreserving_eval (fun _ : ι => μ) (f k)).map_eq

/-- The exponential moment of the running maximum. -/
theorem lintegral_exp_runMax {s : ℝ} (hs : 0 < s) (a : V) (n : ℕ) :
    ∫⁻ d, ENNReal.ofReal (Real.exp (runMax a d)) ∂Measure.pi (fun _ : Fin n => gaussMeasure V s) ≤
      ENNReal.ofReal (1 + Real.exp (4 * (n * s) * ‖a‖ ^ 2)) := by
  have := isProbabilityMeasure_gaussMeasure (V := V) hs
  let P : Measure (Fin n → V) := Measure.pi fun _ : Fin n => gaussMeasure V s
  let K : ℝ := 4 * (n * s) * ‖a‖ ^ 2
  have htail (r : ℝ) : P {d | r < runMax a d} ≤ ENNReal.ofReal (Real.exp (-(2 * r) + K)) := by
    have h1 := measure_reaches_le hs ((2 : ℝ) • a) n (2 * r)
    have h2 : (n : ℝ) * (s * ‖(2 : ℝ) • a‖ ^ 2) = K := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp only [K]
      ring
    rw [h2] at h1
    refine (measure_mono fun d hd => ?_).trans h1
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin (n + 1) => ⟪a, Fin.partialSum d j⟫)
    have hd' : r < ⨆ j : Fin (n + 1), ⟪a, Fin.partialSum d j⟫ := hd
    refine ⟨j, ?_⟩
    rw [real_inner_smul_left]
    rw [← hj] at hd'
    linarith
  have hexp : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun r => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero,
      ENNReal.ofReal_one]
  have h1 : ∫⁻ d, ENNReal.ofReal (Real.exp (1 * runMax a d) - 1) ∂P ≤
      ENNReal.ofReal (Real.exp K) := by
    rw [lintegral_exp_sub_one (measurable_runMax a n) (runMax_nonneg a) zero_le_one]
    calc _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (Real.exp (-r)) := by
            refine lintegral_mono fun r => ?_
            refine (mul_le_mul_left (htail r) _).trans (le_of_eq ?_)
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              one_mul, one_mul, ← Real.exp_add, ← Real.exp_add]
            congr 2
            ring
      _ = _ := by rw [lintegral_const_mul _ (by fun_prop), hexp, mul_one]
  have he (d : Fin n → V) : ENNReal.ofReal (Real.exp (runMax a d)) =
      ENNReal.ofReal (Real.exp (1 * runMax a d) - 1) + 1 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add _ zero_le_one, one_mul, sub_add_cancel]
    rw [one_mul]
    exact sub_nonneg.mpr (Real.one_le_exp (runMax_nonneg a d))
  rw [lintegral_congr he, lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
    mul_one, add_comm (1 : ℝ), ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one,
    ENNReal.ofReal_one]
  exact add_le_add h1 le_rfl

end HearingTetrahedra.ContactRate
