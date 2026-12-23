import HearingTetrahedra.BridgeGerm.ModelAmplitude
import HearingTetrahedra.BridgeGerm.CellProduct

/-!
# Exponential moments of the short path

The product of the window records of the short path, weighted by the exponential of a small multiple of
the square of the normalized total increment, has a bounded expectation, uniformly in the window length,
the places and the length of the path.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The normalized total increment of the short path. -/
def total (P : ℕ) (ω : BridgeSpace V) (c : Fin (Module.finrank ℝ V)) : ℝ :=
  noise (timeBasis V) (totalVector P c) ω

/-- The components of the total increment are measurable. -/
@[fun_prop]
theorem measurable_total (P : ℕ) (c : Fin (Module.finrank ℝ V)) :
    Measurable fun ω : BridgeSpace V => total P ω c := measurable_noise _ _

/-- The records of the short path are measurable. -/
theorem measurable_shortRecord (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) :
    Measurable (shortRecord K a S θ) := by
  refine Finset.measurable_fun_prod _ fun i _ => (measurable_windowRecord K).comp
    (measurable_pi_lambda _ fun p => ?_)
  exact ((measurable_noise _ _).add_const _).add_const _

/-- The exponential moment of the square of the total increment. -/
theorem lintegral_exp_sq_total {P : ℕ} (hP : 0 < P) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ c, total (V := V) P ω c ^ 2 / 3)) ∂bridgeProb V =
      ENNReal.ofReal (√3 ^ Module.finrank ℝ V) := by
  have h := lintegral_scale_noise (timeBasis V) (orthonormal_totalVector (V := V) hP)
    (l := -2) (by norm_num) (fun _ => 0) (fun _ : Unit => (0 : TimeSpace V)) (F := fun _ => 1)
    measurable_const
  simp only [lintegral_one, measure_univ, mul_one] at h
  have h1 (ω : BridgeSpace V) : ∏ c, tiltDensity (-2) 0
      (noise (timeBasis V) (totalVector (V := V) P c) ω) =
        (√3 ^ Module.finrank ℝ V)⁻¹ * Real.exp (∑ c, total (V := V) P ω c ^ 2 / 3) := by
    simp only [tiltDensity]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, inv_pow]
    rw [show (1 : ℝ) - -2 = 3 by norm_num]
    congr 2
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [total]
    ring
  simp only [h1] at h
  have h3 : 0 < √3 ^ Module.finrank ℝ V := by positivity
  simp only [ENNReal.ofReal_mul (inv_nonneg.mpr h3.le)] at h
  rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_inv_of_pos h3] at h
  have h4 : ENNReal.ofReal (√3 ^ Module.finrank ℝ V) ≠ 0 := (ENNReal.ofReal_pos.mpr h3).ne'
  exact ((ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)).trans (inv_inv _))

/-- A product is at most the sum of the squares. -/
theorem mul_le_sq_add_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · exact (mul_le_mul' h le_rfl).trans ((sq y).symm.le.trans le_add_self)
  · exact (mul_le_mul' le_rfl h).trans ((sq x).symm.le.trans le_self_add)

omit [FiniteDimensional ℝ V] in
/-- The drift over at most one unit of time is bounded. -/
theorem abs_meanShift_le (a : I → V) (S : I → ℕ) (i : I) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |meanShift a S i u| ≤ ∑ j, 2 * |⟪a j, a i⟫| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_two ?_) (abs_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_left _ (by linarith)))]
  rcases le_total (S j : ℝ) (S i) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    linarith
  · rw [min_eq_right h]
    have := min_le_right (S j : ℝ) (S i + u)
    linarith

/-- **Uniform exponential moments of the short path.** -/
theorem exists_shortRecord_moment (a : I → V) (θ : V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (K P : ℕ) (S : I → ℕ), 0 < P →
      ∫⁻ ω, shortRecord K a S θ ω * ENNReal.ofReal (Real.exp (∑ c, total (V := V) P ω c ^ 2 / 6))
        ∂bridgeProb V ≤ C := by
  classical
  borelize V
  let B : I → ℝ := fun i => ∑ j, 2 * |⟪a j, a i⟫| + 2 * |⟪θ, a i⟫|
  let A : ℝ≥0∞ := ∏ i, ENNReal.ofReal (Real.exp (B i))
  have hA : A ≠ ⊤ := ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
  obtain ⟨C, hC, hCle⟩ := exists_lintegral_prod_iSup_exp_noise_le fun i => (2 : ℝ) • a i
  refine ⟨A * (C + ENNReal.ofReal (√3 ^ Module.finrank ℝ V)),
    ENNReal.mul_ne_top hA (ENNReal.add_ne_top.mpr ⟨hC, ENNReal.ofReal_ne_top⟩),
    fun K P S hP => ?_⟩
  let k : I → UnitTime → TimeSpace V := fun i q => increment (S i + ((q : ℚ) : ℝ)) (S i) (a i)
  let Y : I → BridgeSpace V → ℝ≥0∞ := fun i ω =>
    ⨆ q, ENNReal.ofReal (Real.exp (noise (timeBasis V) (k i q) ω))
  let W : BridgeSpace V → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (∑ c, total (V := V) P ω c ^ 2 / 6))
  have hoff (q : UnitTime) : offset K (Fin.last K, q) = (q : ℚ) := by simp [offset]
  have hrec (ω : BridgeSpace V) : shortRecord K a S θ ω ≤ A * ∏ i, Y i ω := by
    rw [shortRecord, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun i _ => (lastRecord_le K _).trans (iSup_le fun q => ?_)
    refine le_trans ?_ (mul_le_mul_right (le_iSup (fun q => ENNReal.ofReal (Real.exp
      (noise (timeBasis V) (k i q) ω))) q) _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2.1
    have hq1 : ((q : ℚ) : ℝ) ≤ 1 := by exact_mod_cast q.2.2.le
    have h1 := (le_abs_self _).trans (abs_meanShift_le a S i hq0 hq1)
    have h2 : 2 * ((q : ℚ) : ℝ) * ⟪θ, a i⟫ ≤ 2 * |⟪θ, a i⟫| := by
      nlinarith [le_abs_self ⟪θ, a i⟫, abs_nonneg ⟪θ, a i⟫]
    simp only [shortPath, shortIncrement, hoff, B, k]
    linarith
  have hYsq : ∫⁻ ω, (∏ i, Y i ω) ^ 2 ∂bridgeProb V ≤ C := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hCle 0
      (fun i q => (2 : ℝ) • k i q) le_rfl zero_le_one fun i p q => ?_)
    · have h1 : ∀ᵐ ω ∂bridgeProb V, ∀ p : I × UnitTime,
          noise (timeBasis V) ((2 : ℝ) • k p.1 p.2) ω = 2 * noise (timeBasis V) (k p.1 p.2) ω := by
        refine ae_all_iff.mpr fun p => ?_
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul (2 : ℝ) (noise (timeBasis V) (k p.1 p.2))] with ω h
        rw [h, Pi.smul_apply, smul_eq_mul]
      filter_upwards [h1] with ω hω
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Y, hω (i, _)]
      rw [ENNReal.iSup_pow_of_ne_zero two_ne_zero]
      refine iSup_congr fun q => ?_
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      norm_num
    · have hp0 : (0 : ℝ) ≤ (p : ℚ) := by exact_mod_cast p.2.1
      have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2.1
      have hS0 : (0 : ℝ) ≤ S i := Nat.cast_nonneg _
      simp only [k, real_inner_smul_left, real_inner_smul_right]
      rw [inner_increment_increment hS0 (by linarith) hS0 (by linarith), overlap_self,
        min_eq_right hp0, min_eq_left hq0]
      ring
  have hYm : Measurable fun ω => ∏ i, Y i ω := Finset.measurable_fun_prod _ fun i _ =>
    Measurable.iSup fun q => by
      have := measurable_noise (timeBasis V) (k i q)
      fun_prop
  calc ∫⁻ ω, shortRecord K a S θ ω * W ω ∂bridgeProb V ≤
        ∫⁻ ω, A * ((∏ i, Y i ω) ^ 2 + W ω ^ 2) ∂bridgeProb V := lintegral_mono fun ω => by
          refine (mul_le_mul_left (hrec ω) _).trans ?_
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_sq_add_sq _ _) _
    _ = A * (∫⁻ ω, (∏ i, Y i ω) ^ 2 ∂bridgeProb V + ∫⁻ ω, W ω ^ 2 ∂bridgeProb V) := by
        have hWm : Measurable fun ω => W ω ^ 2 := by
          simp only [W]
          fun_prop
        have h1 : Measurable fun ω => (∏ i, Y i ω) ^ 2 + W ω ^ 2 := (hYm.pow_const 2).add hWm
        rw [lintegral_const_mul A h1, lintegral_add_left (hYm.pow_const 2)]
    _ ≤ _ := by
        refine mul_le_mul_right (add_le_add hYsq (le_of_eq ?_)) _
        rw [← lintegral_exp_sq_total hP]
        refine lintegral_congr fun ω => ?_
        simp only [W]
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun c _ => ?_
        push_cast
        ring

end HearingTetrahedra.BridgeGerm
