import HearingTetrahedra.LowContactFormula.BlockPath
import HearingTetrahedra.LowContactFormula.ConfigLattice

/-!
# The records of a configuration at a displaced drift

A constant change of the drift of a short path is an exponential tilt by its
total increment.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I] {r : ℕ}

/-- The total increment paired with a direction. -/
theorem ae_noise_total {P : ℕ} (hP : 0 < P) (ξ : V) : ∀ᵐ ω ∂bridgeProb V,
    noise (timeBasis V) (increment P 0 ξ) ω = 2 * ⟪halfTotal P ω, ξ⟫ := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 : increment (P : ℝ) 0 ξ = ∑ c, (√(2 * P : ℝ) * ⟪stdOrthonormalBasis ℝ V c, ξ⟫) •
      totalVector (V := V) P c := by
    have h2 : ξ = ∑ c, ⟪stdOrthonormalBasis ℝ V c, ξ⟫ • stdOrthonormalBasis ℝ V c :=
      ((stdOrthonormalBasis ℝ V).sum_repr' ξ).symm
    have h3 : increment (P : ℝ) 0 ξ = incrementHom (V := V) P 0 ξ := rfl
    rw [h3]
    conv_lhs => rw [h2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h4 : √(2 * P : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [totalVector, smul_smul, mul_right_comm, mul_inv_cancel₀ h4, one_mul]
    exact increment_smul _ _ _ _
  filter_upwards [noise_sum (timeBasis V) Finset.univ
    (fun c => √(2 * P : ℝ) * ⟪stdOrthonormalBasis ℝ V c, ξ⟫) (totalVector P)] with ω hω
  rw [h1, hω, halfTotal, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h5 : √(P / 2 : ℝ) = √(2 * P : ℝ) / 2 := by
    rw [show (P / 2 : ℝ) = 2 * P / 2 ^ 2 by ring, Real.sqrt_div (by positivity),
      Real.sqrt_sq zero_le_two]
  rw [real_inner_smul_left, h5]
  change _ * noise (timeBasis V) (totalVector P c) ω = 2 * (√(2 * P : ℝ) / 2 *
    noise (timeBasis V) (totalVector P c) ω * _)
  ring

/-- **A displaced drift is an exponential tilt.** -/
theorem lintegral_shortRecord_add {K P : ℕ} (hP : 0 < P) (a : I → V) {S : I → ℕ}
    (hS : ∀ i, K ≤ S i ∧ S i < P) (θ ξ : V) :
    ∫⁻ ω, shortRecord K a S (θ + ξ) ω ∂bridgeProb V =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * ⟪halfTotal P ω, ξ⟫ - P * ‖ξ‖ ^ 2)) *
        shortRecord K a S θ ω ∂bridgeProb V := by
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  let h : TimeSpace V := increment P 0 ξ
  have hnorm : ‖h‖ ^ 2 = 2 * P * ‖ξ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_increment hP0 le_rfl hP0 le_rfl,
      real_inner_self_eq_norm_sq, min_self, min_self, min_eq_right hP0, min_eq_left hP0]
    ring
  let G : (I × (Fin (K + 1) × UnitTime) → ℝ) → ℝ≥0∞ := fun y =>
    ∏ i, windowRecord K fun p => y (i, p) + meanShift a S i (offset K p) +
      2 * offset K p * ⟪θ, a i⟫
  have hG : Measurable G := Finset.measurable_fun_prod _ fun i _ =>
    (measurable_windowRecord K).comp (by fun_prop)
  have h1 := lintegral_exp_noise_mul (timeBasis V) h
    (fun s : I × (Fin (K + 1) × UnitTime) => shortIncrement K a S s.1 s.2) hG
  have hinner (s : I × (Fin (K + 1) × UnitTime)) : ⟪h, shortIncrement K a S s.1 s.2⟫ =
      2 * offset K s.2 * ⟪ξ, a s.1⟫ := by
    have h1 : (K : ℝ) ≤ S s.1 := by exact_mod_cast (hS s.1).1
    have h2 : (S s.1 : ℝ) + 1 ≤ P := by exact_mod_cast (hS s.1).2
    have h3 := offset_bounds s.2
    have h4 : (0 : ℝ) ≤ S s.1 := Nat.cast_nonneg _
    rw [shortIncrement, inner_increment hP0 le_rfl (by linarith) h4, min_eq_right (by linarith),
      min_eq_right (by linarith), min_eq_left (by linarith), min_eq_left h4]
    ring
  have h2 : ∀ ω, G (fun s => noise (timeBasis V) (shortIncrement K a S s.1 s.2) ω +
      ⟪h, shortIncrement K a S s.1 s.2⟫) = shortRecord K a S (θ + ξ) ω := fun ω => by
    simp only [G, hinner, shortRecord]
    refine Finset.prod_congr rfl fun i _ => congrArg _ (funext fun p => ?_)
    rw [shortPath, inner_add_left]
    ring
  have h3 : ∀ ω, G (fun s => noise (timeBasis V) (shortIncrement K a S s.1 s.2) ω) =
      shortRecord K a S θ ω := fun ω => rfl
  simp only [h2, h3, hnorm] at h1
  have h4 : ∫⁻ ω, ENNReal.ofReal (Real.exp (noise (timeBasis V) h ω)) * shortRecord K a S θ ω
      ∂bridgeProb V = ∫⁻ ω, ENNReal.ofReal (Real.exp (P * ‖ξ‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp (2 * ⟪halfTotal P ω, ξ⟫ - P * ‖ξ‖ ^ 2)) *
          shortRecord K a S θ ω) ∂bridgeProb V := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_noise_total hP ξ] with ω hω
    rw [hω, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  borelize V
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * ⟪halfTotal P ω, ξ⟫ -
      P * ‖ξ‖ ^ 2)) * shortRecord K a S θ ω := by
    have := measurable_halfTotal (V := V) P
    have := measurable_shortRecord K a S θ
    fun_prop
  rw [h4, lintegral_const_mul _ hm, show (2 * P * ‖ξ‖ ^ 2 / 2 : ℝ) = P * ‖ξ‖ ^ 2 by ring] at h1
  exact ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top).mp h1).symm

/-- The mean of the records at a displaced drift. -/
def recordMean (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) : ℝ :=
  ∫ ω, recordWeight K a S θ ω ∂bridgeProb V

theorem recordMean_nonneg (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) : 0 ≤ recordMean K a S θ :=
  integral_nonneg (recordWeight_nonneg K a S θ)

/-- The mean of the records is the extended integral. -/
theorem recordMean_eq_toReal (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) :
    recordMean K a S θ = (∫⁻ ω, shortRecord K a S θ ω ∂bridgeProb V).toReal := by
  obtain ⟨C, -, h⟩ := exists_weightData a θ
  exact integral_toReal (measurable_shortRecord K a S θ).aemeasurable (h K 1 S one_pos).1

/-- The mean of the records at a displaced drift, as a tilted mean. -/
theorem recordMean_add {K P : ℕ} (hP : 0 < P) (a : I → V) {S : I → ℕ}
    (hS : ∀ i, K ≤ S i ∧ S i < P) (θ ξ : V) :
    recordMean K a S (θ + ξ) = ∫ ω, Real.exp (2 * ⟪halfTotal P ω, ξ⟫ - P * ‖ξ‖ ^ 2) *
      recordWeight K a S θ ω ∂bridgeProb V := by
  obtain ⟨C, -, h⟩ := exists_weightData a θ
  borelize V
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * ⟪halfTotal P ω, ξ⟫ -
      P * ‖ξ‖ ^ 2)) * shortRecord K a S θ ω := by
    have := measurable_halfTotal (V := V) P
    have := measurable_shortRecord K a S θ
    fun_prop
  rw [recordMean_eq_toReal, lintegral_shortRecord_add hP a hS, ← integral_toReal hm.aemeasurable]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, recordWeight]
  · filter_upwards [(h K P S hP).1] with ω hω
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω

/-- **Uniform exponential moments of the transverse displacement.** -/
theorem exists_transverse_moment (a : I → V) (θ : V) {e : Fin r → V}
    (he : ∀ v, ‖transverse e v‖ ≤ ‖v‖) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K P : ℕ) (S : I → ℕ) (q : V) (η : ℝ),
      0 < P → 0 ≤ η → η * (6 * (P + ‖q‖ ^ 2)) ≤ 1 →
        Integrable (fun ω => recordWeight K a S θ ω * Real.exp (η * transverseSq e P q ω))
          (bridgeProb V) ∧
        ∫ ω, recordWeight K a S θ ω * Real.exp (η * transverseSq e P q ω) ∂bridgeProb V ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_weightData a θ
  refine ⟨Real.exp 1 * C, by positivity, fun K P S q η hP hη hηP => ?_⟩
  obtain ⟨-, W, hv, hw⟩ := h K P S hP
  have h1 := W.integrable_mul (φ := fun ω => Real.exp (η * transverseSq e P q ω))
    ((measurable_transverseSq e P q).const_mul η).exp (Real.exp_pos 1).le fun ω => by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, hv]
      refine Real.exp_le_exp.mpr ?_
      have h2 : transverseSq e P q ω ≤ 2 * ‖q‖ ^ 2 + P * ∑ c, total P ω c ^ 2 := by
        have h3 := pow_le_pow_left₀ (norm_nonneg _) ((he (q - halfTotal P ω)).trans
          (norm_sub_le _ _)) 2
        have h4 := norm_sq_halfTotal P ω
        rw [transverseSq]
        nlinarith [sq_nonneg (‖q‖ - ‖halfTotal P ω‖)]
      have h5 : 0 ≤ ∑ c, total P ω c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
      have h6 : η * P ≤ 1 / 6 := by nlinarith [mul_nonneg hη (sq_nonneg ‖q‖)]
      have h7 : η * ‖q‖ ^ 2 ≤ 1 / 6 := by nlinarith [mul_nonneg hη hP0]
      rw [← Finset.sum_div]
      calc η * transverseSq e P q ω ≤ η * (2 * ‖q‖ ^ 2 + P * ∑ c, total P ω c ^ 2) :=
            mul_le_mul_of_nonneg_left h2 hη
        _ = 2 * (η * ‖q‖ ^ 2) + η * P * ∑ c, total P ω c ^ 2 := by ring
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h6 h5]
  rw [hw] at h1
  exact ⟨h1.1, (le_abs_self _).trans h1.2⟩

end HearingTetrahedra.LowContactFormula
