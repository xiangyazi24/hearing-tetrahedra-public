import HearingTetrahedra.BridgeGerm.WindowRecord

/-!
# Moments of window suprema and independent windows

The suprema of the exponentials of the motion over unit intervals have all moments.  The window
functionals of the motion around separated anchors are independent, and the expectation of their
product is a product of constants, one for each anchor.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

/-- A finite product of random variables with all moments has finite mean. -/
theorem lintegral_prod_ne_top {Ω L : Type*} [MeasurableSpace Ω] [Fintype L] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : L → Ω → ℝ≥0∞} (hy : ∀ l, Measurable (y l))
    (h : ∀ l (n : ℕ), ∫⁻ ω, y l ω ^ n ∂P ≠ ⊤) : ∫⁻ ω, ∏ l, y l ω ∂P ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω => prod_le_one_add_sum_pow fun l => y l ω)
  rw [lintegral_add_left measurable_const, lintegral_finsetSum _ fun l _ => (hy l).pow_const _]
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.mpr fun l _ => h l _⟩

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The value at a multiple of a vector. -/
theorem ae_noise_smul (b : HilbertBasis ι ℝ H) (r : ℝ) (h : H) :
    ∀ᵐ ω ∂coordLaw ι, noise b (r • h) ω = r * noise b h ω := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul r (noise b h)] with ω h1
  rw [h1, Pi.smul_apply, smul_eq_mul]

/-- The value at a sum of two vectors. -/
theorem ae_noise_add (b : HilbertBasis ι ℝ H) (g h : H) :
    ∀ᵐ ω ∂coordLaw ι, noise b (g + h) ω = noise b g ω + noise b h ω := by
  rw [map_add]
  exact Lp.coeFn_add _ _

/-- The exponential of the absolute value of a Gaussian value has all moments. -/
theorem lintegral_exp_abs_noise_pow_ne_top (b : HilbertBasis ι ℝ H) (h : H) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp |noise b h ω|) ^ n ∂coordLaw ι ≠ ⊤ := by
  have hm (g : H) : Measurable fun ω => ENNReal.ofReal (Real.exp (noise b g ω)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_noise b g))
  have h1 : ∫⁻ ω, (ENNReal.ofReal (Real.exp (noise b ((n : ℝ) • h) ω)) +
      ENNReal.ofReal (Real.exp (noise b ((-n : ℝ) • h) ω))) ∂coordLaw ι ≠ ⊤ := by
    rw [lintegral_add_left (hm _), lintegral_exp_noise, lintegral_exp_noise]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  refine ne_top_of_le_ne_top h1 (lintegral_mono_ae ?_)
  filter_upwards [ae_noise_smul b n h, ae_noise_smul b (-n) h] with ω h2 h3
  rw [h2, h3, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases abs_cases (noise b h ω) with ⟨h4, _⟩ | ⟨h4, _⟩
  · rw [h4]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [h4, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Increments of the motion are additive. -/
theorem increment_add_increment (r s u : ℝ) (x : V) :
    increment r s x + increment s u x = increment r u x := by
  simp only [increment, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sub_add_sub_cancel]

variable [MeasurableSpace V] [BorelSpace V]

/-- The supremum of the exponential of the motion over a unit interval has all moments. -/
theorem lintegral_iSup_exp_increment_pow_ne_top {s : ℝ} (hs : 0 ≤ s) (x : V) (n : ℕ) :
    ∫⁻ ω, (⨆ q : UnitTime, ENNReal.ofReal
      (Real.exp (noise (timeBasis V) (increment (s + (q : ℚ)) s x) ω))) ^ n ∂bridgeProb V ≠ ⊤ := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_iSup_exp_noise_le ((n : ℝ) • x)
  have hq0 (q : UnitTime) : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2.1
  refine ne_top_of_le_ne_top hC (le_trans (lintegral_mono_ae ?_)
    (h 0 (fun q => (n : ℝ) • increment (s + (q : ℚ)) s x) le_rfl zero_le_one fun p q => ?_))
  · have h1 : ∀ᵐ ω ∂bridgeProb V, ∀ q : UnitTime, _ :=
      ae_all_iff.mpr fun q => ae_noise_smul (timeBasis V) n (increment (s + (q : ℚ)) s x)
    filter_upwards [h1] with ω h2
    rw [ENNReal.iSup_pow]
    refine iSup_mono fun q => ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, h2 q]
  · have hp := hq0 p
    have hq := hq0 q
    rw [real_inner_smul_left, real_inner_smul_right, inner_increment_increment hs (by linarith) hs
      (by linarith), overlap_self, min_eq_right hp, min_eq_left hq, real_inner_smul_left,
      real_inner_smul_right]
    ring

/-- The cells of the drifted motion around a fixed anchor are almost surely finite. -/
theorem ae_windowCell_ne_top {K : ℕ} {s : ℝ} (hs : K ≤ s) (x : V) (c : ℝ) :
    ∀ᵐ ω ∂bridgeProb V, ∀ k : Fin (K + 1), windowCell
      (fun p => noise (timeBasis V) (increment (s + offset K p) s x) ω - c * |offset K p|) k ≠ ⊤ := by
  refine ae_all_iff.mpr fun k => ?_
  have hr : (0 : ℝ) ≤ s + (k : ℕ) - K := by
    have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    linarith
  have h1 := lintegral_iSup_exp_increment_pow_ne_top hr x 1
  simp only [pow_one] at h1
  have hm : Measurable fun ω => ⨆ q : UnitTime, ENNReal.ofReal (Real.exp
      (noise (timeBasis V) (increment (s + (k : ℕ) - K + (q : ℚ)) (s + (k : ℕ) - K) x) ω)) :=
    Measurable.iSup fun q =>
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_noise _ _))
  have h2 : ∀ᵐ ω ∂bridgeProb V, ∀ q : UnitTime, _ := ae_all_iff.mpr fun q =>
    ae_noise_add (timeBasis V) (increment (s + (k : ℕ) - K + (q : ℚ)) (s + (k : ℕ) - K) x)
      (increment (s + (k : ℕ) - K) s x)
  filter_upwards [ae_lt_top hm h1, h2] with ω h3 h4
  set z := noise (timeBasis V) (increment (s + (k : ℕ) - K) s x) ω
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := Real.exp (z + |c| * (K + 1)))) h3.ne) ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun q => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h5 := h4 q
  rw [increment_add_increment] at h5
  have h6 : s + offset K (k, q) = s + (k : ℕ) - K + (q : ℚ) := by
    simp only [offset]
    ring
  beta_reduce
  rw [h6, h5]
  have h7 : -(c * |offset K (k, q)|) ≤ |c| * (K + 1) := by
    calc -(c * |offset K (k, q)|) ≤ |c| * |offset K (k, q)| := by
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right (neg_le_abs c) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_offset_le _) (abs_nonneg _)
  linarith

variable {I : Type*} [Fintype I]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The window functionals of the motion around separated fixed anchors are independent, and each
has the law of the one with the standard anchor. -/
theorem lintegral_prod_windowRecord_increment {K : ℕ} (a : I → V) (T : I → ℝ) (hT : ∀ i, K ≤ T i)
    (hsep : ∀ i j, i ≠ j → K + 1 ≤ |T i - T j|) :
    ∫⁻ ω, ∏ i, windowRecord K (fun p =>
      noise (timeBasis V) (increment (T i + offset K p) (T i) (a i)) ω -
        ‖a i‖ ^ 2 * |offset K p|) ∂bridgeProb V = ∏ i, windowConst K (a i) := by
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have hpos {s : ℝ} (hs : K ≤ s) (p : Fin (K + 1) × UnitTime) : 0 ≤ s + offset K p := by
    linarith [(offset_bounds p).1]
  let G : I → (Fin (K + 1) × UnitTime → ℝ) → ℝ≥0∞ := fun i y =>
    windowRecord K fun p => y p - ‖a i‖ ^ 2 * |offset K p|
  have hG (i : I) : Measurable (G i) := (measurable_windowRecord K).comp (by fun_prop)
  have hind := iIndepFun_noise (timeBasis V)
    (fun i (p : Fin (K + 1) × UnitTime) => increment (T i + offset K p) (T i) (a i))
    fun i j hij p q => by
      rw [inner_increment_increment (hK.trans (hT i)) (hpos (hT i) p) (hK.trans (hT j))
        (hpos (hT j) q), overlap_eq_zero_of_separated (offset_bounds p).1 (offset_bounds p).2
        (offset_bounds q).1 (offset_bounds q).2 hK (hsep i j hij)]
      ring
  have hind' := hind.comp G hG
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind' fun i =>
    (hG i).comp (measurable_pi_lambda _ fun p => measurable_noise _ _)
  refine h.trans (Finset.prod_congr rfl fun i _ => ?_)
  exact lintegral_noise_family_eq (timeBasis V) (timeBasis V)
    (fun p => increment (T i + offset K p) (T i) (a i))
    (fun p => increment (K + offset K p) K (a i)) (fun p q => by
      rw [inner_increment_increment (hK.trans (hT i)) (hpos (hT i) p) (hK.trans (hT i))
        (hpos (hT i) q), inner_increment_increment hK (hpos le_rfl p) hK (hpos le_rfl q),
        overlap_self, overlap_self]) (hG i)

end HearingTetrahedra.BridgeGerm
