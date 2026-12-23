import HearingTetrahedra.BridgeGerm.LocalLimit

/-!
# Convergence of the local amplitude

When the length of the bridge tends to infinity and the anchors separate, the increments on the
windows become independent.  If the drift on each window approaches the critical one, the local
amplitude converges to a product of constants, one for each anchor.  The varying families are
replaced by one fixed family with the same law, so dominated convergence applies.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {I : Type*} [Fintype I]

/-- A combination with small coefficients. -/
theorem abs_combination_le {c c' s x x' : ℝ} (h1 : |c| ≤ s) (h2 : |c'| ≤ s) :
    |c * x + c' * x'| ≤ s * (|x| + |x'|) := by
  calc |c * x + c' * x'| ≤ |c * x| + |c' * x'| := abs_add_le _ _
    _ = |c| * |x| + |c'| * |x'| := by rw [abs_mul, abs_mul]
    _ ≤ s * |x| + s * |x'| := add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    _ = _ := by ring

/-- The last cell bounds the window functional of a slightly perturbed path. -/
theorem windowRecord_perturbed_le {K : ℕ} {z d : Fin (K + 1) × UnitTime → ℝ} {c c' x x' q : ℝ}
    (hq : 0 ≤ q) (hc : |c| ≤ 1) (hc' : |c'| ≤ 1)
    (hd : ∀ p, |(d p + q * |offset K p|)| ≤ 1) :
    windowRecord K (fun p => z p - offset K p * (c * x + c' * x') + d p) ≤
      (⨆ r : UnitTime, ENNReal.ofReal (Real.exp (z (Fin.last K, r)))) *
        ENNReal.ofReal (Real.exp |x|) * ENNReal.ofReal (Real.exp |x'|) *
          ENNReal.ofReal (Real.exp 1) := by
  refine (lastRecord_le _ _).trans ?_
  rw [ENNReal.iSup_mul, ENNReal.iSup_mul, ENNReal.iSup_mul]
  refine iSup_mono fun r => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hr0 : (0 : ℝ) ≤ (r : ℚ) := by exact_mod_cast r.2.1
  have hr1 : ((r : ℚ) : ℝ) ≤ 1 := by exact_mod_cast r.2.2.le
  have hoff : offset K (Fin.last K, r) = (r : ℚ) := by simp [offset]
  have h1 := (le_abs_self _).trans (hd (Fin.last K, r))
  have h2 : 0 ≤ q * |offset K (Fin.last K, r)| := by positivity
  have h3 := abs_combination_le (x := x) (x' := x') hc hc'
  rw [one_mul] at h3
  beta_reduce
  rw [hoff] at h1 h2 ⊢
  set e := c * x + c' * x'
  have h4 : -((r : ℚ) * e) ≤ |e| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_of_le_one_left (abs_nonneg _) hr1
  linarith

/-- Dominated convergence for products of window functionals of perturbed paths. -/
theorem tendsto_lintegral_prod_windowRecord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (K : ℕ) {Z : I → Fin (K + 1) × UnitTime → Ω → ℝ}
    {X X' : I → Ω → ℝ} {q : I → ℝ} {c c' s ε : ℕ → ℝ} {D : ℕ → I → Fin (K + 1) × UnitTime → ℝ}
    (hZ : ∀ i p, Measurable (Z i p)) (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hq : ∀ i, 0 ≤ q i)
    (hYfin : ∀ i (n : ℕ), ∫⁻ ω, (⨆ r : UnitTime,
      ENNReal.ofReal (Real.exp (Z i (Fin.last K, r) ω))) ^ n ∂μ ≠ ⊤)
    (hXfin : ∀ i (n : ℕ), ∫⁻ ω, ENNReal.ofReal (Real.exp |X i ω|) ^ n ∂μ ≠ ⊤)
    (hXfin' : ∀ i (n : ℕ), ∫⁻ ω, ENNReal.ofReal (Real.exp |X' i ω|) ^ n ∂μ ≠ ⊤)
    (hcell : ∀ i, ∀ᵐ ω ∂μ, ∀ k, windowCell (fun p => Z i p ω - q i * |offset K p|) k ≠ ⊤)
    (hs : Tendsto s atTop (𝓝 0)) (hc : ∀ᶠ n in atTop, |c n| ≤ s n ∧ |c' n| ≤ s n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, ∀ i p, |(D n i p + q i * |offset K p|)| ≤ ε n) :
    Tendsto (fun n => ∫⁻ ω, ∏ i, windowRecord K (fun p =>
      Z i p ω - offset K p * (c n * X i ω + c' n * X' i ω) + D n i p) ∂μ) atTop
      (𝓝 (∫⁻ ω, ∏ i, windowRecord K (fun p => Z i p ω - q i * |offset K p|) ∂μ)) := by
  let W : I × Fin 4 → Ω → ℝ≥0∞ := fun l ω => ![⨆ r : UnitTime,
      ENNReal.ofReal (Real.exp (Z l.1 (Fin.last K, r) ω)),
    ENNReal.ofReal (Real.exp |X l.1 ω|), ENNReal.ofReal (Real.exp |X' l.1 ω|),
    ENNReal.ofReal (Real.exp 1)] l.2
  have hW (l : I × Fin 4) : Measurable (W l) := by
    obtain ⟨i, j⟩ := l
    fin_cases j
    · exact Measurable.iSup fun r => ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (hZ i _))
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hX i).abs)
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hX' i).abs)
    · exact measurable_const
  have hWfin : ∫⁻ ω, ∏ l, W l ω ∂μ ≠ ⊤ := by
    refine lintegral_prod_ne_top hW fun l n => ?_
    obtain ⟨i, j⟩ := l
    fin_cases j
    · exact hYfin i n
    · exact hXfin i n
    · exact hXfin' i n
    · change ∫⁻ _, ENNReal.ofReal (Real.exp 1) ^ n ∂μ ≠ ⊤
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hmeas (n : ℕ) : Measurable fun ω => ∏ i, windowRecord K (fun p =>
      Z i p ω - offset K p * (c n * X i ω + c' n * X' i ω) + D n i p) :=
    Finset.measurable_fun_prod _ fun i _ => (measurable_windowRecord K).comp
      (measurable_pi_lambda _ fun p => ((hZ i p).sub
        ((((hX i).const_mul _).add ((hX' i).const_mul _)).const_mul _)).add_const _)
  refine tendsto_lintegral_filter_of_dominated_convergence (fun ω => ∏ l, W l ω)
    (Eventually.of_forall hmeas) ?_ hWfin ?_
  · filter_upwards [hc, hD, hs.eventually (ge_mem_nhds one_pos),
      hε.eventually (ge_mem_nhds one_pos)] with n h1 h2 h3 h4
    refine Eventually.of_forall fun ω => ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [Fin.prod_univ_four]
    exact windowRecord_perturbed_le (hq i) (h1.1.trans h3) (h1.2.trans h3)
      fun p => (h2 i p).trans h4
  · filter_upwards [ae_all_iff.mpr hcell] with ω h1
    refine ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ => ?_) fun i _ =>
      ne_top_of_le_ne_top (h1 i (Fin.last K)) (lastRecord_le _ _)
    refine tendsto_windowRecord (δ := fun n => (K + 1) * (s n * (|X i ω| + |X' i ω|)) + ε n)
      ?_ ?_ (h1 i)
    · simpa using ((hs.mul_const (|X i ω| + |X' i ω|)).const_mul ((K : ℝ) + 1)).add hε
    · filter_upwards [hc, hD] with n h3 h4 p
      have h5 := h4 i p
      have h6 := abs_combination_le (x := X i ω) (x' := X' i ω) h3.1 h3.2
      have h7 : |offset K p * (c n * X i ω + c' n * X' i ω)| ≤
          (K + 1) * (s n * (|X i ω| + |X' i ω|)) := by
        rw [abs_mul]
        exact mul_le_mul (abs_offset_le p) h6 (abs_nonneg _) (by positivity)
      have h8 (z d w e : ℝ) : z - offset K p * e + d - (z - w) = -(offset K p * e) + (d + w) := by
        ring
      rw [h8]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      exact add_le_add h7 h5

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The value at a model vector as a combination of three fixed values. -/
theorem ae_noise_modelVector (N P s u : ℝ) (x : V) :
    ∀ᵐ ω ∂bridgeProb V, noise (timeBasis V) (modelVector N P s u x) ω =
      noise (timeBasis V) (increment (s + u) s x) ω -
        u * (1 / N * noise (timeBasis V) (increment P 0 x) ω +
          √(N - P) / N * noise (timeBasis V) (increment (P + 1) P x) ω) := by
  have h1 := noise_sub (timeBasis V) (increment (s + u) s x)
    (u • ((1 / N) • increment P 0 x + (√(N - P) / N) • increment (P + 1) P x))
  have h2 := ae_noise_smul (timeBasis V) u ((1 / N) • increment P 0 x +
    (√(N - P) / N) • increment (P + 1) P x)
  have h3 := ae_noise_add (timeBasis V) ((1 / N) • increment P 0 x)
    ((√(N - P) / N) • increment (P + 1) P x)
  have h4 := ae_noise_smul (timeBasis V) (1 / N) (increment P 0 x)
  have h5 := ae_noise_smul (timeBasis V) (√(N - P) / N) (increment (P + 1) P x)
  filter_upwards [h1, h2, h3, h4, h5] with ω k1 k2 k3 k4 k5
  rw [modelVector]
  rw [k2, k3, k4, k5] at k1
  exact k1

/-- The coefficients of the closing correction are small. -/
theorem closing_coefficients {N P : ℝ} (hP : 0 ≤ P) (h1 : 1 ≤ N) :
    |1 / N| ≤ 1 / √N ∧ |√(N - P) / N| ≤ 1 / √N := by
  have h2 : 1 ≤ √N := Real.one_le_sqrt.mpr h1
  have h0 : 0 < √N := by linarith
  have h3 : √N * √N = N := Real.mul_self_sqrt (by linarith)
  have h4 : 0 < N := by linarith
  constructor
  · rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le h0 (by nlinarith)
  · rw [abs_of_nonneg (by positivity), div_le_div_iff₀ h4 h0, one_mul]
    calc √(N - P) * √N ≤ √N * √N :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) h0.le
      _ = _ := h3

/-- Fixed separated positions for the anchors. -/
theorem exists_fixed_positions (I : Type*) [Fintype I] (K : ℕ) :
    ∃ (T : I → ℝ) (P : ℝ), 0 ≤ P ∧ (∀ i, (K : ℝ) + 2 ≤ T i) ∧ (∀ i, T i + 1 ≤ P) ∧
      ∀ i j, i ≠ j → (K : ℝ) + 1 ≤ |T i - T j| := by
  let e := Fintype.equivFin I
  refine ⟨fun i => ((((e i : ℕ) + 1) * (K + 2) : ℕ) : ℝ),
    (((Fintype.card I + 1) * (K + 2) : ℕ) : ℝ), Nat.cast_nonneg _, fun i => ?_, fun i => ?_,
    fun i j hij => ?_⟩
  · beta_reduce
    exact_mod_cast Nat.le_mul_of_pos_left (K + 2) (Nat.succ_pos (e i : ℕ))
  · have h1 := (e i).2
    have h2 : ((e i : ℕ) + 1) * (K + 2) ≤ Fintype.card I * (K + 2) := Nat.mul_le_mul_right _ h1
    have h3 : ((e i : ℕ) + 1) * (K + 2) + 1 ≤ (Fintype.card I + 1) * (K + 2) := by
      rw [add_mul (Fintype.card I)]
      omega
    beta_reduce
    exact_mod_cast h3
  · have h1 : (e i : ℕ) ≠ e j := fun h => hij (e.injective (Fin.ext h))
    have h3 : (1 : ℝ) ≤ |((e i : ℕ) - (e j : ℕ) : ℝ)| := by
      have : (1 : ℤ) ≤ |((e i : ℕ) - (e j : ℕ) : ℤ)| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
    beta_reduce
    push_cast
    rw [← sub_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ K + 2), add_sub_add_right_eq_sub]
    nlinarith

/-- The local amplitude in terms of increments at fixed positions. -/
theorem localAmplitude_eq_model {K N : ℕ} {P : ℝ} {T : I → ℝ} {t : I → ℕ} (a : I → V) (hN : 0 < N)
    (hTK : ∀ i, (K : ℝ) + 2 ≤ T i) (hTP : ∀ i, T i + 1 ≤ P)
    (hTsep : ∀ i j, i ≠ j → (K : ℝ) + 1 ≤ |T i - T j|) (hP : P ≤ N)
    (hmem : ∀ i, K ≤ t i ∧ t i < N) (hsep : ∀ i j, i ≠ j → (K : ℝ) + 1 ≤ |(t i : ℝ) - t j|) :
    localAmplitude K N a t = ∫⁻ ω, ∏ i, windowRecord K (fun p =>
      noise (timeBasis V) (modelVector N P (T i) (offset K p) (a i)) ω +
        ⟪score N a t, windowVector K N a t i p⟫) ∂bridgeProb V := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hTmem (i : I) : T i ∈ Set.Icc 0 P := ⟨by linarith [hTK i], by linarith [hTP i]⟩
  have hTmem' (i : I) (p : Fin (K + 1) × UnitTime) : T i + offset K p ∈ Set.Icc 0 P := by
    have := offset_bounds p
    exact ⟨by linarith [hTK i, this.1], by linarith [hTP i, this.2]⟩
  have hm (i : I) : (t i : ℝ) ∈ Set.Icc (0 : ℝ) N :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast (hmem i).2.le⟩
  have hm' (i : I) (p : Fin (K + 1) × UnitTime) : (t i : ℝ) + offset K p ∈ Set.Icc (0 : ℝ) N := by
    have h4 : (K : ℝ) ≤ t i := by exact_mod_cast (hmem i).1
    have h5 : (t i : ℝ) + 1 ≤ N := by exact_mod_cast (hmem i).2
    have h6 := offset_bounds p
    exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have hF : Measurable fun y : I × (Fin (K + 1) × UnitTime) → ℝ => ∏ i, windowRecord K fun p =>
      y (i, p) + ⟪score N a t, windowVector K N a t i p⟫ :=
    Finset.measurable_fun_prod _ fun i _ => (measurable_windowRecord K).comp
      (measurable_pi_lambda _ fun p => (measurable_pi_apply (i, p)).add_const _)
  refine lintegral_noise_family_eq (timeBasis V) (timeBasis V)
    (fun p : I × (Fin (K + 1) × UnitTime) => windowVector K N a t p.1 p.2)
    (fun p => modelVector N P (T p.1) (offset K p.2) (a p.1)) (fun p q => ?_) hF
  rw [windowVector, windowVector, inner_pathVector_increments hN0 (hm _) (hm' _ _) (hm _)
    (hm' _ _), inner_modelVector hN0 hP (hTmem _) (hTmem' _ _) (hTmem _) (hTmem' _ _)]
  congr 3
  rcases eq_or_ne p.1 q.1 with h | h
  · rw [h, overlap_self, overlap_self]
  · rw [overlap_eq_zero_of_separated (offset_bounds _).1 (offset_bounds _).2
      (offset_bounds _).1 (offset_bounds _).2 hK0 (hsep _ _ h),
      overlap_eq_zero_of_separated (offset_bounds _).1 (offset_bounds _).2
      (offset_bounds _).1 (offset_bounds _).2 hK0 (hTsep _ _ h)]

variable [MeasurableSpace V] [BorelSpace V]

/-- The local amplitude converges to a product of constants when the anchors separate and the
drift on every window converges to the critical one. -/
theorem tendsto_localAmplitude (K : ℕ) (a : I → V) {N : ℕ → ℕ} {t : ℕ → I → ℕ}
    (hN : Tendsto N atTop atTop) (hmem : ∀ᶠ n in atTop, ∀ i, K ≤ t n i ∧ t n i < N n)
    (hsep : ∀ᶠ n in atTop, ∀ i j, i ≠ j → (K : ℝ) + 1 ≤ |(t n i : ℝ) - t n j|) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hdrift : ∀ᶠ n in atTop, ∀ i (p : Fin (K + 1) × UnitTime),
      |(⟪score (N n) a (t n), windowVector K (N n) a (t n) i p⟫ +
        ‖a i‖ ^ 2 * |offset K p|)| ≤ ε n) :
    Tendsto (fun n => localAmplitude K (N n) a (t n)) atTop (𝓝 (∏ i, windowConst K (a i))) := by
  obtain ⟨T, P, hP0, hTK, hTP, hTsep⟩ := exists_fixed_positions I K
  have hNr : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hT0 (i : I) : 0 ≤ T i := by linarith [hTK i, (K.cast_nonneg : (0 : ℝ) ≤ K)]
  have hTK' (i : I) : (K : ℝ) ≤ T i := by linarith [hTK i]
  rw [← lintegral_prod_windowRecord_increment a T hTK' hTsep]
  have h := tendsto_lintegral_prod_windowRecord (μ := bridgeProb V) K
    (Z := fun i p => noise (timeBasis V) (increment (T i + offset K p) (T i) (a i)))
    (X := fun i => noise (timeBasis V) (increment P 0 (a i)))
    (X' := fun i => noise (timeBasis V) (increment (P + 1) P (a i))) (q := fun i => ‖a i‖ ^ 2)
    (c := fun n => 1 / (N n : ℝ)) (c' := fun n => √(N n - P) / N n)
    (s := fun n => 1 / √(N n : ℝ))
    (D := fun n i p => ⟪score (N n) a (t n), windowVector K (N n) a (t n) i p⟫)
    (fun i p => measurable_noise _ _) (fun i => measurable_noise _ _)
    (fun i => measurable_noise _ _) (fun i => sq_nonneg _) (fun i n => ?_)
    (fun i n => lintegral_exp_abs_noise_pow_ne_top _ _ n)
    (fun i n => lintegral_exp_abs_noise_pow_ne_top _ _ n)
    (fun i => ae_windowCell_ne_top (hTK' i) (a i) _)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hNr)) ?_ hε hdrift
  · refine h.congr' ?_
    filter_upwards [hmem, hsep, hNr.eventually_ge_atTop P, hNr.eventually_ge_atTop 1]
      with n h1 h2 h3 h4
    have h5 : 0 < N n := by
      have : (0 : ℝ) < N n := by linarith
      exact_mod_cast this
    rw [localAmplitude_eq_model a h5 hTK hTP hTsep h3 h1 h2]
    have h6 : ∀ᵐ ω ∂bridgeProb V, ∀ q : I × (Fin (K + 1) × UnitTime), _ := ae_all_iff.mpr
      fun q => ae_noise_modelVector (N n) P (T q.1) (offset K q.2) (a q.1)
    refine lintegral_congr_ae (h6.mono fun ω h7 => ?_)
    refine Finset.prod_congr rfl fun i _ => congrArg (windowRecord K) (funext fun p => ?_)
    rw [h7 (i, p)]
  · have h1 := lintegral_iSup_exp_increment_pow_ne_top (hT0 i) (a i) n
    have h2 (r : UnitTime) : offset K (Fin.last K, r) = (r : ℚ) := by simp [offset]
    simpa only [h2] using h1
  · filter_upwards [hNr.eventually_ge_atTop 1] with n h2
    exact closing_coefficients hP0 h2

end HearingTetrahedra.BridgeGerm
