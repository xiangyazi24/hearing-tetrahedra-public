import HearingTetrahedra.BridgeGerm.PathMoment

/-!
# Exponential moments of unit cells of a long bridge

The supremum over a unit time interval of the exponential of a projected motion, with an arbitrary
bridge correction, has finite moments bounded in terms of the direction alone.  The same holds for
finite products of such suprema.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The exponential moment of a Gaussian value. -/
theorem lintegral_exp_noise {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (h : H) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (noise b h ω)) ∂coordLaw ι =
      ENNReal.ofReal (Real.exp (‖h‖ ^ 2 / 2)) := by
  have h1 := lintegral_exp_noise_mul b h (fun _ : Unit => h) (F := fun _ => 1) measurable_const
  simpa using h1

/-- Every exponential moment of a projected maximum of the unit bridge is finite. -/
theorem lintegral_exp_mul_lineMax_lt_top (a : V) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * lineMax a ω)) ∂bridgeProb V < ⊤ := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [lineMax_zero]
  obtain ⟨u, hu, ha⟩ := exists_unit_smul h0
  have h1 : Integrable (fun ω => Real.exp (r * ‖a‖ * lineMax u ω)) (bridgeProb V) := by
    refine integrable_exp_of_tail (measurable_lineMax u) (lineMax_nonneg u) one_pos zero_le_one
      (fun s hs => ?_) (by positivity)
    have h2 := measure_lineMax_gt hu hs
    rw [← ENNReal.ofReal_toReal (measure_ne_top (bridgeProb V) {ω | s < lineMax u ω})]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_mul, one_mul]
    exact h2.le
  have h2 (ω : BridgeSpace V) : r * lineMax a ω = r * ‖a‖ * lineMax u ω := by
    conv_lhs => rw [ha, lineMax_smul (norm_nonneg a)]
    ring
  simp_rw [h2]
  exact h1.lintegral_lt_top

/-- A product of finitely many numbers is at most one plus the sum of their powers. -/
theorem prod_le_one_add_sum_pow {L : Type*} [Fintype L] (y : L → ℝ≥0∞) :
    ∏ l, y l ≤ 1 + ∑ l, y l ^ Fintype.card L := by
  classical
  rcases isEmpty_or_nonempty L with h | h
  · simp
  obtain ⟨m, hm⟩ := Finite.exists_max y
  calc ∏ l, y l ≤ ∏ _l : L, y m := Finset.prod_le_prod' fun l _ => hm l
    _ = y m ^ Fintype.card L := by rw [Finset.prod_const, Finset.card_univ]
    _ ≤ ∑ l, y l ^ Fintype.card L :=
        Finset.single_le_sum (f := fun l => y l ^ Fintype.card L) (fun _ _ => zero_le)
          (Finset.mem_univ m)
    _ ≤ _ := le_add_self

/-- The exponential moment of the supremum of a unit piece of motion, with any bridge correction,
is bounded in terms of the direction only. -/
theorem exists_lintegral_iSup_exp_noise_le (x : V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ρ : ℝ) (k : UnitTime → TimeSpace V), 0 ≤ ρ → ρ ≤ 1 →
      (∀ p q : UnitTime, ⟪k p, k q⟫ =
        2 * (min ((p : ℚ) : ℝ) (q : ℚ) - ρ * ((p : ℚ) * (q : ℚ))) * ⟪x, x⟫) →
      ∫⁻ ω, ⨆ q, ENNReal.ofReal (Real.exp (noise (timeBasis V) (k q) ω)) ∂bridgeProb V ≤ C := by
  let Z : BridgeSpace V → ℝ := noise (timeBasis V) ((2 : ℝ) • increment 1 0 x)
  let Z' : BridgeSpace V → ℝ := noise (timeBasis V) ((-2 : ℝ) • increment 1 0 x)
  let C : ℝ≥0∞ := ∫⁻ ω, (ENNReal.ofReal (Real.exp (2 * lineMax x ω)) +
    (ENNReal.ofReal (Real.exp (Z ω)) + ENNReal.ofReal (Real.exp (Z' ω)))) ∂bridgeProb V
  refine ⟨C, ?_, fun ρ k hρ0 hρ1 hk => ?_⟩
  · have hZ : Measurable Z := measurable_noise _ _
    have hZ' : Measurable Z' := measurable_noise _ _
    simp only [C]
    rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
    refine ENNReal.add_ne_top.mpr ⟨(lintegral_exp_mul_lineMax_lt_top x zero_le_two).ne,
      ENNReal.add_ne_top.mpr ⟨?_, ?_⟩⟩
    · exact (lintegral_exp_noise (timeBasis V) _).trans_ne ENNReal.ofReal_ne_top
    · exact (lintegral_exp_noise (timeBasis V) _).trans_ne ENNReal.ofReal_ne_top
  have hq0 (q : UnitTime) : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2.1
  have hq1 (q : UnitTime) : ((q : ℚ) : ℝ) < 1 := by exact_mod_cast q.2.2
  let κ : ℝ := √(1 - ρ)
  have hκ2 : κ * κ = 1 - ρ := Real.mul_self_sqrt (by linarith)
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ1 : κ ≤ 1 := by nlinarith
  let F : (UnitTime → ℝ) → ℝ≥0∞ := fun y => ⨆ q, ENNReal.ofReal (Real.exp (y q))
  have hF : Measurable F := Measurable.iSup fun q => by fun_prop
  have h1 (q : UnitTime) : ⟪pathVector 1 (q : ℚ) x, increment 1 0 x⟫ = 0 := by
    rw [pathVector, inner_sub_left, real_inner_smul_left,
      inner_increment (hq0 q) le_rfl zero_le_one le_rfl,
      inner_increment zero_le_one le_rfl zero_le_one le_rfl, min_eq_left (hq1 q).le,
      min_eq_right (hq0 q)]
    simp only [min_self, min_eq_right (zero_le_one' ℝ), min_eq_left (zero_le_one' ℝ)]
    ring
  have hlaw := lintegral_noise_family_eq (timeBasis V) (timeBasis V) k
    (fun q => pathVector 1 (q : ℚ) x + ((q : ℚ) * κ) • increment 1 0 x)
    (fun p q => by
      rw [hk, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_comm (pathVector 1 (q : ℚ) x) (increment 1 0 x), h1 p, h1 q, real_inner_smul_right,
        inner_pathVector one_pos ⟨hq0 p, (hq1 p).le⟩ ⟨hq0 q, (hq1 q).le⟩,
        inner_increment zero_le_one le_rfl zero_le_one le_rfl]
      simp only [min_self, min_eq_right (zero_le_one' ℝ), min_eq_left (zero_le_one' ℝ)]
      linear_combination (-2 * (p : ℚ) * (q : ℚ) * ⟪x, x⟫) * hκ2) hF
  refine hlaw.trans_le ?_
  refine lintegral_mono_ae ?_
  have h2 : ∀ᵐ ω ∂bridgeProb V, ∀ q : UnitTime, value 1 x (q : ℚ) ω ≤ lineMax x ω :=
    ae_all_iff.mpr fun q => ae_value_le_lineMax x ⟨hq0 q, hq1 q⟩
  have h3 : ∀ᵐ ω ∂bridgeProb V, ∀ q : UnitTime, noise (timeBasis V)
      (pathVector 1 (q : ℚ) x + ((q : ℚ) * κ) • increment 1 0 x) ω =
        value 1 x (q : ℚ) ω + (q : ℚ) * κ * noise (timeBasis V) (increment 1 0 x) ω := by
    refine ae_all_iff.mpr fun q => ?_
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (noise (timeBasis V) (pathVector 1 (q : ℚ) x))
      (((q : ℚ) * κ : ℝ) • noise (timeBasis V) (increment 1 0 x)),
      Lp.coeFn_smul ((q : ℚ) * κ : ℝ) (noise (timeBasis V) (increment 1 0 x))] with ω h4 h5
    rw [h4, Pi.add_apply, h5, Pi.smul_apply, smul_eq_mul, value]
  have h4 (r : ℝ) : ∀ᵐ ω ∂bridgeProb V, noise (timeBasis V) (r • increment 1 0 x) ω =
      r * noise (timeBasis V) (increment 1 0 x) ω := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul r (noise (timeBasis V) (increment 1 0 x))] with ω h
    rw [h, Pi.smul_apply, smul_eq_mul]
  filter_upwards [h2, h3, h4 2, h4 (-2)] with ω h5 h6 h7 h8
  set z := noise (timeBasis V) (increment 1 0 x) ω
  refine iSup_le fun q => ?_
  beta_reduce
  rw [h6]
  have hqκ : |(q : ℚ) * κ * z| ≤ |z| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hq0 q) hκ0)]
    have : (q : ℚ) * κ ≤ (1 : ℝ) := mul_le_one₀ (hq1 q).le hκ0 hκ1
    exact mul_le_of_le_one_left (abs_nonneg _) this
  have h9 : value 1 x (q : ℚ) ω + (q : ℚ) * κ * z ≤ lineMax x ω + |z| :=
    add_le_add (h5 q) ((le_abs_self _).trans hqκ)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change _ ≤ _ + (Real.exp (noise (timeBasis V) ((2 : ℝ) • increment 1 0 x) ω) +
    Real.exp (noise (timeBasis V) ((-2 : ℝ) • increment 1 0 x) ω))
  rw [h7, h8]
  rcases le_total (lineMax x ω) |z| with h | h
  · have h10 : Real.exp (value 1 x (q : ℚ) ω + (q : ℚ) * κ * z) ≤ Real.exp (2 * |z|) :=
      Real.exp_le_exp.mpr (by linarith)
    rcases abs_cases z with ⟨h11, _⟩ | ⟨h11, _⟩
    · rw [h11] at h10
      linarith [Real.exp_pos (2 * lineMax x ω), Real.exp_pos (-2 * z)]
    · rw [h11, mul_neg, ← neg_mul] at h10
      linarith [Real.exp_pos (2 * lineMax x ω), Real.exp_pos (2 * z)]
  · have h10 : Real.exp (value 1 x (q : ℚ) ω + (q : ℚ) * κ * z) ≤
        Real.exp (2 * lineMax x ω) := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_pos (2 * z), Real.exp_pos (-2 * z)]

/-- The expected product of finitely many such suprema is bounded in terms of the directions. -/
theorem exists_lintegral_prod_iSup_exp_noise_le {L : Type*} [Fintype L] (c : L → V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ρ : ℝ) (k : L → UnitTime → TimeSpace V), 0 ≤ ρ → ρ ≤ 1 →
      (∀ l, ∀ p q : UnitTime, ⟪k l p, k l q⟫ =
        2 * (min ((p : ℚ) : ℝ) (q : ℚ) - ρ * ((p : ℚ) * (q : ℚ))) * ⟪c l, c l⟫) →
      ∫⁻ ω, ∏ l, ⨆ q, ENNReal.ofReal (Real.exp (noise (timeBasis V) (k l q) ω)) ∂bridgeProb V ≤
        C := by
  let n := Fintype.card L
  choose D hD hDle using fun l => exists_lintegral_iSup_exp_noise_le ((n : ℝ) • c l)
  refine ⟨1 + ∑ l, D l, ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.sum_ne_top.mpr fun l _ => hD l⟩, fun ρ k hρ0 hρ1 hk => ?_⟩
  let G : L → BridgeSpace V → ℝ≥0∞ := fun l ω => ⨆ q : UnitTime, ENNReal.ofReal
    (Real.exp (noise (timeBasis V) ((n : ℝ) • k l q) ω))
  have hG (l : L) : Measurable (G l) := Measurable.iSup fun q =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_noise _ _))
  have hsm : ∀ᵐ ω ∂bridgeProb V, ∀ (l : L) (q : UnitTime),
      noise (timeBasis V) ((n : ℝ) • k l q) ω = n * noise (timeBasis V) (k l q) ω := by
    refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun q => ?_
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (n : ℝ) (noise (timeBasis V) (k l q))] with ω h
    rw [h, Pi.smul_apply, smul_eq_mul]
  calc _ ≤ ∫⁻ ω, (1 + ∑ l, G l ω) ∂bridgeProb V := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsm] with ω h1
        refine (prod_le_one_add_sum_pow _).trans (add_le_add le_rfl (Finset.sum_le_sum fun l _ => ?_))
        change _ ^ n ≤ _
        rw [ENNReal.iSup_pow]
        refine iSup_mono fun q => ?_
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, h1 l q]
    _ = 1 + ∑ l, ∫⁻ ω, G l ω ∂bridgeProb V := by
        rw [lintegral_add_left measurable_const, lintegral_finsetSum _ fun l _ => hG l]
        simp
    _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun l _ => hDle l ρ _ hρ0 hρ1 fun p q => by
        rw [real_inner_smul_left, real_inner_smul_right, hk, real_inner_smul_left,
          real_inner_smul_right]
        ring)

end HearingTetrahedra.BridgeGerm
