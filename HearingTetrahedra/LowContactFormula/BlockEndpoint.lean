import HearingTetrahedra.LowContactFormula.BlockTwoSided

/-!
# Endpoints of the unit cell

The suprema over half-open and closed intervals of rational times agree almost
surely, and the suprema over all times are suprema of cells.
-/

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm GermFormula.BlockAmplitude

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Values of the motion along a convergent sequence of times converge almost surely along a
subsequence. -/
theorem exists_motion_tendsto (x : V) {t : ℝ} (ht : 0 ≤ t) {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k)
    (h : Tendsto s atTop (𝓝 t)) : ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂bridgeProb V,
      Tendsto (fun k => ⟪x, motion (s (ns k)) ω⟫) atTop (𝓝 ⟪x, motion t ω⟫) := by
  have h1 : Tendsto (fun k => increment (s k) 0 x) atTop (𝓝 (increment t 0 x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 (k : ℕ) : ‖increment (s k) 0 x - increment t 0 x‖ = √(2 * |s k - t| * ‖x‖ ^ 2) := by
      rw [increment_sub_start, ← Real.sqrt_sq (norm_nonneg (increment (s k) t x)),
        ← real_inner_self_eq_norm_sq, inner_increment (hs k) ht (hs k) ht,
        real_inner_self_eq_norm_sq, min_self, min_self]
      congr 2
      rcases le_total (s k) t with h | h
      · rw [min_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
        ring
    simp_rw [h2]
    have h3 : Tendsto (fun k => √(2 * |s k - t| * ‖x‖ ^ 2)) atTop (𝓝 √(2 * |t - t| * ‖x‖ ^ 2)) :=
      (Real.continuous_sqrt.tendsto _).comp
        (((h.sub_const t).abs.const_mul 2).mul_const (‖x‖ ^ 2))
    simpa using h3
  have h2 := ((noise (timeBasis V)).continuous.tendsto _).comp h1
  obtain ⟨ns, hns, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  have h4 (t : ℝ) : ∀ᵐ ω ∂bridgeProb V,
      ⟪x, motion t ω⟫ = noise (timeBasis V) (increment t 0 x) ω := by
    filter_upwards [inner_motion_sub t 0 x] with ω h7
    rw [← h7, motion_zero, sub_zero, real_inner_comm]
  filter_upwards [h3, h4 t, ae_all_iff.mpr fun k => h4 (s (ns k))] with ω h5 h6 h7
  simp only [h6, h7]
  exact h5

/-- The value at time one is a limit of earlier values. -/
theorem ae_value_one_le (a vmin vplus : V) : ∀ᵐ z ∂twoPathLaw V,
    ENNReal.ofReal (Real.exp (1 * ⟪a, GermFormula.BlockAmplitude.value vmin vplus 1 z⟫)) ≤
      emax 1 a vmin vplus (Set.Ico 0 1) z := by
  let s : ℕ → ℚ := fun k => 1 - 1 / ((k : ℚ) + 1)
  have hs (k : ℕ) : s k ∈ Set.Ico (0 : ℚ) 1 := by
    have h1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have h2 : 1 / ((k : ℚ) + 1) ≤ 1 := (div_le_one h1).mpr (by linarith [k.cast_nonneg (α := ℚ)])
    have h3 : 0 < 1 / ((k : ℚ) + 1) := by positivity
    constructor <;> simp only [s] <;> linarith
  have hs' : Tendsto (fun k => (s k : ℝ)) atTop (𝓝 1) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    rw [sub_zero] at h1
    refine h1.congr fun k => ?_
    simp [s]
  obtain ⟨ns, hns, h⟩ := exists_motion_tendsto a zero_le_one
    (fun k => by exact_mod_cast (hs k).1) hs'
  have h' := Measure.quasiMeasurePreserving_snd (μ := bridgeProb V) (ν := bridgeProb V) |>.ae h
  filter_upwards [h'] with z h1
  have h2 : Tendsto (fun k => ⟪a, GermFormula.BlockAmplitude.value vmin vplus (s (ns k)) z⟫) atTop
      (𝓝 ⟪a, GermFormula.BlockAmplitude.value vmin vplus 1 z⟫) := by
    have h3 : Tendsto (fun k => ⟪a, motion (s (ns k) : ℝ) z.2⟫ + (s (ns k) : ℝ) * ⟪a, vplus⟫) atTop
        (𝓝 (⟪a, motion 1 z.2⟫ + 1 * ⟪a, vplus⟫)) :=
      h1.add ((hs'.comp hns.tendsto_atTop).mul_const _)
    have h4 (k : ℕ) : ⟪a, GermFormula.BlockAmplitude.value vmin vplus (s (ns k)) z⟫ =
        ⟪a, motion (s (ns k) : ℝ) z.2⟫ + (s (ns k) : ℝ) * ⟪a, vplus⟫ := by
      rw [GermFormula.BlockAmplitude.value, if_neg (not_lt.mpr (hs _).1), inner_add_right,
        real_inner_smul_right]
    have h5 : ⟪a, GermFormula.BlockAmplitude.value vmin vplus 1 z⟫ = ⟪a, motion 1 z.2⟫ + 1 * ⟪a, vplus⟫ := by
      rw [GermFormula.BlockAmplitude.value, if_neg (by norm_num), inner_add_right,
        real_inner_smul_right, Rat.cast_one]
    rw [h5]
    exact h3.congr fun k => (h4 k).symm
  refine le_of_tendsto' (((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp
    (h2.const_mul 1)) fun k => ?_
  exact le_iSup_of_le (⟨s (ns k), hs _⟩ : Set.Ico (0 : ℚ) 1) le_rfl

/-- The value at time zero is a limit of earlier values. -/
theorem ae_value_zero_le (a vmin vplus : V) : ∀ᵐ z ∂twoPathLaw V,
    ENNReal.ofReal (Real.exp (1 * ⟪a, GermFormula.BlockAmplitude.value vmin vplus 0 z⟫)) ≤
      emax 1 a vmin vplus (Set.Iio 0) z := by
  let s : ℕ → ℚ := fun k => 1 / ((k : ℚ) + 1)
  have hs (k : ℕ) : 0 < s k := by positivity
  have hs' : Tendsto (fun k => (s k : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k => ?_
    simp [s]
  obtain ⟨ns, hns, h⟩ := exists_motion_tendsto a le_rfl
    (fun k => by exact_mod_cast (hs k).le) hs'
  have h' := Measure.quasiMeasurePreserving_fst (μ := bridgeProb V) (ν := bridgeProb V) |>.ae h
  filter_upwards [h'] with z h1
  have h2 : Tendsto (fun k => ⟪a, GermFormula.BlockAmplitude.value vmin vplus (-s (ns k)) z⟫) atTop
      (𝓝 ⟪a, GermFormula.BlockAmplitude.value vmin vplus 0 z⟫) := by
    have h3 : Tendsto (fun k => ⟪a, motion (s (ns k) : ℝ) z.1⟫ + -(s (ns k) : ℝ) * ⟪a, vmin⟫) atTop
        (𝓝 (⟪a, motion 0 z.1⟫ + -0 * ⟪a, vmin⟫)) :=
      h1.add ((hs'.comp hns.tendsto_atTop).neg.mul_const _)
    have h4 (k : ℕ) : ⟪a, GermFormula.BlockAmplitude.value vmin vplus (-s (ns k)) z⟫ =
        ⟪a, motion (s (ns k) : ℝ) z.1⟫ + -(s (ns k) : ℝ) * ⟪a, vmin⟫ := by
      rw [GermFormula.BlockAmplitude.value, if_pos (neg_lt_zero.mpr (hs _)), inner_add_right,
        real_inner_smul_right, Rat.cast_neg, neg_neg]
    have h5 : ⟪a, GermFormula.BlockAmplitude.value vmin vplus 0 z⟫ = ⟪a, motion 0 z.1⟫ + -0 * ⟪a, vmin⟫ := by
      rw [GermFormula.BlockAmplitude.value, if_neg (lt_irrefl _), Rat.cast_zero, motion_zero,
        motion_zero]
      simp
    rw [h5]
    exact h3.congr fun k => (h4 k).symm
  refine le_of_tendsto' (((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp
    (h2.const_mul 1)) fun k => ?_
  exact le_iSup_of_le (⟨-s (ns k), neg_lt_zero.mpr (hs _)⟩ : Set.Iio (0 : ℚ)) le_rfl

/-- Adding one time to the set of times. -/
theorem emax_insert (a vmin vplus : V) (T : Set ℚ) (t : ℚ) (z : TwoPaths V) :
    emax 1 a vmin vplus (insert t T) z =
      max (ENNReal.ofReal (Real.exp (1 * ⟪a, GermFormula.BlockAmplitude.value vmin vplus t z⟫))) (emax 1 a vmin vplus T z) :=
          by
  refine le_antisymm (iSup_le fun s => ?_) (max_le ?_ (emax_mono _ _ _ _ (Set.subset_insert _ _) _))
  · rcases s.2 with h | h
    · rw [h]
      exact le_max_left _ _
    · exact le_max_of_le_right (le_iSup_of_le (⟨s.1, h⟩ : T) le_rfl)
  · exact le_iSup_of_le (⟨t, Set.mem_insert _ _⟩ : (insert t T : Set ℚ)) le_rfl

variable {I : Type*} [Fintype I]

/-- The supremum over all times is the supremum of the cells. -/
theorem iSup_lineCell (b : I → V) (w : V) (i : I) (z : TwoPaths V) : ⨆ j, lineCell b w i j z =
    emax 1 (b i) ((2 : ℝ) • (w + ∑ l, b l)) ((2 : ℝ) • w) Set.univ z := by
  refine le_antisymm (iSup_le fun j => emax_mono _ _ _ _ (Set.subset_univ _) _) (iSup_le fun s =>
      ?_)
  exact le_iSup_of_le ⌊s.1⌋ (le_iSup_of_le (⟨s.1, Int.floor_le _, Int.lt_floor_add_one _⟩ :
    Set.Ico ((⌊s.1⌋ : ℤ) : ℚ) (⌊s.1⌋ + 1)) le_rfl)

/-- The supremum over negative times is the supremum of the earlier cells. -/
theorem iSup_lineCell_neg (b : I → V) (w : V) (i : I) (z : TwoPaths V) :
    ⨆ k : ℕ, lineCell b w i (0 - 1 - k) z =
      emax 1 (b i) ((2 : ℝ) • (w + ∑ l, b l)) ((2 : ℝ) • w) (Set.Iio 0) z := by
  refine le_antisymm (iSup_le fun k => emax_mono _ _ _ _ (fun s hs => ?_) _) (iSup_le fun s => ?_)
  · have h1 := hs.2
    push_cast at h1
    have h2 : (0 : ℚ) ≤ k := k.cast_nonneg
    change s < 0
    linarith
  · have h1 : ⌊s.1⌋ < 0 := Int.floor_lt.mpr (by exact_mod_cast s.2)
    refine le_iSup_of_le (-1 - ⌊s.1⌋).toNat ?_
    have h2 : (0 : ℤ) - 1 - ((-1 - ⌊s.1⌋).toNat : ℤ) = ⌊s.1⌋ := by omega
    rw [h2]
    exact le_iSup_of_le (⟨s.1, Int.floor_le _, Int.lt_floor_add_one _⟩ :
      Set.Ico ((⌊s.1⌋ : ℤ) : ℚ) (⌊s.1⌋ + 1)) le_rfl

/-- **The pivot factor is the full record of the cell at zero.** -/
theorem ae_pivot_eq (b : I → V) (w : V) (i : I) : ∀ᵐ z ∂twoPathLaw V,
    emax 1 (b i) ((2 : ℝ) • (w + ∑ l, b l)) ((2 : ℝ) • w) (Set.Icc 0 1) z -
        emax 1 (b i) ((2 : ℝ) • (w + ∑ l, b l)) ((2 : ℝ) • w) (Set.Iic 0) z =
      fullRecord (fun j => lineCell b w i j z) 0 := by
  filter_upwards [ae_value_one_le (b i) ((2 : ℝ) • (w + ∑ l, b l)) ((2 : ℝ) • w),
    ae_value_zero_le (b i) ((2 : ℝ) • (w + ∑ l, b l)) ((2 : ℝ) • w)] with z h1 h2
  have h3 : Set.Icc (0 : ℚ) 1 = insert 1 (Set.Ico 0 1) := by
    rw [Set.Ico_insert_right zero_le_one]
  have h4 : Set.Iic (0 : ℚ) = insert 0 (Set.Iio 0) := by rw [Set.Iio_insert]
  rw [h3, h4, emax_insert, emax_insert, max_eq_right h1, max_eq_right h2, fullRecord,
    iSup_lineCell_neg, lineCell, Int.cast_zero, zero_add]

end HearingTetrahedra.LowContactFormula
