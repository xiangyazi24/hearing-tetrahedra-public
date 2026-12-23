import HearingTetrahedra.LowContactFormula.BlockBounds

/-!
# The sum over the relative places of a block

The sum of the window records over all relative places of a block is the record moment
of the two-sided path, up to an error exponentially small in the window.  The rate is
independent of the margin of the drift; the margin enters only through a power.
-/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm GermFormula.BlockAmplitude

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem lineCell_ne_zero (b : I → V) (w : V) (i : I) (j : ℤ) (z : TwoPaths V) :
    lineCell b w i j z ≠ 0 := by
  rw [lineCell_eq]
  refine (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    (le_iSup (fun q : UnitTime => ENNReal.ofReal (Real.exp ⟪b i, GermFormula.BlockAmplitude.value ((2 : ℝ) •
      (w + ∑ l, b l)) ((2 : ℝ) • w) ((j : ℚ) + q) z⟫)) ⟨0, le_rfl, one_pos⟩)).ne'

omit [DecidableEq I] in
theorem measurable_fullRecord (b : I → V) (w : V) (i : I) (j : ℤ) :
    Measurable fun z => fullRecord (fun j => lineCell b w i j z) j :=
  (measurable_lineCell b w i j).sub (Measurable.iSup fun _ => measurable_lineCell b w i _)

/-- Pinned relative places. -/
abbrev Pinned (p : I) : Type _ := {g : I → ℤ // g p = 0}

instance (p : I) : Countable (Pinned p) := by
  have := Finite.to_countable (α := I)
  infer_instance

/-- The full record moment at a relative placement. -/
def fullTerm (b : I → V) (w : V) (g : I → ℤ) : ℝ≥0∞ :=
  ∫⁻ z, ∏ i, fullRecord (fun j => lineCell b w i j z) (g i) ∂twoPathLaw V

/-- The hypotheses on the drift: critical, with margin `μ` for every proper set of labels. -/
def StrictDrift (b : I → V) (w : V) (μ : ℝ) : Prop :=
  subsetExponent b w univ = 0 ∧
    ∀ J : Finset I, J.Nonempty → J ≠ univ → subsetExponent b w J ≤ -μ

/-- A geometric series with a positive rate has a finite sum. -/
theorem tsum_exp_ne_top {c : ℝ} (hc : 0 < c) (s : ℕ) :
    ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(((m + s : ℕ) : ℝ) * c))) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∑' m : ℕ, ENNReal.ofReal (Real.exp (-c)) ^ m) ?_
    (ENNReal.tsum_le_tsum fun m => ?_)
  · rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ?_).ne'
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (Real.exp_lt_one_iff.mpr (by linarith))
  · rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    push_cast
    have := mul_nonneg s.cast_nonneg (α := ℝ) hc.le
    nlinarith

/-- **The record moment as a sum over relative places.** -/
theorem blockMoment_eq_tsum (p : I) {b : I → V} (hb : ∀ i, b i ≠ 0) {w : V} {μ : ℝ} (hμ : 0 ≤ μ)
    (hw : StrictDrift b w μ) :
    blockMoment univ p b 1 ((2 : ℝ) • (w + ∑ i, b i)) ((2 : ℝ) • w) =
      ∑' g : Pinned p, fullTerm b w g.1 := by
  borelize V
  obtain ⟨C, hC, h⟩ := exists_line_bounds p b ‖w‖
  have h1 := (h w le_rfl hw.1 μ hμ hw.2 (fun _ => 0) rfl).2
  -- every label is small at early times
  have h2 (i : I) : ∀ᵐ z ∂twoPathLaw V,
      ∑' k : ℕ, min (lineCell b w i 0 z) (lineCell b w i (-1 - k) z) ≠ ⊤ := by
    have hm (k : ℕ) : Measurable fun z => min (lineCell b w i 0 z) (lineCell b w i (-1 - k) z) :=
      (measurable_lineCell _ _ _ _).min (measurable_lineCell _ _ _ _)
    have hr : Measurable fun z => ∏ l ∈ univ.erase i, lineCell b w l 0 z :=
      Finset.measurable_fun_prod _ fun l _ => measurable_lineCell _ _ _ _
    have hmr (k : ℕ) : Measurable fun z => min (lineCell b w i 0 z) (lineCell b w i (-1 - k) z) *
        ∏ l ∈ univ.erase i, lineCell b w l 0 z := (hm k).mul hr
    have h3 : ∫⁻ z, ∑' k : ℕ, min (lineCell b w i 0 z) (lineCell b w i (-1 - k) z) *
        ∏ l ∈ univ.erase i, lineCell b w l 0 z ∂twoPathLaw V ≠ ⊤ := by
      rw [lintegral_tsum fun k => (hmr k).aemeasurable]
      have hc : 0 < ‖b i‖ ^ 2 / 4 := by
        have := norm_pos_iff.mpr (hb i)
        positivity
      refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal
        (Real.exp (-(((k + 1 : ℕ) : ℝ) * (‖b i‖ ^ 2 / 4)))) *
          (C * ∏ i : I, placeWeight I μ 0)) ?_ (ENNReal.tsum_le_tsum fun k => ?_)
      · rw [ENNReal.tsum_mul_right]
        exact ENNReal.mul_ne_top (tsum_exp_ne_top hc 1)
          (ENNReal.mul_ne_top hC (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top))
      · have h4 := h1 i (k + 1)
        have h5 : (0 : ℤ) - ((k + 1 : ℕ) : ℤ) = -1 - k := by push_cast; ring
        rw [h5] at h4
        refine h4.trans (le_of_eq ?_)
        rw [mul_left_comm, mul_div_assoc]
    filter_upwards [ae_lt_top (Measurable.tsum hmr) h3] with z h4 h5
    rw [ENNReal.tsum_mul_right, h5, ENNReal.top_mul
      (Finset.prod_ne_zero_iff.mpr fun l _ => lineCell_ne_zero _ _ _ _ _)] at h4
    exact lt_irrefl _ h4
  simp only [fullTerm]
  rw [← lintegral_tsum fun g => (Finset.measurable_fun_prod _ fun i _ =>
    measurable_fullRecord b w i (g.1 i)).aemeasurable, blockMoment]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pivot_eq b w p, ae_all_iff.mpr h2] with z h3 h4
  rw [h3, tsum_pinned p fun i n => fullRecord (fun j => lineCell b w i j z) n]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsum_fullRecord _ (lineCell_ne_zero b w i 0 z) (h4 i), iSup_lineCell]

/-- The extended moment at a relative placement. -/
def windowTerm (K : ℕ) (b : I → V) (w : V) (g : I → ℤ) : ℝ≥0∞ :=
  ∫⁻ z, ∏ i, lineRecord K (fun j => lineCell b w i j z) (g i) ∂twoPathLaw V

omit [DecidableEq I] in
theorem windowTerm_eq {b : I → V} {w : V} (hcrit : subsetExponent b w univ = 0) (K : ℕ)
    (g : I → ℤ) : placedMoment K b w (anchors K g) = windowTerm K b w g := by
  rw [placedMoment_line hcrit (le_anchors K g) (K + ∑ j, (g j).natAbs), windowTerm]
  refine lintegral_congr fun z => Finset.prod_congr rfl fun i _ => ?_
  congr 1
  rw [anchors_cast]
  push_cast
  ring

omit [DecidableEq I] in
theorem fullTerm_le_windowTerm (K : ℕ) (b : I → V) (w : V) (g : I → ℤ) :
    fullTerm b w g ≤ windowTerm K b w g :=
  lintegral_mono fun _ => Finset.prod_le_prod' fun _ _ => fullRecord_le_lineRecord _ _ _

/-- **The window error, summed over all relative places.** -/
theorem exists_window_error (p : I) {b : I → V} (hb : ∀ i, b i ≠ 0) (W : ℝ) :
    ∃ (C : ℝ≥0∞) (c : ℝ), C ≠ ⊤ ∧ 0 < c ∧ ∀ w : V, ‖w‖ ≤ W → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
      StrictDrift b w μ →
        ∑' g : Pinned p, fullTerm b w g.1 ≤ C * ENNReal.ofReal (1 / μ) ^ Fintype.card I ∧
        ∀ K : ℕ, ∑' g : Pinned p, windowTerm K b w g.1 ≤ ∑' g : Pinned p, fullTerm b w g.1 +
          C * ENNReal.ofReal (1 / μ) ^ Fintype.card I * ENNReal.ofReal (Real.exp (-(c * K))) := by
  obtain ⟨C, hC, h⟩ := exists_line_bounds p b W
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image univ (fun i => ‖b i‖ ^ 2 / 4) ⟨p, mem_univ p⟩
  set c := ‖b i₀‖ ^ 2 / 4
  have hc : 0 < c := by
    have := norm_pos_iff.mpr (hb i₀)
    positivity
  let D : ℝ≥0∞ := ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(((m + 0 : ℕ) : ℝ) * c)))
  have hD : D ≠ ⊤ := tsum_exp_ne_top hc 0
  let A : ℝ≥0∞ := ENNReal.ofReal (8 * Fintype.card I) ^ Fintype.card I
  have hA : A ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- the total weight
  have hweight {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
      ∑' g : Pinned p, ∏ i, placeWeight I μ (g.1 i) ≤ A * ENNReal.ofReal (1 / μ) ^ Fintype.card I
          := by
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun g : I → ℤ => ∏ i, placeWeight I μ (g i)).trans ?_
    rw [tsum_prod_apply fun (_ : I) n => placeWeight I μ n, Finset.prod_const, card_univ, ← mul_pow,
      ← ENNReal.ofReal_mul (by positivity), mul_one_div]
    exact pow_le_pow_left' (tsum_placeWeight_le p hμ hμ1) _
  refine ⟨C * A + Fintype.card I * D * C * A, c, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hC hA,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hD) hC)
      hA⟩, hc, fun w hw μ hμ hμ1 hs => ⟨?_, fun K => ?_⟩⟩
  · have h1 (g : Pinned p) : fullTerm b w g.1 ≤ C * ∏ i, placeWeight I μ (g.1 i) :=
      (lintegral_mono fun z => Finset.prod_le_prod' fun i _ => fullRecord_le _ _).trans
        (h w hw hs.1 μ hμ.le hs.2 g.1 g.2).1
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left]
    calc _ ≤ C * (A * ENNReal.ofReal (1 / μ) ^ Fintype.card I) :=
        mul_le_mul_right (hweight hμ hμ1) _
      _ = C * A * ENNReal.ofReal (1 / μ) ^ Fintype.card I := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_left le_self_add _
  · have h1 (g : Pinned p) : windowTerm K b w g.1 ≤ fullTerm b w g.1 +
        Fintype.card I * D * C * ENNReal.ofReal (Real.exp (-(c * K))) *
          ∏ i, placeWeight I μ (g.1 i) := by
      let x : I → ℤ → TwoPaths V → ℝ≥0∞ := fun i j z => lineCell b w i j z
      have hxm (i : I) (j : ℤ) : Measurable (x i j) := measurable_lineCell _ _ _ _
      have hpm (i : I) : Measurable fun z => ∏ l ∈ univ.erase i, x l (g.1 l) z :=
        Finset.measurable_fun_prod _ fun l _ => hxm _ _
      have hmm (i : I) (k : ℕ) : Measurable fun z =>
          min (x i (g.1 i) z) (x i (g.1 i - K - 1 - k) z) := (hxm _ _).min (hxm _ _)
      have hmp (i : I) (k : ℕ) : Measurable fun z => min (x i (g.1 i) z)
          (x i (g.1 i - K - 1 - k) z) * ∏ l ∈ univ.erase i, x l (g.1 l) z := (hmm i k).mul (hpm i)
      have hmt (i : I) : Measurable fun z => (∑' k : ℕ, min (x i (g.1 i) z)
          (x i (g.1 i - K - 1 - k) z)) * ∏ l ∈ univ.erase i, x l (g.1 l) z :=
        (Measurable.tsum fun k => hmm i k).mul (hpm i)
      have h2 (z : TwoPaths V) : ∏ i, lineRecord K (fun j => x i j z) (g.1 i) ≤
          ∏ i, fullRecord (fun j => x i j z) (g.1 i) +
            ∑ i, (∑' k : ℕ, min (x i (g.1 i) z) (x i (g.1 i - K - 1 - k) z)) *
              ∏ l ∈ univ.erase i, x l (g.1 l) z :=
        prod_le_prod_add univ (fun i => lineRecord_le_add K _ _) (fun i => lineRecord_le _ _ _)
          fun i => fullRecord_le _ _
      have h3 (i : I) : ∫⁻ z, (∑' k : ℕ, min (x i (g.1 i) z) (x i (g.1 i - K - 1 - k) z)) *
          ∏ l ∈ univ.erase i, x l (g.1 l) z ∂twoPathLaw V ≤
            D * C * ENNReal.ofReal (Real.exp (-(c * K))) * ∏ i, placeWeight I μ (g.1 i) := by
        simp_rw [← ENNReal.tsum_mul_right]
        rw [lintegral_tsum fun k => (hmp i k).aemeasurable]
        have h4 (k : ℕ) : ∫⁻ z, min (x i (g.1 i) z) (x i (g.1 i - K - 1 - k) z) *
            ∏ l ∈ univ.erase i, x l (g.1 l) z ∂twoPathLaw V ≤
              ENNReal.ofReal (Real.exp (-(((k + 0 : ℕ) : ℝ) * c))) *
                (C * ENNReal.ofReal (Real.exp (-(c * K))) * ∏ i, placeWeight I μ (g.1 i)) := by
          have h5 := (h w hw hs.1 μ hμ.le hs.2 g.1 g.2).2 i (K + 1 + k)
          have h6 : g.1 i - ((K + 1 + k : ℕ) : ℤ) = g.1 i - K - 1 - k := by push_cast; ring
          rw [h6] at h5
          refine h5.trans ?_
          have h7 : ENNReal.ofReal (Real.exp (-(((K + 1 + k : ℕ) : ℝ) * ‖b i‖ ^ 2 / 4))) ≤
              ENNReal.ofReal (Real.exp (-(((k + 0 : ℕ) : ℝ) * c))) *
                ENNReal.ofReal (Real.exp (-(c * K))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have h8 : c ≤ ‖b i‖ ^ 2 / 4 := hi₀ i (mem_univ i)
            have h9 : (0 : ℝ) ≤ ((K + 1 + k : ℕ) : ℝ) := Nat.cast_nonneg _
            have h10 := mul_le_mul_of_nonneg_left h8 h9
            push_cast at h10 ⊢
            linarith
          calc _ ≤ C * ((ENNReal.ofReal (Real.exp (-(((k + 0 : ℕ) : ℝ) * c))) *
                ENNReal.ofReal (Real.exp (-(c * K)))) * ∏ i, placeWeight I μ (g.1 i)) :=
                mul_le_mul_right (mul_le_mul_left h7 _) _
            _ = _ := by ring
        refine (ENNReal.tsum_le_tsum h4).trans (le_of_eq ?_)
        rw [ENNReal.tsum_mul_right]
        simp only [D]
        ring
      refine (lintegral_mono h2).trans ?_
      rw [lintegral_add_left (Finset.measurable_fun_prod _ fun i _ =>
        measurable_fullRecord b w i (g.1 i)), lintegral_finsetSum _ fun i _ =>
          hmt i]
      refine add_le_add le_rfl ((Finset.sum_le_sum fun i _ => h3 i).trans (le_of_eq ?_))
      rw [Finset.sum_const, card_univ, nsmul_eq_mul]
      ring
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    refine add_le_add le_rfl ?_
    calc _ ≤ Fintype.card I * D * C * ENNReal.ofReal (Real.exp (-(c * K))) *
          (A * ENNReal.ofReal (1 / μ) ^ Fintype.card I) := mul_le_mul_right (hweight hμ hμ1) _
      _ = Fintype.card I * D * C * A * ENNReal.ofReal (1 / μ) ^ Fintype.card I *
          ENNReal.ofReal (Real.exp (-(c * K))) := by ring
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left le_add_self _) _

/-- **The sum over the relative places of a block.** -/
theorem exists_blockSum_error (p : I) {b : I → V} (hb : ∀ i, b i ≠ 0) (W : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ w : V, ‖w‖ ≤ W → subsetExponent b w univ = 0 →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
        (∀ J : Finset I, J.Nonempty → J ≠ univ → subsetExponent b w J ≤ -μ) →
        blockMoment univ p b 1 ((2 : ℝ) • (w + ∑ i, b i)) ((2 : ℝ) • w) ≠ ⊤ ∧
        ∀ K : ℕ, Summable (fun g : {g : I → ℤ // g p = 0} => blockTerm K b w g) ∧
          μ ^ Fintype.card I * |∑' g : {g : I → ℤ // g p = 0}, blockTerm K b w g -
            (blockMoment univ p b 1 ((2 : ℝ) • (w + ∑ i, b i)) ((2 : ℝ) • w)).toReal| ≤
              C * Real.exp (-(c * K)) := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_window_error p hb W
  refine ⟨C.toReal, c, ENNReal.toReal_nonneg, hc, fun w hw hcrit μ hμ hμ1 hJ => ?_⟩
  have hs : StrictDrift b w μ := ⟨hcrit, hJ⟩
  obtain ⟨h1, h2⟩ := h w hw μ hμ hμ1 hs
  rw [blockMoment_eq_tsum p hb hμ.le hs]
  set B := ∑' g : Pinned p, fullTerm b w g.1
  have hP : ENNReal.ofReal (1 / μ) ^ Fintype.card I ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hB : B ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hP) h1
  refine ⟨hB, fun K => ?_⟩
  set E := C * ENNReal.ofReal (1 / μ) ^ Fintype.card I * ENNReal.ofReal (Real.exp (-(c * K)))
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hP) ENNReal.ofReal_ne_top
  have h3 := h2 K
  set A := ∑' g : Pinned p, windowTerm K b w g.1
  have hA : A ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hB, hE⟩) h3
  have h4 : B ≤ A := ENNReal.tsum_le_tsum fun g => fullTerm_le_windowTerm K b w g.1
  have hterm (g : Pinned p) : blockTerm K b w g.1 = (windowTerm K b w g.1).toReal := by
    rw [blockTerm_eq_toReal, windowTerm_eq hcrit]
  have h5 : ∑' g : Pinned p, blockTerm K b w g.1 = A.toReal := by
    rw [ENNReal.tsum_toReal_eq fun g => ENNReal.ne_top_of_tsum_ne_top hA g]
    exact tsum_congr hterm
  refine ⟨(ENNReal.summable_toReal hA).congr fun g => (hterm g).symm, ?_⟩
  have h6 : A.toReal ≤ B.toReal + E.toReal := by
    rw [← ENNReal.toReal_add hB hE]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB, hE⟩) h3
  have h7 : B.toReal ≤ A.toReal := ENNReal.toReal_mono hA h4
  have h8 : μ ^ Fintype.card I * E.toReal = C.toReal * Real.exp (-(c * K)) := by
    simp only [E]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (by positivity), one_div,
      inv_pow]
    have h9 : μ ^ Fintype.card I ≠ 0 := by positivity
    field_simp
  rw [← h8]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change |∑' g : Pinned p, blockTerm K b w g.1 - B.toReal| ≤ _
  rw [h5, abs_of_nonneg (by linarith)]
  linarith

/-- **Two labels**, summed over the signed distance. -/
theorem exists_pairSum_error {b : Fin 2 → V} (hb : ∀ i, b i ≠ 0) (W : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ w : V, ‖w‖ ≤ W → subsetExponent b w univ = 0 →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → (∀ i, 2 * ⟪w, b i⟫ + ‖b i‖ ^ 2 ≤ -μ) →
        blockMoment univ 0 b 1 ((2 : ℝ) • (w + ∑ i, b i)) ((2 : ℝ) • w) ≠ ⊤ ∧
        ∀ K : ℕ, Summable (fun n : ℤ => blockTerm K b w ![0, n]) ∧
          μ ^ 2 * |∑' n : ℤ, blockTerm K b w ![0, n] -
            (blockMoment univ 0 b 1 ((2 : ℝ) • (w + ∑ i, b i)) ((2 : ℝ) • w)).toReal| ≤
              C * Real.exp (-(c * K)) := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_blockSum_error (0 : Fin 2) hb W
  refine ⟨C, c, hC, hc, fun w hw hcrit μ hμ hμ1 hJ => ?_⟩
  have h1 : ∀ J : Finset (Fin 2), J.Nonempty → J ≠ univ → ∃ i, J = {i} := by decide
  obtain ⟨h2, h3⟩ := h w hw hcrit μ hμ hμ1 fun J hJ1 hJ2 => by
    obtain ⟨i, rfl⟩ := h1 J hJ1 hJ2
    rw [subsetExponent, Finset.sum_singleton]
    exact hJ i
  refine ⟨h2, fun K => ?_⟩
  let e : ℤ ≃ {g : Fin 2 → ℤ // g 0 = 0} :=
    { toFun := fun n => ⟨![0, n], rfl⟩
      invFun := fun g => g.1 1
      left_inv := fun n => rfl
      right_inv := fun g => Subtype.ext (funext fun i => by
        fin_cases i
        · exact g.2.symm
        · rfl) }
  obtain ⟨h4, h5⟩ := h3 K
  rw [← e.tsum_eq, Fintype.card_fin] at h5
  exact ⟨(e.summable_iff (f := fun g : {g : Fin 2 → ℤ // g 0 = 0} => blockTerm K b w g)).mpr h4, h5⟩

end HearingTetrahedra.LowContactFormula
