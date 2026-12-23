import HearingTetrahedra.BridgeGerm.ModelMoment
import HearingTetrahedra.LowContactFormula.BlockPath

/-!
# One relative placement of a block

The mean of the window records at given places, times the exponential of the
exponent, is the expected product of local record increments of the drifted path.
At a critical drift it depends only on the relative places.
-/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The mean of the window records at given places, with the exponential of the exponent. -/
def placedMoment (K : ℕ) (b : I → V) (w : V) (S : I → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (placeExponent b w S)) * ∫⁻ ω, shortRecord K b S w ω ∂bridgeProb V

/-- The product of the window records with the drift alone, as a function of Gaussian values. -/
private def driftValue (K : ℕ) (b : I → V) (w : V) (y : I × (Fin (K + 1) × UnitTime) → ℝ) : ℝ≥0∞ :=
  ∏ i, windowRecord K fun p => y (i, p) + 2 * offset K p * ⟪w, b i⟫

omit [FiniteDimensional ℝ V] in
private theorem measurable_driftValue (K : ℕ) (b : I → V) (w : V) :
    Measurable (driftValue K b w) := by
  have := Finite.to_countable (α := I)
  refine Finset.measurable_fun_prod _ fun i _ => (measurable_windowRecord K).comp ?_
  exact measurable_pi_lambda _ fun p => (measurable_pi_apply (i, p)).add_const _

omit [Fintype I] in
private theorem offset_nonneg {K : ℕ} {S : I → ℕ} (hS : ∀ i, K ≤ S i) (i : I)
    (p : Fin (K + 1) × UnitTime) : 0 ≤ (S i : ℝ) + offset K p := by
  have h1 : (K : ℝ) ≤ S i := by exact_mod_cast hS i
  linarith [(offset_bounds p).1]

/-- The placed moment as an exponential moment of the total value. -/
private theorem placedMoment_eq_exp {K : ℕ} (b : I → V) (w : V) {S : I → ℕ} (hS : ∀ i, K ≤ S i) :
    placedMoment K b w S = ENNReal.ofReal (Real.exp (∑ i, 2 * S i * ⟪w, b i⟫)) *
      ∫⁻ ω, ENNReal.ofReal
          (Real.exp (noise (timeBasis V) (∑ i, increment (S i : ℝ) 0 (b i)) ω)) *
        driftValue K b w (fun p => noise (timeBasis V) (shortIncrement K b S p.1 p.2) ω)
          ∂bridgeProb V := by
  have := Finite.to_countable (α := I)
  have h0 := lintegral_exp_noise_mul (timeBasis V) (∑ i, increment (S i : ℝ) 0 (b i))
    (fun p : I × (Fin (K + 1) × UnitTime) => shortIncrement K b S p.1 p.2)
    (measurable_driftValue K b w)
  have hinner (i : I) (p : Fin (K + 1) × UnitTime) :
      ⟪∑ i, increment (S i : ℝ) 0 (b i), shortIncrement K b S i p⟫ =
        meanShift b S i (offset K p) := by
    rw [sum_inner, meanShift]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shortIncrement, inner_increment (Nat.cast_nonneg _) le_rfl (offset_nonneg hS i p)
      (Nat.cast_nonneg _), min_eq_left (offset_nonneg hS i p), min_eq_left (Nat.cast_nonneg (S i)),
      sub_self, sub_zero]
  have h1 (ω : BridgeSpace V) : driftValue K b w (fun p =>
      noise (timeBasis V) (shortIncrement K b S p.1 p.2) ω +
        ⟪∑ i, increment (S i : ℝ) 0 (b i), shortIncrement K b S p.1 p.2⟫) =
          shortRecord K b S w ω := by
    rw [driftValue, shortRecord]
    refine Finset.prod_congr rfl fun i _ => congrArg (windowRecord K) (funext fun p => ?_)
    rw [shortPath, hinner]
  rw [placedMoment, placeExponent_eq, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_assoc]
  refine congrArg _ (Eq.trans (congrArg _ ?_) h0.symm)
  exact (lintegral_congr h1).symm

/-- **The placed moment as a product of local record increments.** -/
theorem placedMoment_eq {K : ℕ} (b : I → V) (w : V) {S : I → ℕ} (hS : ∀ i, K ≤ S i) :
    placedMoment K b w S =
      ∫⁻ ω, ∏ i, localRecord K (fun j => freeCell w (b i) j ω) (S i) ∂bridgeProb V := by
  have := Finite.to_countable (α := I)
  rw [placedMoment_eq_exp b w hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  have h2 : ∀ᵐ ω ∂bridgeProb V, ∀ p : I × (Fin (K + 1) × UnitTime),
      noise (timeBasis V) (shortIncrement K b S p.1 p.2) ω =
        noise (timeBasis V) (increment (S p.1 + offset K p.2) 0 (b p.1)) ω -
          noise (timeBasis V) (increment (S p.1 : ℝ) 0 (b p.1)) ω :=
    ae_all_iff.mpr fun p => by
      rw [shortIncrement, ← increment_sub_start]
      exact noise_sub (timeBasis V) _ _
  filter_upwards [h2, ae_noise_sum (timeBasis V) fun i => increment (S i : ℝ) 0 (b i)] with ω h3 h4
  rw [h4, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← Finset.sum_add_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, driftValue,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [localRecord_eq_lastRecord (hS i), windowRecord, ← lastRecord_mul K ENNReal.ofReal_ne_top]
  refine congrArg (lastRecord K) (funext fun k => ?_)
  rw [freeCell, windowCell, ENNReal.mul_iSup]
  refine iSup_congr fun q => ?_
  have h5 : ((S i - K + k : ℕ) : ℝ) + ((q : ℚ) : ℝ) = S i + offset K (k, q) := by
    simp only [offset]
    rw [Nat.cast_add, Nat.cast_sub (hS i)]
    ring
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, freeValue, h5, h3 (i, (k, q))]
  congr 2
  ring

/-- The expected window records are finite. -/
theorem placedMoment_ne_top (K : ℕ) (b : I → V) (w : V) (S : I → ℕ) :
    placedMoment K b w S ≠ ⊤ := by
  obtain ⟨C, hC, h⟩ := exists_shortRecord_moment b w
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hC
    ((lintegral_mono fun ω => ?_).trans (h K 1 S one_pos)))
  refine le_mul_of_one_le_right (zero_le) ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (Finset.sum_nonneg fun _ _ => by positivity))

omit [FiniteDimensional ℝ V] in
/-- A common shift of all places changes the exponent by a multiple of the exponent of all
labels. -/
theorem placeExponent_add (b : I → V) (w : V) (S : I → ℕ) (c : ℕ) :
    placeExponent b w (fun i => S i + c) = placeExponent b w S + c * subsetExponent b w univ := by
  have h1 : ‖∑ i, b i‖ ^ 2 = ∑ i, ∑ j, ⟪b i, b j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
  have e1 : ∑ i, 2 * ((S i + c : ℕ) : ℝ) * ⟪w, b i⟫ =
      ∑ i, 2 * (S i : ℝ) * ⟪w, b i⟫ + c * (2 * ∑ i, ⟪w, b i⟫) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have e2 : ∑ i, ∑ j, min ((S i + c : ℕ) : ℝ) ((S j + c : ℕ) : ℝ) * ⟪b i, b j⟫ =
      ∑ i, ∑ j, min (S i : ℝ) (S j) * ⟪b i, b j⟫ + c * ∑ i, ∑ j, ⟪b i, b j⟫ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_add, min_add_add_right]
    ring
  rw [placeExponent, placeExponent, subsetExponent, h1, inner_sum, e1, e2]
  ring

/-- The mean of the records is invariant under a common shift of the places. -/
theorem lintegral_shortRecord_shift {K : ℕ} (b : I → V) (w : V) {S : I → ℕ} (hS : ∀ i, K ≤ S i)
    (c : ℕ) : ∫⁻ ω, shortRecord K b (fun i => S i + c) w ω ∂bridgeProb V =
      ∫⁻ ω, shortRecord K b S w ω ∂bridgeProb V := by
  have := Finite.to_countable (α := I)
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hs (i : I) : (0 : ℝ) ≤ S i := Nat.cast_nonneg _
  have hF : Measurable fun y : I × (Fin (K + 1) × UnitTime) → ℝ => ∏ i, windowRecord K fun p =>
      y (i, p) + meanShift b S i (offset K p) + 2 * offset K p * ⟪w, b i⟫ := by
    refine Finset.measurable_fun_prod _ fun i _ => (measurable_windowRecord K).comp ?_
    exact measurable_pi_lambda _ fun p => ((measurable_pi_apply (i, p)).add_const _).add_const _
  have h1 := lintegral_noise_family_eq (timeBasis V) (timeBasis V)
    (fun p : I × (Fin (K + 1) × UnitTime) => shortIncrement K b (fun i => S i + c) p.1 p.2)
    (fun p => shortIncrement K b S p.1 p.2) (fun p q => by
      simp only [shortIncrement, Nat.cast_add]
      have h2 (i : I) (p : Fin (K + 1) × UnitTime) : (S i : ℝ) + c + offset K p =
        S i + offset K p + c := by ring
      rw [h2, h2, inner_increment (add_nonneg (offset_nonneg hS _ _) hc) (add_nonneg (hs _) hc)
        (add_nonneg (offset_nonneg hS _ _) hc) (add_nonneg (hs _) hc),
        inner_increment (offset_nonneg hS _ _) (hs _) (offset_nonneg hS _ _) (hs _)]
      simp only [min_add_add_right]
      ring) hF
  have h3 (i : I) (u : ℝ) : meanShift b (fun i => S i + c) i u = meanShift b S i u := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_add, add_right_comm, min_add_add_right, min_add_add_right]
    ring
  refine Eq.trans (lintegral_congr fun ω => ?_) h1
  rw [shortRecord]
  refine Finset.prod_congr rfl fun i _ => congrArg (windowRecord K) (funext fun p => ?_)
  rw [shortPath, h3]

/-- A common shift multiplies the placed moment by the exponential of the exponent of all labels. -/
theorem placedMoment_add_exp {K : ℕ} (b : I → V) (w : V) {S : I → ℕ} (hS : ∀ i, K ≤ S i) (c : ℕ) :
    placedMoment K b w (fun i => S i + c) =
      ENNReal.ofReal (Real.exp (c * subsetExponent b w univ)) * placedMoment K b w S := by
  rw [placedMoment, placedMoment, placeExponent_add, lintegral_shortRecord_shift b w hS, ←
      mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm]

/-- The placed moment is invariant under a common shift. -/
theorem placedMoment_add {K : ℕ} {b : I → V} {w : V} (hcrit : subsetExponent b w univ = 0)
    {S : I → ℕ} (hS : ∀ i, K ≤ S i) (c : ℕ) :
    placedMoment K b w (fun i => S i + c) = placedMoment K b w S := by
  rw [placedMoment_add_exp b w hS, hcrit, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- Placements with the same relative places have the same placed moment. -/
theorem placedMoment_congr {K : ℕ} {b : I → V} {w : V} (hcrit : subsetExponent b w univ = 0)
    {S T : I → ℕ} (hS : ∀ i, K ≤ S i) (hT : ∀ i, K ≤ T i)
    (h : ∀ i j, (S i : ℤ) - S j = T i - T j) : placedMoment K b w S = placedMoment K b w T := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim S T]
  rcases le_total (S i₀) (T i₀) with hle | hle
  · have h1 : T = fun i => S i + (T i₀ - S i₀) := funext fun i => by
      have := h i i₀
      omega
    rw [h1, placedMoment_add hcrit hS]
  · have h1 : S = fun i => T i + (S i₀ - T i₀) := funext fun i => by
      have := h i i₀
      omega
    rw [h1, placedMoment_add hcrit hT]

/-- Natural places with given relative places, with room for the windows. -/
def anchors (K : ℕ) (g : I → ℤ) (i : I) : ℕ := (g i + K + ∑ j, |g j|).toNat

theorem anchors_cast (K : ℕ) (g : I → ℤ) (i : I) :
    (anchors K g i : ℤ) = g i + K + ∑ j, |g j| := by
  have h1 := Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _) (mem_univ i)
  have h2 := neg_abs_le (g i)
  rw [anchors, Int.toNat_of_nonneg]
  have : (0 : ℤ) ≤ K := Int.natCast_nonneg K
  beta_reduce at h1
  linarith

theorem le_anchors (K : ℕ) (g : I → ℤ) (i : I) : K ≤ anchors K g i := by
  have h1 := Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _) (mem_univ i)
  have h2 := neg_abs_le (g i)
  have h3 := anchors_cast K g i
  beta_reduce at h1
  omega

/-- One relative placement of the labels. -/
def blockTerm (K : ℕ) (b : I → V) (w : V) (g : I → ℤ) : ℝ :=
  Real.exp (placeExponent b w (anchors K g)) *
    (∫⁻ ω, shortRecord K b (anchors K g) w ω ∂bridgeProb V).toReal

theorem blockTerm_eq_toReal (K : ℕ) (b : I → V) (w : V) (g : I → ℤ) :
    blockTerm K b w g = (placedMoment K b w (anchors K g)).toReal := by
  rw [placedMoment, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, blockTerm]

/-- **The term at any placement with the given relative places.** -/
theorem blockTerm_eq {K : ℕ} {b : I → V} {w : V} (hcrit : subsetExponent b w univ = 0)
    {S : I → ℕ} (hS : ∀ i, K ≤ S i) {g : I → ℤ} (hg : ∀ i j, (S i : ℤ) - S j = g i - g j) :
    Real.exp (placeExponent b w S) * (∫⁻ ω, shortRecord K b S w ω ∂bridgeProb V).toReal =
      blockTerm K b w g := by
  rw [blockTerm_eq_toReal, ← placedMoment_congr hcrit hS (le_anchors K g) fun i j => by
    rw [hg, anchors_cast, anchors_cast]; ring, placedMoment, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem blockTerm_nonneg (K : ℕ) (b : I → V) (w : V) (g : I → ℤ) : 0 ≤ blockTerm K b w g :=
  mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

omit [FiniteDimensional ℝ V] in
/-- The exponent as a sum over levels. -/
theorem placeExponent_eq_sum_levels (b : I → V) (w : V) (S : I → ℕ) {M : ℕ} (hM : ∀ i, S i ≤ M) :
    placeExponent b w S = ∑ t ∈ range M, subsetExponent b w (univ.filter fun i => t < S i) := by
  classical
  have hcount {k : ℕ} (hk : k ≤ M) : (k : ℝ) = ∑ t ∈ range M, if t < k then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have h1 : (range M).filter (fun t => t < k) = range k := by
      ext t
      simp only [mem_filter, mem_range]
      omega
    rw [h1, card_range]
  have h1 (t : ℕ) : subsetExponent b w (univ.filter fun i => t < S i) =
      ∑ i, 2 * (if t < S i then (1 : ℝ) else 0) * ⟪w, b i⟫ +
        ∑ i, ∑ j, (if t < min (S i) (S j) then (1 : ℝ) else 0) * ⟪b i, b j⟫ := by
    rw [subsetExponent, ← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_filter, inner_sum,
      Finset.sum_filter, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : t < S j
        · rw [if_pos hj, if_pos (lt_min h hj), one_mul]
        · rw [if_neg hj, if_neg fun h' => hj (h'.trans_le (min_le_right _ _)), zero_mul,
            inner_zero_right]
      · exact (Finset.sum_eq_zero fun j _ => by
          rw [if_neg fun h' => h (h'.trans_le (min_le_left _ _)), zero_mul]).symm
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := range M), placeExponent]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← hcount (hM i)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← hcount ((min_le_left _ _).trans (hM i)), Nat.cast_min]

omit [FiniteDimensional ℝ V] in
/-- **Decay of the exponent.**  If every proper set of labels has the margin `μ`, the exponent is
at most minus `μ` times the distance of any two places. -/
theorem placeExponent_le {b : I → V} {w : V} (hcrit : subsetExponent b w univ = 0) {μ : ℝ}
    (hμ : 0 ≤ μ) (h : ∀ J : Finset I, J.Nonempty → J ≠ univ → subsetExponent b w J ≤ -μ)
    (S : I → ℕ) (i j : I) : placeExponent b w S ≤ -(μ * |(S i : ℝ) - S j|) := by
  classical
  wlog hij : S j ≤ S i generalizing i j
  · rw [abs_sub_comm]
    exact this j i (le_of_not_ge hij)
  have hempty : subsetExponent b w ∅ = 0 := by simp [subsetExponent]
  have hle (J : Finset I) : subsetExponent b w J ≤ 0 := by
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · exact hempty.le
    · by_cases hJ' : J = univ
      · rw [hJ', hcrit]
      · linarith [h J hJ hJ']
  have hM (l : I) : S l ≤ ∑ l, S l :=
    Finset.single_le_sum (f := S) (fun _ _ => Nat.zero_le _) (mem_univ l)
  rw [placeExponent_eq_sum_levels b w S hM]
  have hsub : Ico (S j) (S i) ⊆ range (∑ l, S l) := fun t ht =>
    mem_range.mpr ((mem_Ico.mp ht).2.trans_le (hM i))
  rw [← Finset.sum_sdiff hsub]
  have h1 : ∑ t ∈ Ico (S j) (S i), subsetExponent b w (univ.filter fun l => t < S l) ≤
      #(Ico (S j) (S i)) • -μ := Finset.sum_le_card_nsmul _ _ _ fun t ht => by
    obtain ⟨h2, h3⟩ := mem_Ico.mp ht
    refine h _ ⟨i, by simpa using h3⟩ fun h4 => ?_
    have h5 : j ∈ univ.filter fun l => t < S l := by
      rw [h4]
      exact mem_univ j
    have h6 := (mem_filter.mp h5).2
    omega
  have h2 := Finset.sum_nonpos fun t (_ : t ∈ range (∑ l, S l) \ Ico (S j) (S i)) =>
    hle (univ.filter fun l => t < S l)
  rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hij] at h1
  have h3 : (S j : ℝ) ≤ S i := by exact_mod_cast hij
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **Bound for one relative placement.** -/
theorem exists_blockTerm_le (b : I → V) (W : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : V) (K : ℕ) (g : I → ℤ), ‖w‖ ≤ W → subsetExponent b w univ = 0 → ∀ μ : ℝ, 0 ≤ μ →
      (∀ J : Finset I, J.Nonempty → J ≠ univ → subsetExponent b w J ≤ -μ) →
        ∀ i j, 0 ≤ blockTerm K b w g ∧
          blockTerm K b w g ≤ C * Real.exp (-(μ * |(g i : ℝ) - g j|)) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_prod_freeCell_le b W
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun w K g hw hcrit μ hμ hJ i j =>
    ⟨blockTerm_nonneg _ _ _ _, ?_⟩⟩
  have h1 : placedMoment K b w (anchors K g) ≤
      C * ENNReal.ofReal (Real.exp (placeExponent b w (anchors K g))) := by
    rw [placedMoment_eq b w (le_anchors K g)]
    exact (lintegral_mono fun ω => Finset.prod_le_prod' fun l _ => localRecord_le _ _ _).trans
      (h w _ hw)
  rw [blockTerm_eq_toReal]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) h1).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
  have h2 := placeExponent_le hcrit hμ hJ (anchors K g) i j
  have h3 : (anchors K g i : ℝ) - anchors K g j = g i - g j := by
    have h4 : ((anchors K g i : ℤ) - anchors K g j : ℤ) = g i - g j := by
      rw [anchors_cast, anchors_cast]
      ring
    exact_mod_cast h4
  rwa [h3] at h2

end HearingTetrahedra.LowContactFormula
