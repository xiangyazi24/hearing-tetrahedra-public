import HearingTetrahedra.LowContactFormula.BlockBounds

/-!
# Bounds for one enlargement of the window

The placed moments decrease when the windows grow.  The decrease of one step is exponentially
small in the length of the window and in the distances of the places, also near a drift where the
exponent of one set of labels vanishes, as long as this set is not far behind the other labels.
-/

noncomputable section

open Finset MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

/-! ### One step for a sequence -/

/-- A record in a window shorter by one is larger by at most an overlap with the lost cell. -/
theorem localRecord_le_succ (K : ℕ) (x : ℕ → ℝ≥0∞) {j : ℕ} (hj : K + 1 ≤ j) :
    localRecord K x j ≤ localRecord (K + 1) x j + min (x j) (x (j - (K + 1))) := by
  have h1 : Ico (j - (K + 1)) j = insert (j - (K + 1)) (Ico (j - K) j) := by
    ext l
    simp only [mem_Ico, mem_insert]
    omega
  rw [localRecord, localRecord, h1, sup_insert]
  rcases le_total (x (j - (K + 1))) ((Ico (j - K) j).sup x) with h | h
  · rw [sup_eq_right.mpr h]
    exact le_self_add
  · rw [sup_eq_left.mpr h]
    refine tsub_le_self.trans ?_
    rcases le_total (x j) (x (j - (K + 1))) with h' | h'
    · rw [min_eq_left h']
      exact le_add_self
    · rw [min_eq_right h', tsub_add_cancel_of_le h']

/-- A longer window gives a smaller record. -/
theorem localRecord_succ_le (K : ℕ) (x : ℕ → ℝ≥0∞) (j : ℕ) :
    localRecord (K + 1) x j ≤ localRecord K x j :=
  tsub_le_tsub_left (sup_mono (Ico_subset_Ico_left (by omega))) _

/-- A record is at most the term itself. -/
theorem localRecord_le_self (K : ℕ) (x : ℕ → ℝ≥0∞) (j : ℕ) : localRecord K x j ≤ x j :=
  tsub_le_self

/-- The records of the cells are measurable. -/
theorem measurable_localRecord_freeCell {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (K : ℕ) (w x : V) (j : ℕ) :
    Measurable fun ω => localRecord K (fun l => freeCell w x l ω) j := by
  have h : ∀ s : Finset ℕ, Measurable fun ω => s.sup fun l => freeCell w x l ω := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa only [sup_empty] using measurable_const
    | insert i s _ ih =>
      simp only [sup_insert]
      exact (measurable_freeCell w x i).sup ih
  exact (measurable_freeCell w x j).sub (h _)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- **One step of the window**: monotonicity, a bound of the difference and a bound of the
moment. -/
theorem exists_step_le (b : I → V) (W : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (w : V) (K : ℕ) (S : I → ℕ),
    ‖w‖ ≤ W → (∀ i, K + 1 ≤ S i) →
      placedMoment (K + 1) b w S ≤ placedMoment K b w S ∧
      placedMoment K b w S ≤ C * ENNReal.ofReal (Real.exp (placeExponent b w S)) ∧
      placedMoment K b w S ≤ placedMoment (K + 1) b w S + C * ∑ i, ENNReal.ofReal (Real.exp
        ((placeExponent b w S + placeExponent b w (Function.update S i (S i - (K + 1)))) / 2 -
          ((K : ℝ) + 1) * ‖b i‖ ^ 2 / 4)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_lintegral_prod_freeCell_le b W
  obtain ⟨C₂, hC₂, h2⟩ := exists_freeCell_overlap_le b W
  refine ⟨C₁ + C₂, ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩, fun w K S hw hS => ?_⟩
  have hS' (i) : K ≤ S i := (Nat.le_succ K).trans (hS i)
  rw [placedMoment_eq b w hS, placedMoment_eq b w hS']
  refine ⟨lintegral_mono fun ω => prod_le_prod' fun i _ => localRecord_succ_le _ _ _,
    (lintegral_mono fun ω => prod_le_prod' fun i _ => localRecord_le_self _ _ _).trans
      ((h1 w S hw).trans (mul_le_mul_left le_self_add _)), ?_⟩
  have hm (i : I) : Measurable fun ω => min (freeCell w (b i) (S i) ω)
      (freeCell w (b i) (S i - (K + 1)) ω) * ∏ l ∈ univ.erase i, freeCell w (b l) (S l) ω :=
    ((measurable_freeCell _ _ _).min (measurable_freeCell _ _ _)).mul
      (Finset.measurable_fun_prod _ fun l _ => measurable_freeCell _ _ _)
  have hp : Measurable fun ω => ∏ i, localRecord (K + 1) (fun j => freeCell w (b i) j ω) (S i) :=
    Finset.measurable_fun_prod _ fun i _ => measurable_localRecord_freeCell _ _ _ _
  refine (lintegral_mono fun ω => prod_le_prod_add univ
    (r := fun i => localRecord (K + 1) (fun j => freeCell w (b i) j ω) (S i))
    (e := fun i => min (freeCell w (b i) (S i) ω) (freeCell w (b i) (S i - (K + 1)) ω))
    (x := fun i => freeCell w (b i) (S i) ω)
    (fun i => localRecord_le_succ K _ (hS i)) (fun i => localRecord_le_self _ _ _)
    fun i => localRecord_le_self _ _ _).trans ?_
  rw [lintegral_add_left hp, lintegral_finsetSum _ fun i _ => hm i, mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  refine (h2 w S i (S i - (K + 1)) hw).trans ?_
  have h3 : |(S i : ℝ) - ((S i - (K + 1) : ℕ) : ℝ)| = (K : ℝ) + 1 := by
    rw [Nat.cast_sub (hS i)]
    push_cast
    rw [sub_sub_cancel, abs_of_nonneg (by positivity)]
  rw [h3]
  exact mul_le_mul_left le_add_self _

/-! ### Exponents near a drift which is critical for one set of labels -/

omit [FiniteDimensional ℝ V] in
/-- The exponent of a placement, when all proper sets of labels except `J₀` have a strict margin
and the set `J₀` is at most at the distance `L` behind the other labels. -/
theorem placeExponent_le_of_near {b : I → V} {w : V} (hcrit : subsetExponent b w univ = 0)
    {J₀ : Finset I} {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 ≤ η)
    (h : ∀ J : Finset I, J.Nonempty → J ≠ univ → J ≠ J₀ → subsetExponent b w J ≤ -μ)
    (h₀ : J₀.Nonempty → J₀ ≠ univ → subsetExponent b w J₀ ≤ η) (S : I → ℕ) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : J₀.Nonempty → J₀ ≠ univ → ∃ i ∈ J₀, ∃ j ∉ J₀, (S i : ℝ) - S j ≤ L) (i j : I) :
    placeExponent b w S ≤ -(μ * |(S i : ℝ) - S j|) + (μ + η) * L := by
  wlog hij : S j ≤ S i generalizing i j
  · rw [abs_sub_comm]
    exact this j i (le_of_not_ge hij)
  let M := ∑ i, S i
  have hM (i) : S i ≤ M := single_le_sum (f := S) (fun _ _ => Nat.zero_le _) (mem_univ i)
  let level : ℕ → Finset I := fun t => univ.filter fun i => t < S i
  let T := (range M).filter fun t => S j ≤ t ∧ t < S i
  let A := (range M).filter fun t => J₀.Nonempty ∧ J₀ ≠ univ ∧ level t = J₀
  have hT : ((#T : ℕ) : ℝ) = |(S i : ℝ) - S j| := by
    have h1 : T = Ico (S j) (S i) := by
      ext t
      simp only [T, mem_filter, mem_range, mem_Ico]
      have := hM i
      omega
    rw [h1, Nat.card_Ico, Nat.cast_sub hij, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast hij)
  have hA : ((#A : ℕ) : ℝ) ≤ L := by
    by_cases hJ : J₀.Nonempty ∧ J₀ ≠ univ
    · obtain ⟨i₀, hi₀, j₀, hj₀, hij₀⟩ := hL hJ.1 hJ.2
      have h1 : A ⊆ Ico (S j₀) (S i₀) := fun t ht => by
        obtain ⟨-, -, -, h2⟩ := mem_filter.mp ht
        rw [← h2] at hi₀ hj₀
        simp only [level, mem_filter, mem_univ, true_and] at hi₀ hj₀
        exact mem_Ico.mpr ⟨not_lt.mp hj₀, hi₀⟩
      have h2 := card_le_card h1
      rw [Nat.card_Ico] at h2
      rcases le_total (S j₀) (S i₀) with h3 | h3
      · refine le_trans (Nat.cast_le.mpr h2) ?_
        rw [Nat.cast_sub h3]
        exact hij₀
      · rw [Nat.sub_eq_zero_of_le h3] at h2
        exact le_trans (Nat.cast_le.mpr h2) (by simpa using hL0)
    · have h1 : A = ∅ := filter_eq_empty_iff.mpr fun t _ h2 => hJ ⟨h2.1, h2.2.1⟩
      rw [h1, card_empty, Nat.cast_zero]
      exact hL0
  have hterm (t : ℕ) (ht : t ∈ range M) : subsetExponent b w (level t) ≤
      (if t ∈ T then -μ else 0) + if t ∈ A then μ + η else 0 := by
    by_cases htA : t ∈ A
    · obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp htA
      rw [if_pos htA, h3]
      have := h₀ h1 h2
      split_ifs <;> linarith
    · rw [if_neg htA, add_zero]
      have hne (h1 : (level t).Nonempty) (h2 : level t ≠ univ) : level t ≠ J₀ := fun h3 =>
        htA (mem_filter.mpr ⟨ht, h3 ▸ h1, h3 ▸ h2, h3⟩)
      by_cases htT : t ∈ T
      · obtain ⟨-, h1, h2⟩ := mem_filter.mp htT
        have h3 : (level t).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
        have h4 : level t ≠ univ := fun h5 => by
          have h6 : j ∈ level t := h5 ▸ mem_univ j
          exact absurd (mem_filter.mp h6).2 (not_lt.mpr h1)
        rw [if_pos htT]
        exact h _ h3 h4 (hne h3 h4)
      · rw [if_neg htT]
        rcases (level t).eq_empty_or_nonempty with h1 | h1
        · rw [h1, subsetExponent, sum_empty, inner_zero_right, norm_zero]
          norm_num
        · by_cases h2 : level t = univ
          · rw [h2, hcrit]
          · linarith [h _ h1 h2 (hne h1 h2)]
  rw [placeExponent_eq_sum_levels b w S hM]
  refine (sum_le_sum hterm).trans (le_of_eq_of_le ?_ (add_le_add
    (le_of_eq (by rw [← hT] : -(μ * ((#T : ℕ) : ℝ)) = _))
    (mul_le_mul_of_nonneg_left hA (by linarith))))
  rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, inter_eq_right.mpr (filter_subset _ _),
    inter_eq_right.mpr (filter_subset _ _), sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- The sum of the distances to a place. -/
def placeSpread (p : I) (S : I → ℕ) : ℝ := ∑ i, |(S i : ℝ) - S p|

omit [DecidableEq I] in
/-- The sum of the distances to a place is nonnegative. -/
theorem placeSpread_nonneg (p : I) (S : I → ℕ) : 0 ≤ placeSpread p S :=
  sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq I] in
/-- An upper bound for each distance gives one for their sum. -/
private theorem le_neg_spread {E μ k : ℝ} (hμ : 0 ≤ μ) (hk : 0 ≤ k) (p : I) (S : I → ℕ)
    (h : ∀ i, E ≤ -(μ * (|(S i : ℝ) - S p| + k))) :
    E ≤ -(μ / Fintype.card I * (k + placeSpread p S)) := by
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨p⟩
  have hn' : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have h1 : ∑ _i : I, E ≤ ∑ i, -(μ * (|(S i : ℝ) - S p| + k)) := sum_le_sum fun i _ => h i
  rw [sum_const, card_univ, nsmul_eq_mul, sum_neg_distrib, ← mul_sum, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul] at h1
  have h2 : k ≤ Fintype.card I * k := le_mul_of_one_le_left hk hn'
  have h3 : μ * (k + placeSpread p S) ≤ μ * (placeSpread p S + Fintype.card I * k) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ
  rw [div_mul_eq_mul_div, ← neg_div, le_div_iff₀ (by linarith)]
  change _ ≤ -(μ * (placeSpread p S + _)) at h1
  linarith

/-- The set `J₀` is at most at the distance `L` behind the other labels. -/
def Near (J₀ : Finset I) (S : I → ℕ) (L : ℝ) : Prop :=
  J₀.Nonempty → J₀ ≠ univ → ∃ i ∈ J₀, ∃ j ∉ J₀, (S i : ℝ) - S j ≤ L

/-- **Exponential bounds near a drift which is critical for one set of labels.** -/
theorem exists_near_bounds (p : I) {b : I → V} (hb : ∀ i, b i ≠ 0) (W : ℝ) (J₀ : Finset I) {μ : ℝ}
    (hμ : 0 < μ) : ∃ C γ η : ℝ, 0 ≤ C ∧ 0 < γ ∧ 0 < η ∧ ∀ w : V, ‖w‖ ≤ W →
      subsetExponent b w univ = 0 →
      (∀ J : Finset I, J.Nonempty → J ≠ univ → J ≠ J₀ → subsetExponent b w J ≤ -μ) →
      (J₀.Nonempty → J₀ ≠ univ → subsetExponent b w J₀ ≤ η) →
      ∀ (K : ℕ) (S : I → ℕ), (∀ i, K + 1 ≤ S i) → Near J₀ S (K + 2) →
        (placedMoment K b w S).toReal ≤ C * Real.exp (3 * η * K - γ * placeSpread p S) ∧
        0 ≤ (placedMoment K b w S).toReal - (placedMoment (K + 1) b w S).toReal ∧
        (placedMoment K b w S).toReal - (placedMoment (K + 1) b w S).toReal ≤
          C * Real.exp (-(γ * (K + placeSpread p S))) := by
  obtain ⟨C₀, hC₀, h1⟩ := exists_step_le b W
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ (fun i => ‖b i‖ ^ 2) ⟨p, mem_univ p⟩
  set β := ‖b i₀‖ ^ 2 with hβdef
  have hβ : 0 < β := pow_pos (norm_pos_iff.mpr (hb i₀)) 2
  set η := min μ (β / 32) with hηdef
  have hη : 0 < η := lt_min hμ (by positivity)
  have hη1 : η ≤ μ := min_le_left _ _
  have hη2 : 32 * η ≤ β := by linarith [min_le_right μ (β / 32)]
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨p⟩
  have hn' : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  refine ⟨C₀.toReal * (Real.exp (4 * η) + Fintype.card I), η / Fintype.card I, η, by positivity,
    by positivity, hη, fun w hw hcrit hJ hJ₀ K S hS hnear => ?_⟩
  have hJ' (J : Finset I) (h2 : J.Nonempty) (h3 : J ≠ univ) (h4 : J ≠ J₀) :
      subsetExponent b w J ≤ -η := (hJ J h2 h3 h4).trans (by linarith)
  obtain ⟨m1, m2, m3⟩ := h1 w K S hw hS
  have e1 (i j : I) := placeExponent_le_of_near hcrit hη.le hη.le hJ' hJ₀ S
    (by positivity : (0 : ℝ) ≤ (K : ℝ) + 2) hnear i j
  have t1 := placedMoment_ne_top K b w S
  have t2 := placedMoment_ne_top (K + 1) b w S
  have hsp := placeSpread_nonneg p S
  refine ⟨?_, sub_nonneg.mpr (ENNReal.toReal_mono t1 m1), ?_⟩
  · have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top) m2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
    refine h2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have h3 : placeExponent b w S - (η + η) * (K + 2) ≤
        -(η / Fintype.card I * (0 + placeSpread p S)) :=
      le_neg_spread hη.le le_rfl p S fun i => by linarith [e1 i p]
    have h4 : Real.exp (placeExponent b w S) ≤
        Real.exp (4 * η) * Real.exp (3 * η * K - η / Fintype.card I * placeSpread p S) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ η * K := by positivity
      linarith
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith
  · set R := ∑ i, ENNReal.ofReal (Real.exp
      ((placeExponent b w S + placeExponent b w (Function.update S i (S i - (K + 1)))) / 2 -
        ((K : ℝ) + 1) * ‖b i‖ ^ 2 / 4)) with hR
    have hRt : R ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨t2, ENNReal.mul_ne_top hC₀ hRt⟩) m3
    rw [ENNReal.toReal_add t2 (ENNReal.mul_ne_top hC₀ hRt), ENNReal.toReal_mul] at h2
    have h3 : R.toReal ≤ Fintype.card I *
        Real.exp (-(η / Fintype.card I * (K + placeSpread p S))) := by
      rw [hR, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
      refine (sum_le_card_nsmul _ _ (Real.exp (-(η / Fintype.card I * (K + placeSpread p S))))
        fun i _ => ?_).trans (by rw [card_univ, nsmul_eq_mul])
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_le_exp]
      refine le_neg_spread hη.le K.cast_nonneg p S fun j => ?_
      set S' := Function.update S i (S i - (K + 1)) with hS'
      have hS'1 (l : I) : (S' l : ℝ) ≤ S l ∧ (S l : ℝ) - (K + 1) ≤ S' l := by
        rw [hS']
        by_cases hl : l = i
        · subst hl
          rw [Function.update_self, Nat.cast_sub (hS l)]
          push_cast
          constructor <;> linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
        · rw [Function.update_of_ne hl]
          constructor <;> linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
      have e2 := placeExponent_le_of_near hcrit hη.le hη.le hJ' hJ₀ S'
        (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ) + 3) (fun a₁ a₂ => by
          obtain ⟨i₁, hi₁, j₁, hj₁, h4⟩ := hnear a₁ a₂
          exact ⟨i₁, hi₁, j₁, hj₁, by linarith [(hS'1 i₁).1, (hS'1 j₁).2]⟩) j p
      have h4 : |(S j : ℝ) - S p| ≤ |(S' j : ℝ) - S' p| + (K + 1) := by
        have a1 := hS'1 j
        have a2 := hS'1 p
        have a3 := le_abs_self ((S' j : ℝ) - S' p)
        have a4 := neg_abs_le ((S' j : ℝ) - S' p)
        rw [abs_le]
        constructor <;> linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hη.le
      have h6 : 32 * η * (K + 1) ≤ ‖b i‖ ^ 2 * (K + 1) :=
        mul_le_mul_of_nonneg_right (hη2.trans (hi₀ i (mem_univ i))) (by positivity)
      have h7 := e1 j p
      have h8 : 0 ≤ η * K := by positivity
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (ENNReal.toReal_nonneg (a := C₀))
    have h5 : 0 ≤ C₀.toReal * Real.exp (4 * η) *
        Real.exp (-(η / Fintype.card I * (K + placeSpread p S))) := by positivity
    have h6 : C₀.toReal * (Real.exp (4 * η) + Fintype.card I) *
        Real.exp (-(η / Fintype.card I * (K + placeSpread p S))) =
          C₀.toReal * Real.exp (4 * η) * Real.exp (-(η / Fintype.card I * (K + placeSpread p S))) +
            C₀.toReal * (Fintype.card I *
              Real.exp (-(η / Fintype.card I * (K + placeSpread p S)))) := by ring
    rw [h6]
    linarith

end HearingTetrahedra.LowContactFormula
