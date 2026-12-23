import HearingTetrahedra.LowContactFormula.BlockSum
import HearingTetrahedra.LowContactFormula.TermExtension

/-!
# The series over places and windows at complex drifts

The moment of a block is a series over the relative places and over the steps of the window.
Near a drift where the exponent of at most one set of labels vanishes, every part of the series in
which this set is not far behind the other labels is analytic.
-/

noncomputable section

open Finset MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

/-! ### Summable weights -/

variable {I : Type*} [Fintype I]

/-- The size of a relative placement. -/
def size (g : I → ℤ) : ℝ := ∑ i, |(g i : ℝ)|

/-- The size of a relative placement is nonnegative. -/
theorem size_nonneg (g : I → ℤ) : 0 ≤ size g := sum_nonneg fun _ _ => abs_nonneg _

/-- The integer sum of the absolute places is the size. -/
theorem cast_sum_abs (g : I → ℤ) : ((∑ j, |g j| : ℤ) : ℝ) = size g := by
  rw [size]
  push_cast
  rfl

/-- The exponential of the window plus the size is summable over all windows and pinned placements.
-/
theorem summable_exp_size [DecidableEq I] (p : I) {c : ℝ} (hc : 0 < c) :
    Summable fun t : ℕ × Pinned p => Real.exp (-(c * (t.1 + size t.2.1))) := by
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨p⟩
  have hn' : (0 : ℝ) < Fintype.card I := by exact_mod_cast hn
  let μ := min 1 (2 * Fintype.card I * c)
  have hμ : 0 < μ := lt_min one_pos (by positivity)
  have hμc : μ / (2 * Fintype.card I) ≤ c := by
    rw [div_le_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (le_of_eq (by ring))
  have h1 (t : ℕ × Pinned p) : ENNReal.ofReal (Real.exp (-(c * (t.1 + size t.2.1)))) ≤
      ENNReal.ofReal (Real.exp (-(((t.1 + 0 : ℕ) : ℝ) * c))) * ∏ i, placeWeight I μ (t.2.1 i) := by
    have h2 : ∏ i, placeWeight I μ (t.2.1 i) =
        ENNReal.ofReal (Real.exp (-(μ / (2 * Fintype.card I) * size t.2.1))) := by
      simp only [placeWeight]
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, size,
        mul_sum, ← sum_neg_distrib]
      simp only [neg_mul]
    rw [h2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h3 := mul_le_mul_of_nonneg_right hμc (size_nonneg t.2.1)
    push_cast
    linarith
  have h2 : ∑' t : ℕ × Pinned p, ENNReal.ofReal (Real.exp (-(c * (t.1 + size t.2.1)))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, tsum_pinned p fun _ n => placeWeight I μ n]
    refine ENNReal.mul_ne_top (tsum_exp_ne_top hc 0) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    exact ENNReal.prod_ne_top fun i _ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (tsum_placeWeight_le p hμ (min_le_left _ _))
  exact (ENNReal.summable_toReal h2).congr fun t => ENNReal.toReal_ofReal (Real.exp_pos _).le

/-! ### Steps -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The moment without window, and the decrease in each step of the window. -/
def stepMoment (b : I → V) (w : V) (g : I → ℤ) : ℕ → ℝ
  | 0 => (placedMoment 0 b w (anchors 1 g)).toReal
  | K + 1 => (placedMoment K b w (anchors (K + 2) g)).toReal -
      (placedMoment (K + 1) b w (anchors (K + 2) g)).toReal

/-- The sign of a step. -/
def stepSign (k : ℕ) : ℝ := if k = 0 then 1 else -1

/-- The sign of a step has absolute value one. -/
theorem abs_stepSign (k : ℕ) : |stepSign k| = 1 := by
  rw [stepSign]
  split_ifs <;> simp

/-- **The steps add up to the windowed term.** -/
theorem sum_step {b : I → V} {w : V} (hcrit : subsetExponent b w univ = 0) (g : I → ℤ) (K : ℕ) :
    ∑ k ∈ range (K + 1), stepSign k * stepMoment b w g k = blockTerm K b w g := by
  have h (K M : ℕ) (hM : K ≤ M) :
      (placedMoment K b w (anchors M g)).toReal = blockTerm K b w g := by
    rw [blockTerm_eq_toReal]
    congr 1
    refine placedMoment_congr hcrit (fun i => hM.trans (le_anchors M g i)) (le_anchors K g)
      fun i j => ?_
    simp only [anchors_cast]
    ring
  induction K with
  | zero =>
    rw [zero_add, sum_range_one, stepSign, if_pos rfl, one_mul]
    exact h 0 1 (Nat.zero_le _)
  | succ K ih =>
    rw [sum_range_succ, ih, stepSign, if_neg (Nat.succ_ne_zero K)]
    change _ + -1 * ((placedMoment K b w (anchors (K + 2) g)).toReal -
      (placedMoment (K + 1) b w (anchors (K + 2) g)).toReal) = _
    rw [h K (K + 2) (by omega), h (K + 1) (K + 2) (by omega)]
    ring

/-- A horizon for the path in one step. -/
def horizon (g : I → ℤ) (k : ℕ) : ℕ := k + 2 + 2 * (∑ j, |g j|).toNat

/-- The horizon as a real number. -/
theorem horizon_cast (g : I → ℤ) (k : ℕ) : (horizon g k : ℝ) = k + 2 + 2 * size g := by
  have h : (((∑ j, |g j|).toNat : ℤ) : ℝ) = size g := by
    rw [Int.toNat_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _), cast_sum_abs]
  rw [Int.cast_natCast] at h
  rw [horizon]
  push_cast
  rw [h]

/-- All anchors lie before the horizon. -/
theorem anchors_lt_horizon (g : I → ℤ) (k : ℕ) (i : I) : anchors (k + 1) g i < horizon g k := by
  have h1 := single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _) (mem_univ i)
  have h2 := le_abs_self (g i)
  have h3 := anchors_cast (k + 1) g i
  have h4 : (((∑ j, |g j|).toNat : ℕ) : ℤ) = ∑ j, |g j| :=
    Int.toNat_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
  beta_reduce at h1
  rw [horizon]
  zify
  rw [h3, h4]
  push_cast
  linarith

/-- Every step extends to complex drifts, with growth given by the horizon. -/
theorem exists_stepExtension (b : I → V) (w : V) {e : Fin 2 → V} (he : Orthonormal ℝ e)
    (g : I → ℤ) (k : ℕ) : ∃ F, TwoExtension (horizon g k)
      (fun x => stepMoment b (w + frameShift e x) g k) F := by
  cases k with
  | zero =>
    exact exists_placed_extension (K := 0) (b := b) (S := anchors 1 g) (fun i => Nat.zero_le _)
      (fun i => anchors_lt_horizon g 0 i) w he
  | succ K =>
    exact exists_step_extension (K := K) (b := b) (S := anchors (K + 2) g)
      (fun i => (Nat.le_succ _).trans (le_anchors (K + 2) g i))
      (fun i => anchors_lt_horizon g (K + 1) i) w he

/-- The step at complex drifts. -/
def stepExtension (b : I → V) (w : V) (e : Fin 2 → V) (g : I → ℤ) (k : ℕ) : ℂ × ℂ → ℂ :=
  Classical.epsilon (TwoExtension (horizon g k) fun x => stepMoment b (w + frameShift e x) g k)

/-- The chosen extension has the values of the step and the growth of the horizon. -/
theorem stepExtension_spec (b : I → V) (w : V) {e : Fin 2 → V} (he : Orthonormal ℝ e)
    (g : I → ℤ) (k : ℕ) : TwoExtension (horizon g k)
      (fun x => stepMoment b (w + frameShift e x) g k) (stepExtension b w e g k) :=
  Classical.epsilon_spec (exists_stepExtension b w he g k)

/-! ### Selected parts of the series -/

variable [DecidableEq I]

/-- The set `J₀` is at most at the distance `L` behind the other labels. -/
def NearPlace (J₀ : Finset I) (g : I → ℤ) (L : ℝ) : Prop :=
  J₀.Nonempty → J₀ ≠ univ → ∃ i ∈ J₀, ∃ j ∉ J₀, (g i : ℝ) - g j ≤ L

/-- The signed step for the places and windows in a set `T`. -/
def selectedStep (p : I) (T : Set (ℕ × Pinned p)) (b : I → V) (w : V) (t : ℕ × Pinned p) : ℝ :=
  T.indicator (fun t => stepSign t.1) t * stepMoment b w t.2.1 t.1

/-- The part of the series over a set of places and windows, at complex drifts. -/
def selectedSeries (p : I) (T : Set (ℕ × Pinned p)) (b : I → V) (w : V) (e : Fin 2 → V)
    (z : ℂ × ℂ) : ℂ :=
  ∑' t : ℕ × Pinned p, ((T.indicator (fun t => stepSign t.1) t : ℝ) : ℂ) *
    stepExtension b w e t.2.1 t.1 z

omit [Fintype I] [FiniteDimensional ℝ V] [DecidableEq I] in
/-- The exponents are continuous in the displacement. -/
theorem continuous_subsetExponent (b : I → V) (w : V) (e : Fin 2 → V) (J : Finset I) :
    Continuous fun x : ℝ × ℝ => subsetExponent b (w + frameShift e x) J := by
  unfold subsetExponent frameShift
  fun_prop

omit [FiniteDimensional ℝ V] in
/-- A common margin for all proper sets of labels except one. -/
theorem exists_margin_off {b : I → V} {w : V} {J₀ : Finset I}
    (hJ : ∀ J : Finset I, J.Nonempty → J ≠ univ → J ≠ J₀ → subsetExponent b w J < 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ J : Finset I, J.Nonempty → J ≠ univ → J ≠ J₀ →
      subsetExponent b w J < -μ := by
  have h1 : ∀ J : Finset I, ∀ᶠ μ in 𝓝[>] (0 : ℝ), J.Nonempty → J ≠ univ → J ≠ J₀ →
      subsetExponent b w J < -μ := fun J => by
    by_cases h : J.Nonempty ∧ J ≠ univ ∧ J ≠ J₀
    · have h2 := hJ J h.1 h.2.1 h.2.2
      filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr h2)] with μ hμ _ _ _
      linarith [hμ.2]
    · exact Eventually.of_forall fun μ a₁ a₂ a₃ => absurd ⟨a₁, a₂, a₃⟩ h
  obtain ⟨μ, h2, h3⟩ := ((eventually_all.mpr h1).and self_mem_nhdsWithin).exists
  exact ⟨μ, h3, h2⟩

omit [DecidableEq I] in
/-- The differences of the anchors are the differences of the relative places. -/
theorem anchors_sub (K : ℕ) (g : I → ℤ) (i j : I) :
    (anchors K g i : ℝ) - anchors K g j = (g i : ℝ) - g j := by
  have h1 := anchors_cast K g i
  have h2 := anchors_cast K g j
  have h3 : (anchors K g i : ℤ) - anchors K g j = g i - g j := by
    rw [h1, h2]
    ring
  exact_mod_cast h3

omit [DecidableEq I] in
/-- The spread of the anchors around the pinned label is the size of the placement. -/
theorem placeSpread_anchors (p : I) (g : Pinned p) (K : ℕ) :
    placeSpread p (anchors K g.1) = size g.1 := by
  rw [placeSpread, size]
  refine sum_congr rfl fun i _ => ?_
  rw [anchors_sub, g.2, Int.cast_zero, sub_zero]

omit [FiniteDimensional ℝ V] in
/-- Near a drift which is critical for one set of labels, the other sets keep their margin. -/
private theorem exists_drift_range {b : I → V} {w : V} {e : Fin 2 → V} {J₀ : Finset I}
    {x₀ : ℝ × ℝ} {μ η : ℝ} (hη : 0 < η)
    (hJ : ∀ J : Finset I, J.Nonempty → J ≠ univ → J ≠ J₀ →
      subsetExponent b (w + frameShift e x₀) J < -μ)
    (hJ₀ : J₀.Nonempty → J₀ ≠ univ → subsetExponent b (w + frameShift e x₀) J₀ ≤ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, dist x x₀ < r →
      (∀ J : Finset I, J.Nonempty → J ≠ univ → J ≠ J₀ →
        subsetExponent b (w + frameShift e x) J ≤ -μ) ∧
      (J₀.Nonempty → J₀ ≠ univ → subsetExponent b (w + frameShift e x) J₀ ≤ η) := by
  have hc (J : Finset I) := (continuous_subsetExponent b w e J).continuousAt (x := x₀)
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ J : Finset I, J.Nonempty → J ≠ univ → J ≠ J₀ →
      subsetExponent b (w + frameShift e x) J ≤ -μ := by
    refine eventually_all.mpr fun J => ?_
    by_cases h : J.Nonempty ∧ J ≠ univ ∧ J ≠ J₀
    · filter_upwards [(hc J).eventually_lt_const (hJ J h.1 h.2.1 h.2.2)] with x hx _ _ _
      exact hx.le
    · exact Eventually.of_forall fun x a₁ a₂ a₃ => absurd ⟨a₁, a₂, a₃⟩ h
  have h2 : ∀ᶠ x in 𝓝 x₀, J₀.Nonempty → J₀ ≠ univ →
      subsetExponent b (w + frameShift e x) J₀ ≤ η := by
    by_cases h : J₀.Nonempty ∧ J₀ ≠ univ
    · filter_upwards [(hc J₀).eventually_lt_const ((hJ₀ h.1 h.2).trans_lt hη)] with x hx _ _
      exact hx.le
    · exact Eventually.of_forall fun x a₁ a₂ => absurd ⟨a₁, a₂⟩ h
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  exact ⟨r, hr, fun x hx => h3 hx⟩

/-- The majorant of the steps. -/
private def stepMajorant (p : I) (C γ : ℝ) (t : ℕ × Pinned p) : ℝ :=
  C * Real.exp γ * Real.exp (-(γ * (t.1 + size t.2.1)))

/-- The majorant is summable with the growth at complex drifts. -/
private theorem summable_majorant (p : I) {C γ δ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ)
    (hδ : δ ^ 2 ≤ γ / 8) : Summable fun t : ℕ × Pinned p =>
      Real.exp (horizon t.2.1 t.1 * (2 * δ ^ 2)) * stepMajorant p C γ t := by
  have hu0 (t) : 0 ≤ stepMajorant p C γ t :=
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (Real.exp_pos _).le (hu0 t)) (fun t => ?_)
    ((summable_exp_size p (half_pos hγ)).mul_left (C * Real.exp γ * Real.exp γ))
  have h1 := size_nonneg t.2.1
  have h2 : (0 : ℝ) ≤ t.1 := Nat.cast_nonneg _
  have h3 : (horizon t.2.1 t.1 : ℝ) * (2 * δ ^ 2) ≤ γ + γ / 2 * (t.1 + size t.2.1) := by
    rw [horizon_cast]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ zero_le_two)
      (by positivity)).trans ?_
    have h4 := mul_nonneg hγ.le h2
    linarith
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h3) (hu0 t)).trans (le_of_eq ?_)
  have h5 : Real.exp (-(γ * (t.1 + size t.2.1))) = Real.exp (-(γ / 2 * (t.1 + size t.2.1))) *
      Real.exp (-(γ / 2 * (t.1 + size t.2.1))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h6 : Real.exp (γ / 2 * (t.1 + size t.2.1)) * Real.exp (-(γ / 2 * (t.1 + size t.2.1))) =
      1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [stepMajorant, h5, Real.exp_add]
  linear_combination (C * Real.exp γ * Real.exp γ *
    Real.exp (-(γ / 2 * (t.1 + size t.2.1)))) * h6

omit [DecidableEq I] in
/-- A step is at most the majorant. -/
private theorem stepMoment_le (p : I) {b : I → V} {w : V} {J₀ : Finset I} {C γ η : ℝ}
    (hC : 0 ≤ C) (hγ : 0 < γ)
    (key : ∀ (K : ℕ) (S : I → ℕ), (∀ i, K + 1 ≤ S i) → Near J₀ S (K + 2) →
      (placedMoment K b w S).toReal ≤ C * Real.exp (3 * η * K - γ * placeSpread p S) ∧
      0 ≤ (placedMoment K b w S).toReal - (placedMoment (K + 1) b w S).toReal ∧
      (placedMoment K b w S).toReal - (placedMoment (K + 1) b w S).toReal ≤
        C * Real.exp (-(γ * (K + placeSpread p S))))
    (k : ℕ) (g : Pinned p) (hn : NearPlace J₀ g.1 (k + 1)) :
    stepMoment b w g.1 k ≤ stepMajorant p C γ (k, g) := by
  cases k with
  | zero =>
    have h1 := (key 0 (anchors 1 g.1) (le_anchors 1 g.1) fun a₁ a₂ => by
      obtain ⟨i, hi, j, hj, h⟩ := hn a₁ a₂
      refine ⟨i, hi, j, hj, ?_⟩
      rw [anchors_sub]
      refine h.trans ?_
      push_cast
      norm_num).1
    rw [placeSpread_anchors] at h1
    refine h1.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC (Real.one_le_exp hγ.le)) (Real.exp_pos _).le))
    congr 2
    push_cast
    ring
  | succ K =>
    have h1 := (key K (anchors (K + 2) g.1)
      (fun i => (Nat.le_succ _).trans (le_anchors (K + 2) g.1 i)) fun a₁ a₂ => by
        obtain ⟨i, hi, j, hj, h⟩ := hn a₁ a₂
        refine ⟨i, hi, j, hj, ?_⟩
        rw [anchors_sub]
        refine h.trans (le_of_eq ?_)
        push_cast
        ring).2.2
    rw [placeSpread_anchors] at h1
    refine h1.trans (le_of_eq ?_)
    rw [stepMajorant, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- **The selected parts of the series are analytic.** -/
theorem exists_selected_series (p : I) {b : I → V} (hb : ∀ i, b i ≠ 0) (w : V) {e : Fin 2 → V}
    (he : Orthonormal ℝ e) (hcrit : ∀ x, subsetExponent b (w + frameShift e x) univ = 0)
    (J₀ : Finset I) {x₀ : ℝ × ℝ}
    (hJ : ∀ J : Finset I, J.Nonempty → J ≠ univ → J ≠ J₀ →
      subsetExponent b (w + frameShift e x₀) J < 0)
    (hJ₀ : J₀.Nonempty → J₀ ≠ univ → subsetExponent b (w + frameShift e x₀) J₀ ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : Set (ℕ × Pinned p),
      (∀ t ∈ T, NearPlace J₀ t.2.1 (t.1 + 1)) →
        AnalyticAt ℂ (selectedSeries p T b w e) (x₀.1, x₀.2) ∧
        ∀ x y : ℝ, |x - x₀.1| ≤ δ → |y - x₀.2| ≤ δ →
          Summable (selectedStep p T b (w + frameShift e (x, y))) ∧
          selectedSeries p T b w e (x, y) =
            ((∑' t, selectedStep p T b (w + frameShift e (x, y)) t : ℝ) : ℂ) := by
  -- a common margin
  obtain ⟨μ, hμ, hμJ⟩ := exists_margin_off hJ
  obtain ⟨C, γ, η, hC, hγ, hη, hbd⟩ := exists_near_bounds p hb
    (‖w‖ + (|x₀.1| + |x₀.2| + 2)) J₀ hμ
  obtain ⟨r, hr, hr'⟩ := exists_drift_range hη hμJ hJ₀
  obtain ⟨δ, hδ, hδr, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ δ ≤ 1 ∧ δ ^ 2 ≤ γ / 8 := by
    have h1 : 0 < min (r / 2) (min 1 (γ / 8)) :=
      lt_min (by positivity) (lt_min one_pos (by positivity))
    have h2 := (min_le_right (r / 2) (min 1 (γ / 8))).trans (min_le_left _ _)
    refine ⟨_, h1, (min_le_left _ _).trans_lt (by linarith), h2, ?_⟩
    rw [pow_two]
    exact (mul_le_of_le_one_left h1.le h2).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ, fun T hT => ?_⟩
  have hc (t : ℕ × Pinned p) : |T.indicator (fun t => stepSign t.1) t| ≤ 1 := by
    by_cases ht : t ∈ T
    · rw [Set.indicator_of_mem ht, abs_stepSign]
    · rw [Set.indicator_of_notMem ht, abs_zero]
      exact zero_le_one
  have hu (t : ℕ × Pinned p) (x y : ℝ) (hct : T.indicator (fun t => stepSign t.1) t ≠ 0)
      (hx : |x - x₀.1| ≤ δ) (hy : |y - x₀.2| ≤ δ) :
      stepMoment b (w + frameShift e (x, y)) t.2.1 t.1 ≤ stepMajorant p C γ t := by
    have ht : t ∈ T := by
      by_contra h
      exact hct (Set.indicator_of_notMem h _)
    have hx' := hr' (x, y) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact (max_le hx hy).trans_lt hδr)
    have hW : ‖w + frameShift e (x, y)‖ ≤ ‖w‖ + (|x₀.1| + |x₀.2| + 2) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
      rw [norm_smul, norm_smul, he.1, he.1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := abs_sub_abs_le_abs_sub x x₀.1
      have h2 := abs_sub_abs_le_abs_sub y x₀.2
      change |x| + |y| ≤ _
      linarith
    exact stepMoment_le p hC hγ (hbd (w + frameShift e (x, y)) hW (hcrit _) hx'.1 hx'.2) t.1 t.2
      (hT t ht)
  have hF (t : ℕ × Pinned p) : TwoExtension (horizon t.2.1 t.1 : ℝ)
      (fun x => stepMoment b (w + frameShift e x) t.2.1 t.1) (stepExtension b w e t.2.1 t.1) :=
    stepExtension_spec b w he t.2.1 t.1
  obtain ⟨h1, h2⟩ := analyticAt_extension_series
    (f := fun (t : ℕ × Pinned p) x => stepMoment b (w + frameShift e x) t.2.1 t.1)
    (F := fun t => stepExtension b w e t.2.1 t.1) (P := fun t => (horizon t.2.1 t.1 : ℝ)) hF
    (fun t => Nat.cast_nonneg _) (c := T.indicator fun t => stepSign t.1) hc hδ
    (u := stepMajorant p C γ) hu
    (fun t => mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le)
    (summable_majorant p hC hγ hδ2)
  exact ⟨h1, fun x y hx hy => h2 x y hx hy⟩

end HearingTetrahedra.LowContactFormula
