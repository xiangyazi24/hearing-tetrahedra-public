import HearingTetrahedra.LowContactFormula.BlockEndpoint

/-!
# Bounds on the two-sided path

The placed moments and the bounds on cells are carried over to the two-sided path.
With the margin `μ` they decay exponentially in the relative places, and an overlap at
distance `m` has an additional factor whose rate does not depend on `μ`.
-/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm GermFormula.BlockAmplitude

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- **The placed moment on the two-sided path.** -/
theorem placedMoment_line {K : ℕ} {b : I → V} {w : V} (hcrit : subsetExponent b w univ = 0)
    {S : I → ℕ} (hS : ∀ i, K ≤ S i) (n : ℕ) : placedMoment K b w S =
      ∫⁻ z, ∏ i, lineRecord K (fun j => lineCell b w i j z) (S i - n) ∂twoPathLaw V := by
  rw [placedMoment_eq b w hS]
  refine (lintegral_freeCell_eq hcrit n (G := fun x => ∏ i, localRecord K (x i) (S i))
    (Finset.measurable_fun_prod _ fun i _ => measurable_localRecord
      (fun k => (measurable_pi_apply k).comp (measurable_pi_apply i)) K (S i))
    fun c x hc => ?_).trans (lintegral_congr fun z => Finset.prod_congr rfl fun i _ => ?_)
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [localRecord_eq_lastRecord (hS i), localRecord_eq_lastRecord (hS i),
      ← lastRecord_mul K (hc i)]
  · rw [localRecord, lineRecord]
    congr 1
    refine le_antisymm (Finset.sup_le fun k hk => ?_) (Finset.sup_le fun k hk => ?_)
    · obtain ⟨h1, h2⟩ := mem_Ico.mp hk
      have := hS i
      exact Finset.le_sup (f := fun j => lineCell b w i j z) (mem_Ico.mpr ⟨by omega, by omega⟩)
    · obtain ⟨h1, h2⟩ := mem_Ico.mp hk
      have := hS i
      have h3 : k = ((k + n).toNat : ℤ) - n := by omega
      rw [h3]
      exact Finset.le_sup (f := fun j : ℕ => lineCell b w i (j - n) z)
        (mem_Ico.mpr ⟨by omega, by omega⟩)

variable [DecidableEq I]

omit [DecidableEq I] in
/-- Natural places with room for one label moved back by `m`. -/
private theorem exists_places (g : I → ℤ) (m : ℕ) :
    ∃ (S : I → ℕ) (n : ℕ), ∀ i, (S i : ℤ) - n = g i ∧ m ≤ S i := by
  refine ⟨anchors m g, m + ∑ j, (g j).natAbs, fun i => ⟨?_, le_anchors m g i⟩⟩
  rw [anchors_cast]
  push_cast
  ring

/-- The weight of a relative placement. -/
def placeWeight (I : Type*) [Fintype I] (μ : ℝ) (n : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(μ / (2 * Fintype.card I)) * |(n : ℝ)|))

omit [DecidableEq I] in
private theorem exp_le_prod_placeWeight {μ E : ℝ} (g : I → ℤ) (p : I)
    (h : ∀ i, E ≤ -(μ / 2 * |(g i : ℝ)|)) :
    ENNReal.ofReal (Real.exp E) ≤ ∏ i, placeWeight I μ (g i) := by
  have := Nonempty.intro p
  simp only [placeWeight]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h1 := Finset.card_nsmul_le_sum univ (fun i => -(μ / 2 * |(g i : ℝ)|)) E fun i _ => h i
  rw [card_univ, nsmul_eq_mul] at h1
  have h2 : ∑ i, -(μ / (2 * Fintype.card I)) * |(g i : ℝ)| =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, -(μ / 2 * |(g i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [h2, ← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

/-- **Decay on the two-sided path.** -/
theorem exists_line_bounds (p : I) (b : I → V) (W : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : V, ‖w‖ ≤ W →
    subsetExponent b w univ = 0 → ∀ μ : ℝ, 0 ≤ μ →
      (∀ J : Finset I, J.Nonempty → J ≠ univ → subsetExponent b w J ≤ -μ) →
      ∀ g : I → ℤ, g p = 0 →
        ∫⁻ z, ∏ i, lineCell b w i (g i) z ∂twoPathLaw V ≤ C * ∏ i, placeWeight I μ (g i) ∧
        ∀ (i : I) (m : ℕ), ∫⁻ z, min (lineCell b w i (g i) z) (lineCell b w i (g i - m) z) *
            ∏ l ∈ univ.erase i, lineCell b w l (g l) z ∂twoPathLaw V ≤
          C * (ENNReal.ofReal (Real.exp (-(m * ‖b i‖ ^ 2 / 4))) * ∏ i, placeWeight I μ (g i)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lintegral_prod_freeCell_le b W
  obtain ⟨C₂, hC₂, h₂⟩ := exists_freeCell_overlap_le b W
  refine ⟨C₁ + C₂, ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩, fun w hw hcrit μ hμ hJ g hg => ?_⟩
  have hE (S : I → ℕ) (n : ℕ) (hS : ∀ i, (S i : ℤ) - n = g i) (i : I) :
      placeExponent b w S ≤ -(μ * |(g i : ℝ)|) := by
    have h1 := placeExponent_le hcrit hμ hJ S i p
    have h2 : (S i : ℝ) - S p = g i := by
      have h3 : (S i : ℤ) - S p = g i := by
        have := hS i
        have := hS p
        omega
      exact_mod_cast h3
    rwa [h2] at h1
  have hE0 (S : I → ℕ) : placeExponent b w S ≤ 0 := by
    have h1 := placeExponent_le hcrit le_rfl (fun J h h' => (hJ J h h').trans (by linarith)) S p p
    simpa using h1
  constructor
  · obtain ⟨S, n, hS⟩ := exists_places g 0
    have h3 := lintegral_freeCell_eq hcrit n (G := fun x => ∏ i, x i (S i))
      (Finset.measurable_fun_prod _ fun i _ =>
        (measurable_pi_apply (S i)).comp (measurable_pi_apply i))
      fun c x _ => Finset.prod_mul_distrib
    simp only [fun i => (hS i).1] at h3
    rw [← h3]
    refine (h₁ w S hw).trans (mul_le_mul' le_self_add (exp_le_prod_placeWeight g p fun i => ?_))
    have h4 := hE S n (fun i => (hS i).1) i
    have h5 := mul_nonneg hμ (abs_nonneg (g i : ℝ))
    linarith
  · intro i m
    obtain ⟨S, n, hS⟩ := exists_places g m
    have hm := (hS i).2
    have h3 := lintegral_freeCell_eq hcrit n
      (G := fun x => min (x i (S i)) (x i (S i - m)) * ∏ l ∈ univ.erase i, x l (S l))
      (Measurable.mul (Measurable.min ((measurable_pi_apply (S i)).comp (measurable_pi_apply i))
        ((measurable_pi_apply (S i - m)).comp (measurable_pi_apply i)))
        (Finset.measurable_fun_prod _ fun l _ =>
          (measurable_pi_apply (S l)).comp (measurable_pi_apply l)))
      fun c x _ => by
        rw [← mul_min, Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (mem_univ i)]
        ring
    have h6 : ((S i - m : ℕ) : ℤ) - n = g i - m := by
      have := (hS i).1
      omega
    simp only [fun i => (hS i).1, h6] at h3
    rw [← h3]
    refine (h₂ w S i (S i - m) hw).trans (mul_le_mul' le_add_self ?_)
    have h7 : |(S i : ℝ) - ((S i - m : ℕ) : ℝ)| = m := by
      rw [Nat.cast_sub hm, sub_sub_cancel, abs_of_nonneg (Nat.cast_nonneg m)]
    rw [h7, sub_eq_add_neg, add_comm, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right (exp_le_prod_placeWeight g p fun l => ?_) _
    have h8 := hE S n (fun i => (hS i).1) l
    have h9 := hE0 (Function.update S i (S i - m))
    linarith

/-- A geometric series over the natural numbers. -/
theorem tsum_exp_nat_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-a * n)) ≤ ENNReal.ofReal (2 / a) := by
  have h1 (n : ℕ) : ENNReal.ofReal (Real.exp (-a * n)) = ENNReal.ofReal (Real.exp (-a)) ^ n := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm]
  have h2 : a / 2 ≤ 1 - Real.exp (-a) := by
    have h4 : Real.exp (-a) ≤ 1 / (1 + a) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp a])
    have h5 : 1 / (1 + a) ≤ 1 - a / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  simp_rw [h1]
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
    ← ENNReal.ofReal_inv_of_pos (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← inv_div]
  exact inv_anti₀ (by positivity) h2

omit [DecidableEq I] in
/-- The sum of the weights over one coordinate. -/
theorem tsum_placeWeight_le (p : I) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ∑' n, placeWeight I μ n ≤ ENNReal.ofReal (8 * Fintype.card I / μ) := by
  have := Nonempty.intro p
  have hc : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  set a := μ / (2 * Fintype.card I)
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let f : ℕ ⊕ ℕ → ℤ := Sum.elim (fun n => n) fun n => -n
  have hf : Function.Surjective f := fun n => by
    rcases Int.eq_nat_or_neg n with ⟨m, h | h⟩
    · exact ⟨.inl m, h.symm⟩
    · exact ⟨.inr m, h.symm⟩
  refine (ENNReal.tsum_le_tsum_comp_of_surjective hf _).trans ?_
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  have h1 (n : ℕ) : placeWeight I μ (f (.inl n)) = ENNReal.ofReal (Real.exp (-a * n)) := by
    simp [placeWeight, f, a]
  have h2 (n : ℕ) : placeWeight I μ (f (.inr n)) = ENNReal.ofReal (Real.exp (-a * n)) := by
    simp [placeWeight, f, a]
  simp_rw [h1, h2]
  refine (add_le_add (tsum_exp_nat_le ha ha1) (tsum_exp_nat_le ha ha1)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [a]
  field_simp
  ring

end HearingTetrahedra.LowContactFormula
