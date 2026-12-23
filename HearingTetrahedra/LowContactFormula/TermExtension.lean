import HearingTetrahedra.BridgeGerm.OrderRate
import HearingTetrahedra.LowContactFormula.StepBounds
import HearingTetrahedra.LowContactFormula.TiltExtension

/-!
# Placed moments at complex drifts

The moment of a placement is, as a function of the drift, an exponential tilt of the weight at a
fixed drift.  It therefore extends to complex drifts, and so does the decrease of the moment in
one step of the window.
-/

noncomputable section

open Finset MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The weight of a placement at a fixed drift. -/
def placeWeightAt (K : ℕ) (b : I → V) (w : V) (S : I → ℕ) (ω : BridgeSpace V) : ℝ≥0∞ :=
  ∏ i, localRecord K (fun j => freeCell w (b i) j ω) (S i)

/-- The weight of a placement is measurable. -/
theorem measurable_placeWeightAt (K : ℕ) (b : I → V) (w : V) (S : I → ℕ) :
    Measurable (placeWeightAt K b w S) :=
  Finset.measurable_fun_prod _ fun i _ => measurable_localRecord_freeCell K w (b i) (S i)

/-- The weight as a function of the values on a finite horizon. -/
private def horizonWeight (K P : ℕ) (b : I → V) (w : V) (S : I → ℕ)
    (y : I × (Fin P × UnitTime) → ℝ) : ℝ≥0∞ :=
  ∏ i, localRecord K (fun j => if h : j < P then ⨆ q : UnitTime, ENNReal.ofReal
    (Real.exp (y (i, (⟨j, h⟩, q)) + 2 * (j + (q : ℚ)) * ⟪w, b i⟫)) else 0) (S i)

omit [FiniteDimensional ℝ V] in
/-- The weight is a measurable function of the values on the horizon. -/
private theorem measurable_horizonWeight (K P : ℕ) (b : I → V) (w : V) (S : I → ℕ) :
    Measurable (horizonWeight K P b w S) := by
  have hcell (i : I) (j : ℕ) : Measurable fun y : I × (Fin P × UnitTime) → ℝ =>
      if h : j < P then ⨆ q : UnitTime, ENNReal.ofReal
        (Real.exp (y (i, (⟨j, h⟩, q)) + 2 * (j + (q : ℚ)) * ⟪w, b i⟫)) else 0 := by
    by_cases h : j < P
    · simp only [h, dif_pos]
      exact Measurable.iSup fun q => by fun_prop
    · simp only [h, dif_neg, not_false_eq_true]
      exact measurable_const
  have hsup (i : I) (s : Finset ℕ) : Measurable fun y : I × (Fin P × UnitTime) → ℝ =>
      s.sup fun j => if h : j < P then ⨆ q : UnitTime, ENNReal.ofReal
        (Real.exp (y (i, (⟨j, h⟩, q)) + 2 * (j + (q : ℚ)) * ⟪w, b i⟫)) else 0 := by
    induction s using Finset.induction_on with
    | empty => simpa only [sup_empty] using measurable_const
    | insert j s _ ih =>
      simp only [sup_insert]
      exact (hcell i j).sup ih
  exact Finset.measurable_fun_prod _ fun i _ => (hcell i _).sub (hsup i _)

/-- A record depends only on the terms up to its place. -/
private theorem localRecord_congr {K j : ℕ} {x y : ℕ → ℝ≥0∞} (h : ∀ l ≤ j, x l = y l) :
    localRecord K x j = localRecord K y j := by
  rw [localRecord, localRecord, h j le_rfl]
  congr 1
  exact Finset.sup_congr rfl fun l hl => h l (mem_Ico.mp hl).2.le

/-- The weight of a placement before the horizon is a function of the values on the horizon. -/
private theorem placeWeightAt_eq {K P : ℕ} {b : I → V} {S : I → ℕ} (hP : ∀ i, S i < P)
    (w : V) (ω : BridgeSpace V) : placeWeightAt K b w S ω = horizonWeight K P b w S fun s =>
      noise (timeBasis V) (increment (s.2.1 + ((s.2.2 : ℚ) : ℝ)) 0 (b s.1)) ω := by
  refine prod_congr rfl fun i _ => localRecord_congr fun j hj => ?_
  rw [dif_pos (hj.trans_lt (hP i))]
  rfl

/-- **A change of the drift is an exponential tilt.** -/
theorem placedMoment_tilt {K P : ℕ} {b : I → V} {S : I → ℕ} (hS : ∀ i, K ≤ S i)
    (hP : ∀ i, S i < P) (w ξ : V) : placedMoment K b (w + ξ) S =
      ENNReal.ofReal (Real.exp (-(P * ‖ξ‖ ^ 2))) * ∫⁻ ω, ENNReal.ofReal (Real.exp
        (noise (timeBasis V) (increment (P : ℝ) 0 ξ) ω)) * placeWeightAt K b w S ω
          ∂bridgeProb V := by
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  have hnorm : ‖increment (V := V) (P : ℝ) 0 ξ‖ ^ 2 / 2 = P * ‖ξ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_start hP0 hP0, real_inner_self_eq_norm_sq, min_self]
    ring
  have h1 := lintegral_exp_noise_mul (timeBasis V) (increment (V := V) (P : ℝ) 0 ξ)
    (fun s : I × (Fin P × UnitTime) => increment (s.2.1 + ((s.2.2 : ℚ) : ℝ)) 0 (b s.1))
    (measurable_horizonWeight K P b w S)
  have h2 (ω : BridgeSpace V) : horizonWeight K P b w S (fun s : I × (Fin P × UnitTime) =>
      noise (timeBasis V) (increment (s.2.1 + ((s.2.2 : ℚ) : ℝ)) 0 (b s.1)) ω +
        ⟪increment (V := V) (P : ℝ) 0 ξ, increment (s.2.1 + ((s.2.2 : ℚ) : ℝ)) 0 (b s.1)⟫) =
      placeWeightAt K b (w + ξ) S ω := by
    rw [placeWeightAt_eq hP]
    refine prod_congr rfl fun i _ => localRecord_congr fun j _ => ?_
    by_cases hj : j < P
    · rw [dif_pos hj, dif_pos hj]
      refine iSup_congr fun q => ?_
      have hq := q.2
      have h3 : (0 : ℝ) ≤ j + ((q : ℚ) : ℝ) :=
        add_nonneg j.cast_nonneg (by exact_mod_cast hq.1)
      have h4 : (j : ℝ) + ((q : ℚ) : ℝ) ≤ P := by
        have h5 : ((q : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hq.2.le
        have h6 : (j : ℝ) + 1 ≤ P := by exact_mod_cast hj
        linarith
      beta_reduce
      rw [inner_start hP0 h3, min_eq_right h4, inner_add_left]
      congr 2
      ring
    · rw [dif_neg hj, dif_neg hj]
  simp only [h2, ← placeWeightAt_eq hP, hnorm] at h1
  rw [placedMoment_eq b (w + ξ) hS]
  change ∫⁻ ω, placeWeightAt K b (w + ξ) S ω ∂bridgeProb V = _
  change _ = _ * ∫⁻ ω, _ ∂coordLaw _
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-! ### Real integrals -/

/-- The displacement of the drift in a frame. -/
def frameShift (e : Fin 2 → V) (x : ℝ × ℝ) : V := x.1 • e 0 + x.2 • e 1

omit [FiniteDimensional ℝ V] in
/-- The norm of a displacement in an orthonormal frame. -/
theorem norm_sq_frameShift {e : Fin 2 → V} (he : Orthonormal ℝ e) (x : ℝ × ℝ) :
    ‖frameShift e x‖ ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
  have h0 := he.1 0
  have h1 := he.1 1
  have h01 : ⟪e 0, e 1⟫ = 0 := he.2 (by decide)
  rw [frameShift, norm_add_sq_real, norm_smul, norm_smul, h0, h1, real_inner_smul_left,
    real_inner_smul_right, h01, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs,
    sq_abs]
  ring

/-- The total increments along the frame. -/
private def frameTotal (P : ℕ) (e : Fin 2 → V) (c : Fin 2) (ω : BridgeSpace V) : ℝ :=
  noise (timeBasis V) (increment (P : ℝ) 0 (e c)) ω

/-- The total increments along the frame are measurable. -/
private theorem measurable_frameTotal (P : ℕ) (e : Fin 2 → V) (c : Fin 2) :
    Measurable (frameTotal P e c) := (Lp.stronglyMeasurable _).measurable

/-- The total increment along a displacement is a combination of the two total increments along the
frame. -/
private theorem ae_frameTotal (P : ℕ) (e : Fin 2 → V) (x : ℝ × ℝ) : ∀ᵐ ω ∂bridgeProb V,
    noise (timeBasis V) (increment (P : ℝ) 0 (frameShift e x)) ω =
      x.1 * frameTotal P e 0 ω + x.2 * frameTotal P e 1 ω := by
  have h1 : increment (P : ℝ) 0 (frameShift e x) =
      ∑ c : Fin 2, (![x.1, x.2] : Fin 2 → ℝ) c • increment (V := V) (P : ℝ) 0 (e c) := by
    have h3 (y : V) : increment (P : ℝ) 0 y = incrementHom (V := V) P 0 y := rfl
    rw [Fin.sum_univ_two, frameShift, h3, map_add, ← h3, ← h3, increment_smul, increment_smul]
    rfl
  filter_upwards [noise_sum (timeBasis V) univ (![x.1, x.2] : Fin 2 → ℝ)
    fun c => increment (V := V) (P : ℝ) 0 (e c)] with ω hω
  rw [h1, hω, Fin.sum_univ_two]
  rfl

/-- The weight of a placement is finite almost surely. -/
private theorem ae_weight_lt_top {K : ℕ} (b : I → V) (w : V) {S : I → ℕ} (hS : ∀ i, K ≤ S i) :
    ∀ᵐ ω ∂bridgeProb V, placeWeightAt K b w S ω < ⊤ := by
  refine ae_lt_top (measurable_placeWeightAt K b w S) ?_
  have h := placedMoment_ne_top K b w S
  rw [placedMoment_eq b w hS] at h
  exact h

/-- The moment at a displaced drift as a tilted real integral. -/
private theorem placedMoment_real {K P : ℕ} {b : I → V} {S : I → ℕ} (hS : ∀ i, K ≤ S i)
    (hP : ∀ i, S i < P) (w : V) {e : Fin 2 → V} (he : Orthonormal ℝ e) (x : ℝ × ℝ) :
    Integrable (fun ω => Real.exp (x.1 * frameTotal P e 0 ω + x.2 * frameTotal P e 1 ω) *
      (placeWeightAt K b w S ω).toReal) (bridgeProb V) ∧
    (placedMoment K b (w + frameShift e x) S).toReal =
      Real.exp (-(P * (x.1 ^ 2 + x.2 ^ 2))) * ∫ ω, Real.exp
        (x.1 * frameTotal P e 0 ω + x.2 * frameTotal P e 1 ω) *
          (placeWeightAt K b w S ω).toReal ∂bridgeProb V := by
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp
      (x.1 * frameTotal P e 0 ω + x.2 * frameTotal P e 1 ω)) * placeWeightAt K b w S ω := by
    have := measurable_frameTotal P e 0
    have := measurable_frameTotal P e 1
    have := measurable_placeWeightAt K b w S
    fun_prop
  have h1 := placedMoment_tilt (b := b) hS hP w (frameShift e x)
  have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (noise (timeBasis V)
      (increment (P : ℝ) 0 (frameShift e x)) ω)) * placeWeightAt K b w S ω ∂bridgeProb V =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (x.1 * frameTotal P e 0 ω + x.2 * frameTotal P e 1 ω)) *
        placeWeightAt K b w S ω ∂bridgeProb V := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_frameTotal P e x] with ω hω
    rw [hω]
  rw [h2, norm_sq_frameShift he] at h1
  have h3 : ∫⁻ ω, ENNReal.ofReal (Real.exp (x.1 * frameTotal P e 0 ω + x.2 * frameTotal P e 1 ω)) *
      placeWeightAt K b w S ω ∂bridgeProb V ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at h1
    exact placedMoment_ne_top _ _ _ _ h1
  have h4 (ω : BridgeSpace V) : (ENNReal.ofReal (Real.exp
      (x.1 * frameTotal P e 0 ω + x.2 * frameTotal P e 1 ω)) * placeWeightAt K b w S ω).toReal =
        Real.exp (x.1 * frameTotal P e 0 ω + x.2 * frameTotal P e 1 ω) *
          (placeWeightAt K b w S ω).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  constructor
  · exact (integrable_toReal_of_lintegral_ne_top hm.aemeasurable h3).congr
      (Filter.Eventually.of_forall h4)
  · rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ← integral_toReal hm.aemeasurable (ae_lt_top hm h3)]
    simp only [h4]

/-- **The placed moment at complex drifts.** -/
theorem exists_placed_extension {K P : ℕ} {b : I → V} {S : I → ℕ} (hS : ∀ i, K ≤ S i)
    (hP : ∀ i, S i < P) (w : V) {e : Fin 2 → V} (he : Orthonormal ℝ e) :
    ∃ F, TwoExtension P (fun x => (placedMoment K b (w + frameShift e x) S).toReal) F := by
  obtain ⟨F, hF⟩ := exists_tilt_extension (measurable_frameTotal P e 0) (measurable_frameTotal P e
      1)
    (measurable_placeWeightAt K b w S).ennreal_toReal (fun _ => ENNReal.toReal_nonneg)
    (fun x y => (placedMoment_real (b := b) hS hP w he (x, y)).1) P
  refine ⟨F, ?_⟩
  rw [funext fun x => (placedMoment_real (b := b) hS hP w he x).2]
  exact hF

/-- **The decrease in one step of the window at complex drifts.** -/
theorem exists_step_extension {K P : ℕ} {b : I → V} {S : I → ℕ} (hS : ∀ i, K + 1 ≤ S i)
    (hP : ∀ i, S i < P) (w : V) {e : Fin 2 → V} (he : Orthonormal ℝ e) :
    ∃ F, TwoExtension P (fun x => (placedMoment K b (w + frameShift e x) S).toReal -
      (placedMoment (K + 1) b (w + frameShift e x) S).toReal) F := by
  have hS' (i) : K ≤ S i := (Nat.le_succ K).trans (hS i)
  let r : BridgeSpace V → ℝ := fun ω =>
    (placeWeightAt K b w S ω - placeWeightAt (K + 1) b w S ω).toReal
  have hr : ∀ᵐ ω ∂bridgeProb V, r ω =
      (placeWeightAt K b w S ω).toReal - (placeWeightAt (K + 1) b w S ω).toReal := by
    filter_upwards [ae_weight_lt_top b w hS'] with ω hω
    exact ENNReal.toReal_sub_of_le (prod_le_prod' fun i _ => localRecord_succ_le _ _ _) hω.ne
  have hcongr (x : ℝ × ℝ) : (fun ω => Real.exp (x.1 * frameTotal P e 0 ω +
      x.2 * frameTotal P e 1 ω) * r ω) =ᵐ[bridgeProb V] fun ω =>
        Real.exp (x.1 * frameTotal P e 0 ω + x.2 * frameTotal P e 1 ω) *
          (placeWeightAt K b w S ω).toReal -
        Real.exp (x.1 * frameTotal P e 0 ω + x.2 * frameTotal P e 1 ω) *
          (placeWeightAt (K + 1) b w S ω).toReal := by
    filter_upwards [hr] with ω hω
    rw [hω, mul_sub]
  have h1 (x : ℝ × ℝ) := placedMoment_real (b := b) hS' hP w he x
  have h2 (x : ℝ × ℝ) := placedMoment_real (b := b) hS hP w he x
  obtain ⟨F, hF⟩ := exists_tilt_extension (measurable_frameTotal P e 0) (measurable_frameTotal P e
      1)
    (r := r) (((measurable_placeWeightAt K b w S).sub
      (measurable_placeWeightAt (K + 1) b w S)).ennreal_toReal) (fun _ => ENNReal.toReal_nonneg)
    (fun x y => ((h1 (x, y)).1.sub (h2 (x, y)).1).congr (hcongr (x, y)).symm) P
  refine ⟨F, ?_⟩
  have h3 : (fun x => (placedMoment K b (w + frameShift e x) S).toReal -
      (placedMoment (K + 1) b (w + frameShift e x) S).toReal) = fun x : ℝ × ℝ =>
        Real.exp (-(P * (x.1 ^ 2 + x.2 ^ 2))) * ∫ ω, Real.exp
          (x.1 * frameTotal P e 0 ω + x.2 * frameTotal P e 1 ω) * r ω ∂bridgeProb V := by
    funext x
    rw [(h1 x).2, (h2 x).2, ← mul_sub, integral_congr_ae (hcongr x),
      integral_sub (h1 x).1 (h2 x).1]
  rw [h3]
  exact hF

end HearingTetrahedra.LowContactFormula
