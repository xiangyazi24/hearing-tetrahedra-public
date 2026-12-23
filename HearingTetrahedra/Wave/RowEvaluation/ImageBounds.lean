import HearingTetrahedra.Wave.RowEvaluation.PathIntegral

/-!
# Bounds for gaps treated by images

The modes of free space and of wedges of opening `π / n` are uniformly bounded, and a smooth law
of the delay gives an integrable function of the frequency whose integral grows at most like the
sixth power of the frequency. The operator of such a gap commutes with superpositions.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {B M : ℝ}

/-- The modes of a model treated by images are uniformly bounded. -/
theorem exists_mode_bound {W : WaveModel} (hW : W.ByImages) (e : Point ≃ᵃⁱ[ℝ] Point) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a x, ‖(W.modes e).mode a x‖ ≤ B := by
  let C : ℂ := ((Real.sqrt (Fintype.card W.images.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ)
  refine ⟨‖C‖ * Fintype.card W.images.Element, by positivity, fun a x => ?_⟩
  change ‖W.baseMode a (e x)‖ ≤ _
  rw [baseMode_eq_groupMode hW, groupMode]
  refine (norm_indicator_le_norm_self _ _).trans ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun g _ => ?_).trans_eq (by simp)
  have h1 (ξ y : Point) : ‖planeWave ξ y‖ = 1 := by
    rw [planeWave, mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, h1, mul_one]
  rcases Int.units_eq_one_or (W.images.sign g) with h | h <;> simp [h]

/-- A law that is tested with sixth order decay. -/
def TestBound (κ : ℝ → ℂ) (A : ℝ) : Prop :=
  ∀ k q : ℝ, ‖timeTest κ k q‖ ≤ A * ((1 + (k - q) ^ 2) ^ 3)⁻¹

/-- The functions of the frequency of a tested gap are integrable, with polynomial growth. The
constant is proportional to the constant of the decay of the test. -/
theorem exists_test_constant : ∃ C : ℝ, 0 ≤ C ∧ ∀ {W : WaveModel}, W.ByImages →
    ∀ (e : Point ≃ᵃⁱ[ℝ] Point) {κ : ℝ → ℂ}, Continuous κ → HasCompactSupport κ → ∀ {A : ℝ}, 0 ≤ A →
      TestBound κ A → ∀ k : ℝ, 1 ≤ k →
        Integrable (fun a => timeTest κ k ((W.modes e).frequency a)) (W.modes e).measure ∧
          ∫ a, ‖timeTest κ k ((W.modes e).frequency a)‖ ∂(W.modes e).measure ≤ A * C * k ^ 6 := by
  have hd := (Integrable.comp_fst integrable_sixth_decay (Measure.dirac (0 : ℕ)))
  let J := ∫ a : ModeIndex, ((1 + ‖a.1‖ ^ 2) ^ 3)⁻¹
    ∂((volume : Measure Point).prod (Measure.dirac 0))
  have hJ : 0 ≤ J := integral_nonneg fun a => by positivity
  refine ⟨8 * 8 * J, by positivity, fun {W} hW e {κ} hκ hc {A} hA h k hk => ?_⟩
  have h1 : (W.modes e).measure = (volume : Measure Point).prod (Measure.dirac 0) := by
    cases W with
    | free => rfl
    | image n => rfl
    | wedge β => exact hW.elim
    | edgeProduct β => exact hW.elim
  have h2 (a : ModeIndex) : (W.modes e).frequency a = ‖a.1‖ := by
    cases W with
    | free => rfl
    | image n => rfl
    | wedge β => exact hW.elim
    | edgeProduct β => exact hW.elim
  simp only [h1, h2]
  have h3 (a : ModeIndex) : ‖timeTest κ k ‖a.1‖‖ ≤
      A * (8 * (1 + k ^ 2) ^ 3) * ((1 + ‖a.1‖ ^ 2) ^ 3)⁻¹ := by
    refine (h k ‖a.1‖).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (shifted_weight_le k _) hA
  have hm : Measurable (timeTest κ k) := measurable_timeTest hκ hc k
  refine ⟨(hd.const_mul _).mono' (hm.comp measurable_fst.norm).aestronglyMeasurable
    (ae_of_all _ h3), ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun a => norm_nonneg _) (hd.const_mul _)
    (ae_of_all _ h3)).trans ?_
  rw [integral_const_mul]
  have h4 : (1 + k ^ 2) ^ 3 ≤ 8 * k ^ 6 := by
    calc (1 + k ^ 2) ^ 3 ≤ (2 * k ^ 2) ^ 3 := by
          gcongr
          nlinarith
      _ = _ := by ring
  calc A * (8 * (1 + k ^ 2) ^ 3) * J ≤ A * (8 * (8 * k ^ 6)) * J := by gcongr
    _ = _ := by ring

/-- The functions of the frequency of a smooth law are integrable, with polynomial growth. -/
theorem exists_test_integral {W : WaveModel} (hW : W.ByImages) (e : Point ≃ᵃⁱ[ℝ] Point)
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k →
      Integrable (fun a => timeTest κ k ((W.modes e).frequency a)) (W.modes e).measure ∧
        ∫ a, ‖timeTest κ k ((W.modes e).frequency a)‖ ∂(W.modes e).measure ≤ C * k ^ 6 := by
  obtain ⟨A, hA, h⟩ := exists_timeTest_bound hκ hc
  obtain ⟨C, hC, h1⟩ := exists_test_constant
  exact ⟨A * C, mul_nonneg hA hC, h1 hW e hκ.continuous hc hA h⟩

variable {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ]

omit [SFinite μ] in
/-- The steps of a superposition are jointly integrable in the mode and in the parameter. -/
theorem integrable_stepTerm {F : GapModes} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B)
    {t : ℝ → ℂ} (htm : Measurable t) (ht : Integrable (fun a => t (F.frequency a)) F.measure)
    {X : Point → ℂ} (hXm : Measurable X) (hX : Integrable X) {Φ : P × Point → ℂ}
    (hΦ : Measurable Φ) {θ : P → ℝ} (hθ : Integrable θ μ) (hb : ∀ d y, ‖Φ (d, y)‖ ≤ θ d)
    (z : Point) : Integrable (fun q : ModeIndex × P =>
      stepTerm F t X q.1 (fun y => Φ (q.2, y)) z) (F.measure.prod μ) := by
  refine (((ht.norm.mul_const (B * B * ∫ x, ‖X x‖)).mul_prod hθ)).mono' ?_
    (ae_of_all _ fun q => ?_)
  · exact ((measurable_stepTerm F htm hXm hΦ).comp
      (f := fun q : ModeIndex × P => ((q.2, q.1), z)) (by fun_prop)).aestronglyMeasurable
  · exact norm_stepTerm_le hB0 hB hX le_rfl t q.1 ((norm_nonneg _).trans (hb q.2 0)) (hb q.2) z

/-- The operator of a gap commutes with superpositions. -/
theorem gapOp_integral {F : GapModes} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B)
    {t : ℝ → ℂ} (htm : Measurable t) (ht : Integrable (fun a => t (F.frequency a)) F.measure)
    {X : Point → ℂ} (hXm : Measurable X) (hX : Integrable X) {Φ : P × Point → ℂ}
    (hΦ : Measurable Φ) {θ : P → ℝ} (hθ : Integrable θ μ) (hb : ∀ d y, ‖Φ (d, y)‖ ≤ θ d)
    (z : Point) : Integrable (fun d => gapOp F t (fun y => X y * Φ (d, y)) z) μ ∧
      gapOp F t (fun y => X y * ∫ d, Φ (d, y) ∂μ) z =
        ∫ d, gapOp F t (fun y => X y * Φ (d, y)) z ∂μ := by
  have hi := integrable_stepTerm hB0 hB htm ht hXm hX hΦ hθ hb z
  refine ⟨hi.integral_prod_right, ?_⟩
  have h1 : gapOp F t (fun y => X y * ∫ d, Φ (d, y) ∂μ) z =
      ∫ a, ∫ d, stepTerm F t X a (fun y => Φ (d, y)) z ∂μ ∂F.measure :=
    integral_congr_ae (ae_of_all _ fun a => stepTerm_integral hB0 hB hXm hX t a hΦ hθ hb z)
  rw [h1]
  exact integral_integral_swap (f := fun (a : ModeIndex) (d : P) =>
    stepTerm F t X a (fun y => Φ (d, y)) z) hi

/-- The operator of a gap is homogeneous. -/
theorem gapOp_mul_const (F : GapModes) (t : ℝ → ℂ) (f : Point → ℂ) (a : ℂ) (z : Point) :
    gapOp F t (fun y => f y * a) z = gapOp F t f z * a := by
  unfold gapOp
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  have h1 : ∫ y, conj (F.mode n y) * (f y * a) = (∫ y, conj (F.mode n y) * f y) * a := by
    rw [← integral_mul_const]
    simp only [mul_assoc]
  beta_reduce
  rw [h1]
  ring

/-- The operator of a gap is additive. -/
theorem gapOp_add {F : GapModes} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B) {t : ℝ → ℂ}
    (htm : Measurable t) (ht : Integrable (fun a => t (F.frequency a)) F.measure)
    {f g : Point → ℂ} (hfm : Measurable f) (hf : Integrable f) (hgm : Measurable g)
    (hg : Integrable g) (z : Point) :
    gapOp F t (fun y => f y + g y) z = gapOp F t f z + gapOp F t g z := by
  have hst {u : Point → ℂ} (hum : Measurable u) (hu : Integrable u) :
      Integrable (fun a => t (F.frequency a) * (F.mode a z * ∫ y, conj (F.mode a y) * u y))
        F.measure := by
    have h1 := (integrable_stepTerm (P := Unit) (μ := Measure.dirac ()) hB0 hB htm ht hum hu
      (Φ := fun _ => 1) measurable_const (θ := fun _ => 1) (integrable_const _)
        (fun _ _ => by simp) z).integral_prod_left
    simpa [stepTerm] using h1
  have hco {u : Point → ℂ} (hu : Integrable u) (a : ModeIndex) :
      Integrable fun y => conj (F.mode a y) * u y := by
    refine hu.bdd_mul (c := B) (Complex.continuous_conj.measurable.comp
      (F.measurable_apply a)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [RCLike.norm_conj]
    exact hB a y
  unfold gapOp
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun a => ?_)) (integral_add (hst hfm hf)
    (hst hgm hg))
  have h1 : ∫ y, conj (F.mode a y) * (f y + g y) =
      (∫ y, conj (F.mode a y) * f y) + ∫ y, conj (F.mode a y) * g y := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (integral_add (hco hf a)
      (hco hg a))
    exact mul_add _ _ _
  beta_reduce
  rw [h1]
  ring

end HearingTetrahedra.Wave.RowEvaluation
