import HearingTetrahedra.Wave.PeriodicTrace.ChainTrace

/-!
# Chains with separate functions of the frequencies

A chain of gap models is evaluated with a function of the frequency in every gap and an
amplitude of the marks. The sum over the modes converges absolutely if the functions are bounded
by the third power of a shifted resolvent, and the bound grows at most by a power of the shift.
-/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ}

/-- The coefficient of a mode vector for an amplitude of the marks. -/
def chainCoef (F : Fin (m + 1) → GapModes) (Y : (Fin (m + 1) → Point) → ℂ)
    (n : Fin (m + 1) → ModeIndex) : ℂ := ∫ x, chainKernel F n x * Y x

/-- The chain with the function `t j` of the frequency in the gap `j`. -/
def chainForm (F : Fin (m + 1) → GapModes) (t : Fin (m + 1) → ℝ → ℂ)
    (Y : (Fin (m + 1) → Point) → ℂ) : ℂ :=
  ∫ n, (∏ j, t j ((F j).frequency (n j))) * chainCoef F Y n ∂chainMeasure F

/-- The third power of the resolvent, integrated against the masses of a chain. -/
def chainMass (F : Fin (m + 1) → GapModes) (R : ℝ) : ℝ :=
  ∫ n, ∏ j, ((F j).mass R (n j) * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹) ∂chainMeasure F

/-- The constant is nonnegative. -/
theorem chainMass_nonneg (F : Fin (m + 1) → GapModes) (R : ℝ) : 0 ≤ chainMass F R :=
  integral_nonneg fun _ => Finset.prod_nonneg fun j _ =>
    mul_nonneg ((F j).mass_nonneg R _) (by positivity)

/-- The masses with the third power of the resolvent are integrable. -/
theorem integrable_chainMass {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular) (R : ℝ) :
    Integrable (fun n : Fin (m + 1) → ModeIndex =>
      ∏ j, ((F j).mass R (n j) * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹)) (chainMeasure F) :=
  Integrable.fintype_prod fun j => (hF j).trace R

/-- The coefficients are measurable. -/
theorem stronglyMeasurable_chainCoef (F : Fin (m + 1) → GapModes)
    {Y : (Fin (m + 1) → Point) → ℂ} (hY : Measurable Y) : StronglyMeasurable (chainCoef F Y) := by
  apply StronglyMeasurable.integral_prod_right
  exact ((measurable_chainKernel F).mul (hY.comp measurable_snd)).stronglyMeasurable

/-- The coefficients are bounded by the masses. -/
theorem norm_chainCoef_le {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {Y : (Fin (m + 1) → Point) → ℂ} {R D : ℝ} (hD : 0 ≤ D) (hb : ∀ x, ‖Y x‖ ≤ D)
    (h0 : ∀ x ∉ positionBox m R, Y x = 0) (n : Fin (m + 1) → ModeIndex) :
    ‖chainCoef F Y n‖ ≤ D * ∏ j, (F j).mass R (n j) :=
  norm_integral_chainKernel_le hF n hD hb h0

/-- A term of the chain is bounded by the masses and by a power of the shift. -/
theorem norm_term_le {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {t : Fin (m + 1) → ℝ → ℂ} {A : Fin (m + 1) → ℝ} {l : ℝ} (hA : ∀ j, 0 ≤ A j)
    (ht : ∀ j q, ‖t j q‖ ≤ A j * ((1 + (l - q) ^ 2) ^ 3)⁻¹)
    {Y : (Fin (m + 1) → Point) → ℂ} {R D : ℝ} (hD : 0 ≤ D) (hb : ∀ x, ‖Y x‖ ≤ D)
    (h0 : ∀ x ∉ positionBox m R, Y x = 0) (n : Fin (m + 1) → ModeIndex) :
    ‖(∏ j, t j ((F j).frequency (n j))) * chainCoef F Y n‖ ≤
      (∏ j, A j) * D * (8 * (1 + l ^ 2) ^ 3) ^ (m + 1) *
        ∏ j, ((F j).mass R (n j) * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹) := by
  have h1 : ∏ j, ‖t j ((F j).frequency (n j))‖ ≤
      ∏ j, (A j * (8 * (1 + l ^ 2) ^ 3 * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹)) :=
    Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => (ht j _).trans
      (mul_le_mul_of_nonneg_left (shifted_weight_le l _) (hA j))
  rw [norm_mul, norm_prod]
  refine (mul_le_mul h1 (norm_chainCoef_le hF hD hb h0 n) (norm_nonneg _)
    (Finset.prod_nonneg fun j _ => mul_nonneg (hA j) (by positivity))).trans_eq ?_
  have h2 : ∏ j, (A j * (8 * (1 + l ^ 2) ^ 3 * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹)) =
      (∏ j, A j) * ((8 * (1 + l ^ 2) ^ 3) ^ (m + 1) *
        ∏ j, ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [h2, Finset.prod_mul_distrib]
  generalize ∏ j, ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹ = a
  generalize ∏ j, (F j).mass R (n j) = b
  ring

/-- The sum over the modes converges absolutely. -/
theorem integrable_chainForm {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {t : Fin (m + 1) → ℝ → ℂ} (htm : ∀ j, Measurable (t j)) {A : Fin (m + 1) → ℝ} {l : ℝ}
    (hA : ∀ j, 0 ≤ A j) (ht : ∀ j q, ‖t j q‖ ≤ A j * ((1 + (l - q) ^ 2) ^ 3)⁻¹)
    {Y : (Fin (m + 1) → Point) → ℂ} (hY : Measurable Y) {R D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ x, ‖Y x‖ ≤ D) (h0 : ∀ x ∉ positionBox m R, Y x = 0) :
    Integrable (fun n => (∏ j, t j ((F j).frequency (n j))) * chainCoef F Y n)
      (chainMeasure F) := by
  refine ((integrable_chainMass hF R).const_mul _).mono' ?_
    (ae_of_all _ (norm_term_le hF hA ht hD hb h0))
  refine Measurable.aestronglyMeasurable ?_ |>.mul
    (stronglyMeasurable_chainCoef F hY).aestronglyMeasurable
  exact Finset.measurable_fun_prod _ fun j _ => (htm j).comp
    ((F j).measurable_frequency.comp (measurable_pi_apply j))

/-- The chain is bounded by a power of the shift. -/
theorem norm_chainForm_le {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {t : Fin (m + 1) → ℝ → ℂ} {A : Fin (m + 1) → ℝ} {l : ℝ} (hA : ∀ j, 0 ≤ A j)
    (ht : ∀ j q, ‖t j q‖ ≤ A j * ((1 + (l - q) ^ 2) ^ 3)⁻¹)
    {Y : (Fin (m + 1) → Point) → ℂ} {R D : ℝ} (hD : 0 ≤ D) (hb : ∀ x, ‖Y x‖ ≤ D)
    (h0 : ∀ x ∉ positionBox m R, Y x = 0) :
    ‖chainForm F t Y‖ ≤
      (∏ j, A j) * D * (8 * (1 + l ^ 2) ^ 3) ^ (m + 1) * chainMass F R := by
  refine (norm_integral_le_of_norm_le ((integrable_chainMass hF R).const_mul _)
    (ae_of_all _ (norm_term_le hF hA ht hD hb h0))).trans_eq ?_
  rw [integral_const_mul, chainMass]

/-- For a product amplitude the coefficient is a product over the marks. -/
theorem chainCoef_prod (F : Fin (m + 1) → GapModes) (X : Fin (m + 1) → Point → ℂ)
    (n : Fin (m + 1) → ModeIndex) :
    chainCoef F (fun x => ∏ i, X i (x i)) n = ∏ i, ∫ x, chainFactor F n i x * X i x := by
  unfold chainCoef
  simp only [chainKernel_eq, ← Finset.prod_mul_distrib]
  rw [volume_pi]
  exact integral_fintype_prod_eq_prod fun i x => chainFactor F n i x * X i x

/-- The coefficient is additive in the amplitude. -/
theorem chainCoef_sub {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {Y Z : (Fin (m + 1) → Point) → ℂ} (hY : Measurable Y) (hZ : Measurable Z) {R D : ℝ}
    (hb : ∀ x, ‖Y x‖ ≤ D) (hc : ∀ x, ‖Z x‖ ≤ D) (h0 : ∀ x ∉ positionBox m R, Y x = 0)
    (h1 : ∀ x ∉ positionBox m R, Z x = 0) (n : Fin (m + 1) → ModeIndex) :
    chainCoef F (fun x => Y x - Z x) n = chainCoef F Y n - chainCoef F Z n := by
  have hi {W : (Fin (m + 1) → Point) → ℂ} (hW : Measurable W) (hWb : ∀ x, ‖W x‖ ≤ D)
      (hW0 : ∀ x ∉ positionBox m R, W x = 0) : Integrable fun x => chainKernel F n x * W x := by
    refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp
      ((integrableOn_chainKernel hF n R).mul_bdd (c := D) hW.aestronglyMeasurable
        (ae_of_all _ hWb))
    by_contra h
    exact hx (by simp only [hW0 x h, mul_zero])
  unfold chainCoef
  rw [← integral_sub (hi hY hb h0) (hi hZ hc h1)]
  simp only [mul_sub]

end HearingTetrahedra.Wave.RowEvaluation
