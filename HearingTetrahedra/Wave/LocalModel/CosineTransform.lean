import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace transform of a superposition of cosines

The Laplace transform of `s ↦ ∫ cos (ω a s) p a` at `l > 0` is `l` times the integral of
`p a / (ω a² + l²)`: the wave cosine and the resolvent carry the same information.
-/

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace HearingTetrahedra.Wave.LocalModel

/-- The Laplace transform of a cosine. -/
theorem laplace_cos (ω : ℝ) {l : ℝ} (hl : 0 < l) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-l * s) : ℂ) * (Real.cos (ω * s) : ℂ) =
      (l * (ω ^ 2 + l ^ 2)⁻¹ : ℝ) := by
  let z : ℂ := -l + ω * Complex.I
  let z' : ℂ := -l - ω * Complex.I
  have hz : z.re < 0 := by simpa [z] using hl
  have hz' : z'.re < 0 := by simpa [z'] using hl
  have h1 (s : ℝ) : (Real.exp (-l * s) : ℂ) * (Real.cos (ω * s) : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (z * s) + Complex.exp (z' * s)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_cos, Complex.cos, mul_div_assoc', mul_add,
      ← Complex.exp_add, ← Complex.exp_add, div_eq_inv_mul, one_div]
    congr 3 <;> · simp only [z, z']; push_cast; ring
  simp only [h1]
  rw [integral_const_mul, integral_add (integrableOn_exp_mul_complex_Ioi hz 0)
    (integrableOn_exp_mul_complex_Ioi hz' 0), integral_exp_mul_complex_Ioi hz,
    integral_exp_mul_complex_Ioi hz']
  have h2 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ hz
  have h3 : z' ≠ 0 := fun h => by rw [h] at hz'; exact lt_irrefl _ hz'
  have h4 : z * z' = (ω : ℂ) ^ 2 + (l : ℂ) ^ 2 := by
    simp only [z, z']
    linear_combination (-(ω : ℂ) ^ 2) * Complex.I_sq
  have h5 : z + z' = -2 * l := by
    simp only [z, z']
    ring
  have h6 : (ω : ℂ) ^ 2 + (l : ℂ) ^ 2 ≠ 0 := h4 ▸ mul_ne_zero h2 h3
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  have h7 : -1 / z + -1 / z' = -(z + z') / (z * z') := by
    field_simp
    ring
  rw [h7, h4, h5]
  field_simp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ω : α → ℝ} {p : α → ℂ}

/-- A superposition of cosines with integrable amplitudes is bounded. -/
theorem norm_integral_cos_le (p : α → ℂ) (ω : α → ℝ) (s : ℝ) (hp : Integrable p μ) :
    ‖∫ a, (Real.cos (ω a * s) : ℂ) * p a ∂μ‖ ≤ ∫ a, ‖p a‖ ∂μ := by
  refine norm_integral_le_of_norm_le hp.norm (.of_forall fun a => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

/-- A superposition of cosines with integrable amplitudes is continuous. -/
theorem continuous_integral_cos (hω : Measurable ω) (hp : Integrable p μ) :
    Continuous fun s : ℝ => ∫ a, (Real.cos (ω a * s) : ℂ) * p a ∂μ := by
  apply continuous_of_dominated (bound := fun a => ‖p a‖)
  · intro s
    exact (Complex.measurable_ofReal.comp (Real.measurable_cos.comp
      (hω.mul_const s))).aestronglyMeasurable.mul hp.aestronglyMeasurable
  · intro s
    refine .of_forall fun a => ?_
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · exact hp.norm
  · exact .of_forall fun a => by fun_prop

/-- The Laplace transform of a superposition of cosines. -/
theorem laplace_integral_cos [SFinite μ] (hω : Measurable ω) (hp : Integrable p μ) {l : ℝ}
    (hl : 0 < l) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-l * s) : ℂ) * ∫ a, (Real.cos (ω a * s) : ℂ) * p a ∂μ =
      l * ∫ a, (((ω a ^ 2 + l ^ 2)⁻¹ : ℝ) : ℂ) * p a ∂μ := by
  have hi : Integrable (fun q : ℝ × α => (Real.exp (-l * q.1) : ℂ) *
      ((Real.cos (ω q.2 * q.1) : ℂ) * p q.2)) ((volume.restrict (Ioi 0)).prod μ) := by
    have h1 : Integrable (fun s : ℝ => (Real.exp (-l * s) : ℂ)) (volume.restrict (Ioi 0)) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) 0).ofReal
    have h2 := h1.mul_prod hp
    have h3 : Measurable fun q : ℝ × α => (Real.cos (ω q.2 * q.1) : ℂ) :=
      Complex.measurable_ofReal.comp (Real.measurable_cos.comp
        ((hω.comp measurable_snd).mul measurable_fst))
    have h4 := h2.bdd_mul (c := 1) h3.aestronglyMeasurable (.of_forall fun q => by
      rw [Complex.norm_real]
      exact Real.abs_cos_le_one _)
    exact h4.congr (.of_forall fun q => by ring)
  calc
    _ = ∫ s in Ioi (0 : ℝ), ∫ a, (Real.exp (-l * s) : ℂ) *
        ((Real.cos (ω a * s) : ℂ) * p a) ∂μ := by simp only [integral_const_mul]
    _ = ∫ a, (∫ s in Ioi (0 : ℝ), (Real.exp (-l * s) : ℂ) *
        ((Real.cos (ω a * s) : ℂ) * p a)) ∂μ := integral_integral_swap hi
    _ = ∫ a, (l : ℂ) * ((((ω a ^ 2 + l ^ 2)⁻¹ : ℝ) : ℂ) * p a) ∂μ := by
      congr 1
      funext a
      simp only [← mul_assoc]
      rw [integral_mul_const, laplace_cos (ω a) hl]
      push_cast
      ring
    _ = _ := integral_const_mul _ _

end HearingTetrahedra.Wave.LocalModel
