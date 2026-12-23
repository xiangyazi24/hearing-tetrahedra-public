import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Linear coordinates for the directions of a retraced ray

Half-turn case. The direction variables of the wedge front are the common component `d 0` along
the edge and the two angular components `d 1`, `d 2`. For a closure by a half-turn the
difference of the two transverse frequencies is a linear function `w` of these variables, and a
third linear coordinate `u` is the sine of the angle on the circle of closed directions. The
Jacobian is `1 / (2 σ)`.
-/

noncomputable section

open Function MeasureTheory Set

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The plane of positions in a section, and of transverse frequency differences. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The direction variables as functions of the frequency difference `w` and of the
circle coordinate `u`. -/
def sectionChart (σ c : ℝ) (z : Plane × ℝ) : Fin 3 → ℝ :=
  ![z.1 1 / (2 * σ) + c * z.2, -z.1 0 / (2 * σ) - σ * z.2, -z.1 0 / (2 * σ) + σ * z.2]

/-- The inverse chart. -/
def sectionCoordinates (σ c : ℝ) (d : Fin 3 → ℝ) : Plane × ℝ :=
  (WithLp.toLp 2 ![-σ * (d 1 + d 2), 2 * σ * d 0 + c * (d 1 - d 2)], (d 2 - d 1) / (2 * σ))

/-- The inverse chart is continuous. -/
theorem continuous_sectionCoordinates (σ c : ℝ) : Continuous (sectionCoordinates σ c) := by
  refine Continuous.prodMk ?_ (by fun_prop)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The coordinates determine the point. -/
theorem sectionCoordinates_chart {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (z : Plane × ℝ) :
    sectionCoordinates σ c (sectionChart σ c z) = z := by
  have h := hσ.ne'
  refine Prod.ext (PiLp.ext fun i => ?_) ?_
  · fin_cases i
    · simp only [sectionCoordinates, sectionChart, Matrix.cons_val]
      field_simp
      simp
    · simp only [sectionCoordinates, sectionChart, Matrix.cons_val]
      field_simp
      simp
      field_simp
      ring
  · simp only [sectionCoordinates, sectionChart, Matrix.cons_val]
    field_simp
    ring

/-- The matrix of the chart, with the circle coordinate first. -/
private def chartMatrix (σ c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c, 0, 1 / (2 * σ); -σ, -(1 / (2 * σ)), 0; σ, -(1 / (2 * σ)), 0]

private theorem det_chartMatrix {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (chartMatrix σ c).det = 1 / (2 * σ) := by
  have h := hσ.ne'
  rw [chartMatrix, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  field_simp
  ring

private theorem chartMatrix_apply (σ c : ℝ) (u : ℝ) (w : Plane) :
    Matrix.toLin' (chartMatrix σ c)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (u, WithLp.ofLp w)) =
        sectionChart σ c (w, u) := by
  have h0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (u, WithLp.ofLp w) =
      ![u, w 0, w 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h0, Matrix.toLin'_apply]
  funext i
  fin_cases i <;>
    simp [chartMatrix, sectionChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The integral over the direction variables in the chart. -/
theorem integral_sectionChart {σ : ℝ} (hσ : 0 < σ) (c : ℝ) {f : (Fin 3 → ℝ) → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫ d, f d = ((1 / (2 * σ) : ℝ) : ℂ) * ∫ u : ℝ, ∫ w : Plane, f (sectionChart σ c (w, u)) := by
  have hdet : (chartMatrix σ c).det ≠ 0 := by
    rw [det_chartMatrix hσ]
    positivity
  let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := Matrix.toLin' (chartMatrix σ c)
  have hT : Continuous T := (Matrix.toLin' (chartMatrix σ c)).continuous_of_finiteDimensional
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  have h1 : ∫ v, f (T v) = ((2 * σ : ℝ) : ℂ) * ∫ d, f d := by
    have h2 := integral_map (μ := volume) (φ := T) hT.aemeasurable (f := f)
      hf.aestronglyMeasurable
    rw [← h2]
    change ∫ y, f y ∂Measure.map (Matrix.toLin' (chartMatrix σ c)) volume = _
    rw [hmap, integral_smul_measure, det_chartMatrix hσ, one_div, inv_inv,
      abs_of_pos (by positivity), ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h3 : ∫ v, f (T v) = ∫ z : ℝ × (Fin 2 → ℝ), f (T (e z)) :=
    (he.integral_comp' (g := fun v => f (T v))).symm
  have hint : Integrable fun v => f (T v) := by
    have h4 : Integrable f (Measure.map T volume) := by
      change Integrable f (Measure.map (Matrix.toLin' (chartMatrix σ c)) volume)
      rw [hmap]
      exact (hf.integrable_of_hasCompactSupport hc).smul_measure ENNReal.ofReal_ne_top
    exact h4.comp_measurable hT.measurable
  have h5 : Integrable fun z : ℝ × (Fin 2 → ℝ) => f (T (e z)) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hint
  have h6 : ∫ v, f (T v) = ∫ u : ℝ, ∫ w : Plane, f (sectionChart σ c (w, u)) := by
    refine h3.trans ((integral_prod _ h5).trans ?_)
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have h7 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integral_comp'
      (g := fun w : Fin 2 → ℝ => f (T (e (u, w))))
    refine h7.symm.trans (integral_congr_ae (ae_of_all _ fun w => ?_))
    exact congrArg f (chartMatrix_apply σ c u w)
  rw [← h6, h1, ← mul_assoc, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (by positivity),
    Complex.ofReal_one, one_mul]

end HearingTetrahedra.Wave.RowEvaluation
