import HearingTetrahedra.Wave.RowEvaluation.PathBounds

/-!
# The last gap of a path

The composition of the operators of successive gaps ends with the operator of the last gap.
-/

noncomputable section

open MeasureTheory Set Function
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The last gap acts last. -/
theorem pathOp_last : ∀ (r : ℕ) (F : Fin (r + 1) → GapModes) (t : Fin (r + 1) → ℝ → ℂ)
    (X : Fin (r + 1) → Point → ℂ) (h : Point → ℂ),
      pathOp (r + 1) F t X h = gapOp (F (Fin.last r)) (t (Fin.last r)) fun y =>
        X (Fin.last r) y * pathOp r (fun j => F j.castSucc) (fun j => t j.castSucc)
          (fun j => X j.castSucc) h y
  | 0, _, _, _, _ => rfl
  | r + 1, F, t, X, h => by
    rw [pathOp, pathOp_last r]
    rfl

/-- The operator of a gap depends measurably on a parameter and the position. -/
theorem measurable_gapOp_param (F : GapModes) {t : ℝ → ℂ} (ht : Measurable t) {X : Point → ℂ}
    (hX : Measurable X) {P : Type} [MeasurableSpace P] {Φ : P × Point → ℂ} (hΦ : Measurable Φ) :
    Measurable fun q : P × Point => gapOp F t (fun y => X y * Φ (q.1, y)) q.2 := by
  apply StronglyMeasurable.measurable
  refine StronglyMeasurable.integral_prod_right
    (f := fun (q : P × Point) (a : ModeIndex) => stepTerm F t X a (fun y => Φ (q.1, y)) q.2) ?_
  exact ((measurable_stepTerm F ht hX hΦ).comp (f := fun q : (P × Point) × ModeIndex =>
    ((q.1.1, q.2), q.1.2)) (by fun_prop)).stronglyMeasurable

/-- The composition of successive gaps depends measurably on a parameter and the position. -/
theorem measurable_pathOp_param {P : Type} [MeasurableSpace P] {B M : ℝ} : ∀ {r : ℕ}
    {F : Fin r → GapModes} {t : Fin r → ℝ → ℂ} {X : Fin r → Point → ℂ}, PathBound F t X B M →
      ∀ {Φ : P × Point → ℂ}, Measurable Φ →
        Measurable fun q : P × Point => pathOp r F t X (fun y => Φ (q.1, y)) q.2
  | 0, _, _, _, _, _, hΦ => hΦ
  | _ + 1, F, _, _, hP, _, hΦ =>
    measurable_pathOp_param hP.tail (measurable_gapOp_param (F 0) (hP.7 0) (hP.4 0) hΦ)

end HearingTetrahedra.Wave.RowEvaluation
