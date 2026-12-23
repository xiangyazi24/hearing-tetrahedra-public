import HearingTetrahedra.Wave.RowEvaluation.ChainPath

/-!
# The composition of gaps as an integral over the mode vectors

The composition of the operators of successive gaps is the integral of the contributions of the
mode vectors. The contribution of a mode vector is a product over the marks between the gaps.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {r : ℕ} {B M : ℝ}

/-- The bound for the contributions is integrable over the mode vectors. -/
theorem PathBound.integrable_bound {F : Fin r → GapModes} {t : Fin r → ℝ → ℂ}
    {X : Fin r → Point → ℂ} (hP : PathBound F t X B M) :
    Integrable (fun n : Fin r → ModeIndex =>
      ∏ j, (‖t j ((F j).frequency (n j))‖ * (B * B * M))) (Measure.pi fun j => (F j).measure) :=
  Integrable.fintype_prod fun j => (hP.integrable_test j).norm.mul_const _

/-- The operator of a gap with a bounded function is measurable. -/
theorem measurable_gapOp (F : GapModes) {t : ℝ → ℂ} (ht : Measurable t) {X : Point → ℂ}
    (hX : Measurable X) {h : Point → ℂ} (hh : Measurable h) :
    Measurable (gapOp F t fun y => X y * h y) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right (f := fun z a => stepTerm F t X a h z)
  apply Measurable.stronglyMeasurable
  exact (measurable_stepTerm F ht hX (P := Unit) (Φ := fun q => h q.2)
    (hh.comp measurable_snd)).comp (f := fun q : Point × ModeIndex => (((), q.2), q.1))
      (by fun_prop)

/-- The operator of a gap with bounded modes is bounded in the supremum norm. -/
theorem norm_gapOp_le {F : GapModes} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B)
    {t : ℝ → ℂ} (ht : Integrable (fun a => t (F.frequency a)) F.measure) {X : Point → ℂ}
    (hX : Integrable X) (hM : ∫ x, ‖X x‖ ≤ M) {h : Point → ℂ} {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ y, ‖h y‖ ≤ H) (z : Point) : ‖gapOp F t (fun y => X y * h y) z‖ ≤
      (∫ a, ‖t (F.frequency a)‖ ∂F.measure) * (B * B * M) * H := by
  refine (norm_integral_le_of_norm_le ((ht.norm.mul_const _).mul_const _)
    (ae_of_all _ fun a => norm_stepTerm_le hB0 hB hX hM t a hH0 hH z)).trans_eq ?_
  rw [integral_mul_const, integral_mul_const]

/-- The composition of gaps is the integral over the mode vectors. -/
theorem pathOp_eq : ∀ {r : ℕ} {F : Fin r → GapModes} {t : Fin r → ℝ → ℂ}
    {X : Fin r → Point → ℂ}, PathBound F t X B M → ∀ {h : Point → ℂ}, Measurable h →
      ∀ {H : ℝ}, 0 ≤ H → (∀ y, ‖h y‖ ≤ H) → ∀ z, pathOp r F t X h z =
        ∫ n, pathTerm r F t X n h z ∂Measure.pi fun j => (F j).measure
  | 0, F, t, X, _, h, _, _, _, _, z => by
    simp only [pathOp, pathTerm]
    rw [Measure.pi_of_empty _ (fun j => j.elim0), integral_const]
    simp
  | r + 1, F, t, X, hP, h, hh, H, hH0, hH, z => by
    let c := ‖(1 : ℂ)‖ * (B * B * M)
    have hstep (a : ModeIndex) (y : Point) : ‖stepTerm (F 0) (t 0) (X 0) a h y‖ ≤
        ‖t 0 ((F 0).frequency a)‖ * (B * B * M) * H :=
      norm_stepTerm_le hP.1 (hP.3 0) (hP.5 0) (hP.6 0) (t 0) a hH0 hH y
    have hT0 : 0 ≤ ∫ a, ‖t 0 ((F 0).frequency a)‖ ∂(F 0).measure :=
      integral_nonneg fun a => norm_nonneg _
    have hc : 0 ≤ B * B * M := mul_nonneg (mul_nonneg hP.1 hP.1) hP.2
    have hS : Measurable fun q : ModeIndex × Point =>
        stepTerm (F 0) (t 0) (X 0) q.1 h q.2 :=
      (measurable_stepTerm (F 0) (hP.7 0) (hP.4 0) (P := Unit) (Φ := fun q => h q.2)
        (hh.comp measurable_snd)).comp (f := fun q : ModeIndex × Point => (((), q.1), q.2))
          (by fun_prop)
    have h1 := pathOp_eq hP.tail (measurable_gapOp (F 0) (hP.7 0) (hP.4 0) hh)
      (mul_nonneg (mul_nonneg hT0 hc) hH0)
      (norm_gapOp_le hP.1 (hP.3 0) (hP.8 0) (hP.5 0) (hP.6 0) hH0 hH) z
    let f : ModeIndex × (Fin r → ModeIndex) → ℂ := fun q =>
      pathTerm r (fun j => F j.succ) (fun j => t j.succ) (fun j => X j.succ) q.2
        (stepTerm (F 0) (t 0) (X 0) q.1 h) z
    have h2 (n : Fin r → ModeIndex) : pathTerm r (fun j => F j.succ) (fun j => t j.succ)
        (fun j => X j.succ) n (gapOp (F 0) (t 0) fun y => X 0 y * h y) z =
          ∫ a, f (a, n) ∂(F 0).measure :=
      pathTerm_integral hP.tail n hS
        (((hP.8 0).norm.mul_const (B * B * M)).mul_const H) hstep z
    have hfm : Measurable f := (measurable_pathTerm hP.tail.7 hP.tail.4 hS).comp
      (f := fun q : ModeIndex × (Fin r → ModeIndex) => ((q.1, q.2), z)) (by fun_prop)
    have hfi : Integrable f ((F 0).measure.prod (Measure.pi fun j => (F j.succ).measure)) := by
      refine ((((hP.8 0).norm.mul_const (B * B * M)).mul_const H).mul_prod
        hP.tail.integrable_bound).mono' hfm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
      refine (norm_pathTerm_le hP.tail q.2 (mul_nonneg (mul_nonneg (norm_nonneg _) hc) hH0)
        (hstep q.1) z).trans_eq (mul_comm _ _)
    have hmp := measurePreserving_piFinSuccAbove (fun j : Fin (r + 1) => (F j).measure) 0
    simp only [Fin.zero_succAbove] at hmp
    have h3 := hmp.integral_comp' f
    calc pathOp (r + 1) F t X h z = _ := h1
      _ = ∫ n, ∫ a, f (a, n) ∂(F 0).measure ∂Measure.pi fun j => (F j.succ).measure :=
          integral_congr_ae (ae_of_all _ h2)
      _ = ∫ q, f q ∂((F 0).measure.prod (Measure.pi fun j => (F j.succ).measure)) :=
          (integral_prod_symm f hfi).symm
      _ = _ := h3.symm
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun n => ?_)
          simp only [f, pathTerm, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
          rfl

/-- The contributions are homogeneous. -/
theorem pathTerm_smul : ∀ {r : ℕ} (F : Fin r → GapModes) (t : Fin r → ℝ → ℂ)
    (X : Fin r → Point → ℂ) (n : Fin r → ModeIndex) (c : ℂ) (h : Point → ℂ) (z : Point),
      pathTerm r F t X n (fun y => c * h y) z = c * pathTerm r F t X n h z
  | 0, _, _, _, _, _, _, _ => rfl
  | r + 1, F, t, X, n, c, h, z => by
    have h1 : stepTerm (F 0) (t 0) (X 0) (n 0) (fun y => c * h y) =
        fun y => c * stepTerm (F 0) (t 0) (X 0) (n 0) h y := by
      funext y
      have h2 : ∫ x, conj ((F 0).mode (n 0) x) * (X 0 x * (c * h x)) =
          c * ∫ x, conj ((F 0).mode (n 0) x) * (X 0 x * h x) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        beta_reduce
        ring
      rw [stepTerm, h2, stepTerm]
      ring
    simp only [pathTerm]
    rw [h1]
    exact pathTerm_smul _ _ _ _ c _ z

/-- The contribution of a mode vector that starts with a mode is a product over the marks. -/
theorem pathTerm_mode : ∀ {r : ℕ} (F : Fin (r + 1) → GapModes) (t : Fin (r + 1) → ℝ → ℂ)
    (X : Fin (r + 1) → Point → ℂ) (n : Fin (r + 1) → ModeIndex) (z : Point),
      pathTerm r (fun j => F j.succ) (fun j => t j.succ) (fun j => X j.succ) (fun j => n j.succ)
        ((F 0).mode (n 0)) z =
          (∏ j : Fin r, (t j.succ ((F j.succ).frequency (n j.succ)) *
            ∫ x, (F j.castSucc).mode (n j.castSucc) x *
              conj ((F j.succ).mode (n j.succ) x) * X j.succ x)) *
                (F (Fin.last r)).mode (n (Fin.last r)) z
  | 0, F, t, X, n, z => by simp [pathTerm]
  | r + 1, F, t, X, n, z => by
    have h1 : stepTerm (F (0 : Fin (r + 1)).succ) (t (0 : Fin (r + 1)).succ)
        (X (0 : Fin (r + 1)).succ) (n (0 : Fin (r + 1)).succ) ((F 0).mode (n 0)) = fun y =>
          (t (0 : Fin (r + 1)).succ ((F (0 : Fin (r + 1)).succ).frequency
            (n (0 : Fin (r + 1)).succ)) * ∫ x, (F 0).mode (n 0) x *
            conj ((F (0 : Fin (r + 1)).succ).mode
              (n (0 : Fin (r + 1)).succ) x) * X (0 : Fin (r + 1)).succ x) *
                (F (0 : Fin (r + 1)).succ).mode (n (0 : Fin (r + 1)).succ) y := by
      funext y
      have h2 : ∫ x, conj ((F (0 : Fin (r + 1)).succ).mode (n (0 : Fin (r + 1)).succ) x) *
          (X (0 : Fin (r + 1)).succ x * (F 0).mode (n 0) x) =
            ∫ x, (F 0).mode (n 0) x * conj ((F (0 : Fin (r + 1)).succ).mode
              (n (0 : Fin (r + 1)).succ) x) * X (0 : Fin (r + 1)).succ x := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        beta_reduce
        ring
      rw [stepTerm, h2]
      ring
    simp only [pathTerm]
    rw [h1, pathTerm_smul]
    have h3 := pathTerm_mode (fun j => F j.succ) (fun j => t j.succ) (fun j => X j.succ)
      (fun j => n j.succ) z
    rw [h3, Fin.prod_univ_succ (n := r)]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
    ring

end HearingTetrahedra.Wave.RowEvaluation
