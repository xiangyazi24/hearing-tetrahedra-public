import HearingTetrahedra.Wave.RowEvaluation.GapOperator

/-!
# Successive gaps with bounded modes

For gaps with bounded modes the composition of the operators of successive gaps, with a
multiplication by an integrable function before every gap, is an absolutely convergent integral
over the mode vectors.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The contribution of one mode to the operator of one gap after the multiplication by `X`. -/
def stepTerm (F : GapModes) (t : ℝ → ℂ) (X : Point → ℂ) (a : ModeIndex) (h : Point → ℂ)
    (z : Point) : ℂ :=
  t (F.frequency a) * (F.mode a z * ∫ y, conj (F.mode a y) * (X y * h y))

/-- The composition of the operators of successive gaps. -/
def pathOp : (r : ℕ) → (Fin r → GapModes) → (Fin r → ℝ → ℂ) → (Fin r → Point → ℂ) →
    (Point → ℂ) → Point → ℂ
  | 0, _, _, _, h => h
  | r + 1, F, t, X, h => pathOp r (fun j => F j.succ) (fun j => t j.succ) (fun j => X j.succ)
      (gapOp (F 0) (t 0) fun y => X 0 y * h y)

/-- The contribution of one mode vector to the composition. -/
def pathTerm : (r : ℕ) → (Fin r → GapModes) → (Fin r → ℝ → ℂ) → (Fin r → Point → ℂ) →
    (Fin r → ModeIndex) → (Point → ℂ) → Point → ℂ
  | 0, _, _, _, _, h => h
  | r + 1, F, t, X, n, h => pathTerm r (fun j => F j.succ) (fun j => t j.succ)
      (fun j => X j.succ) (fun j => n j.succ) (stepTerm (F 0) (t 0) (X 0) (n 0) h)

/-- The bounds for successive gaps: modes bounded by `B`, multipliers with integral at most
`M`, and integrable functions of the frequencies. -/
structure PathBound {r : ℕ} (F : Fin r → GapModes) (t : Fin r → ℝ → ℂ) (X : Fin r → Point → ℂ)
    (B M : ℝ) : Prop where
  /-- The first bound is nonnegative. -/
  zero_le : 0 ≤ B
  /-- The second bound is nonnegative. -/
  zero_le' : 0 ≤ M
  /-- The modes are bounded. -/
  mode_le : ∀ j a x, ‖(F j).mode a x‖ ≤ B
  /-- The multipliers are measurable. -/
  measurable : ∀ j, Measurable (X j)
  /-- The multipliers are integrable. -/
  integrable : ∀ j, Integrable (X j)
  /-- The multipliers have bounded integrals. -/
  integral_le : ∀ j, ∫ x, ‖X j x‖ ≤ M
  /-- The functions of the frequencies are measurable. -/
  measurable_test : ∀ j, Measurable (t j)
  /-- The functions of the frequencies are integrable. -/
  integrable_test : ∀ j, Integrable (fun a => t j ((F j).frequency a)) (F j).measure

variable {r : ℕ} {B M : ℝ}

/-- The bounds pass to the later gaps. -/
theorem PathBound.tail {F : Fin (r + 1) → GapModes} {t : Fin (r + 1) → ℝ → ℂ}
    {X : Fin (r + 1) → Point → ℂ} (h : PathBound F t X B M) :
    PathBound (fun j => F j.succ) (fun j => t j.succ) (fun j => X j.succ) B M :=
  ⟨h.1, h.2, fun _ => h.3 _, fun _ => h.4 _, fun _ => h.5 _, fun _ => h.6 _, fun _ => h.7 _,
    fun _ => h.8 _⟩

private theorem norm_coef_le {F : GapModes} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B)
    {X : Point → ℂ} (hX : Integrable X) (hM : ∫ x, ‖X x‖ ≤ M) (a : ModeIndex) {h : Point → ℂ}
    {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ y, ‖h y‖ ≤ H) :
    ‖∫ y, conj (F.mode a y) * (X y * h y)‖ ≤ B * M * H := by
  refine (norm_integral_le_of_norm_le (hX.norm.const_mul (B * H)) (ae_of_all _ fun y => ?_)).trans
    ?_
  · rw [norm_mul, norm_mul, RCLike.norm_conj]
    calc _ ≤ B * (‖X y‖ * H) := by
          gcongr
          · exact hB a y
          · exact hH y
      _ = _ := by ring
  · rw [integral_const_mul]
    calc _ ≤ B * H * M := by gcongr
      _ = _ := by ring

/-- One step is bounded by the function of the frequency. -/
theorem norm_stepTerm_le {F : GapModes} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B)
    {X : Point → ℂ} (hX : Integrable X) (hM : ∫ x, ‖X x‖ ≤ M) (t : ℝ → ℂ) (a : ModeIndex)
    {h : Point → ℂ} {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ y, ‖h y‖ ≤ H) (z : Point) :
    ‖stepTerm F t X a h z‖ ≤ ‖t (F.frequency a)‖ * (B * B * M) * H := by
  have hM0 : 0 ≤ M := (integral_nonneg fun x => norm_nonneg _).trans hM
  rw [stepTerm, norm_mul, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc _ ≤ B * (B * M * H) := mul_le_mul (hB a z) (norm_coef_le hB0 hB hX hM a hH0 hH)
        (norm_nonneg _) hB0
    _ = _ := by ring

/-- One step depends measurably on all variables. -/
theorem measurable_stepTerm (F : GapModes) {t : ℝ → ℂ} (ht : Measurable t) {X : Point → ℂ}
    (hX : Measurable X) {P : Type} [MeasurableSpace P] {Φ : P × Point → ℂ} (hΦ : Measurable Φ) :
    Measurable fun q : (P × ModeIndex) × Point =>
      stepTerm F t X q.1.2 (fun y => Φ (q.1.1, y)) q.2 := by
  have h1 : Measurable fun q : P × ModeIndex =>
      ∫ y, conj (F.mode q.2 y) * (X y * Φ (q.1, y)) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
      (f := fun (q : P × ModeIndex) (y : Point) => conj (F.mode q.2 y) * (X y * Φ (q.1, y)))
    apply Measurable.stronglyMeasurable
    refine (Complex.continuous_conj.measurable.comp (F.measurable_mode.comp
      (f := fun z : (P × ModeIndex) × Point => (z.1.2, z.2)) (by fun_prop))).mul ?_
    exact (hX.comp measurable_snd).mul (hΦ.comp (by fun_prop))
  refine (ht.comp (F.measurable_frequency.comp (by fun_prop))).mul ?_
  exact (F.measurable_mode.comp (f := fun z : (P × ModeIndex) × Point => (z.1.2, z.2))
    (by fun_prop)).mul (h1.comp measurable_fst)

/-- A mode vector contributes at most the product of its functions of the frequencies. -/
theorem norm_pathTerm_le : ∀ {r : ℕ} {F : Fin r → GapModes} {t : Fin r → ℝ → ℂ}
    {X : Fin r → Point → ℂ}, PathBound F t X B M → ∀ (n : Fin r → ModeIndex) {h : Point → ℂ}
      {H : ℝ}, 0 ≤ H → (∀ y, ‖h y‖ ≤ H) → ∀ z, ‖pathTerm r F t X n h z‖ ≤
        (∏ j, (‖t j ((F j).frequency (n j))‖ * (B * B * M))) * H
  | 0, _, _, _, _, _, _, _, _, hH, z => by simpa [pathTerm] using hH z
  | r + 1, F, t, X, hP, n, h, H, hH0, hH, z => by
    have hc : 0 ≤ B * B * M := mul_nonneg (mul_nonneg hP.1 hP.1) hP.2
    have h1 := norm_pathTerm_le hP.tail (fun j => n j.succ)
      (mul_nonneg (mul_nonneg (norm_nonneg (t 0 ((F 0).frequency (n 0)))) hc) hH0)
      (norm_stepTerm_le hP.1 (hP.3 0) (hP.5 0) (hP.6 0) (t 0) (n 0) hH0 hH) z
    refine h1.trans_eq ?_
    rw [Fin.prod_univ_succ]
    ring

/-- The contribution of a mode vector depends measurably on all variables. -/
theorem measurable_pathTerm : ∀ {r : ℕ} {F : Fin r → GapModes} {t : Fin r → ℝ → ℂ}
    {X : Fin r → Point → ℂ}, (∀ j, Measurable (t j)) → (∀ j, Measurable (X j)) →
      ∀ {P : Type} [MeasurableSpace P] {Φ : P × Point → ℂ}, Measurable Φ →
        Measurable fun q : (P × (Fin r → ModeIndex)) × Point =>
          pathTerm r F t X q.1.2 (fun y => Φ (q.1.1, y)) q.2
  | 0, _, _, _, _, _, _, _, _, hΦ => hΦ.comp (by fun_prop)
  | r + 1, F, t, X, ht, hX, P, _, Φ, hΦ => by
    have h1 := measurable_pathTerm (F := fun j => F j.succ) (fun j => ht j.succ)
      (fun j => hX j.succ) (measurable_stepTerm (F 0) (ht 0) (hX 0) hΦ)
    exact h1.comp (g := fun q : ((P × ModeIndex) × (Fin r → ModeIndex)) × Point => _)
      (f := fun q : (P × (Fin (r + 1) → ModeIndex)) × Point =>
        (((q.1.1, q.1.2 0), fun j => q.1.2 j.succ), q.2)) (by fun_prop)

/-- A superposition of functions passes through one step. -/
theorem stepTerm_integral {F : GapModes} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B)
    {X : Point → ℂ} (hXm : Measurable X) (hX : Integrable X) (t : ℝ → ℂ) (b : ModeIndex)
    {P : Type} [MeasurableSpace P] {ν : Measure P} [SFinite ν] {Φ : P × Point → ℂ}
    (hΦ : Measurable Φ) {θ : P → ℝ} (hθ : Integrable θ ν)
    (hb : ∀ a y, ‖Φ (a, y)‖ ≤ θ a) (z : Point) :
    stepTerm F t X b (fun y => ∫ a, Φ (a, y) ∂ν) z =
      ∫ a, stepTerm F t X b (fun y => Φ (a, y)) z ∂ν := by
  have hi : Integrable (fun q : P × Point =>
      conj (F.mode b q.2) * (X q.2 * Φ q)) (ν.prod volume) := by
    refine (hθ.mul_prod (hX.norm.const_mul B)).mono' ?_ (ae_of_all _ fun q => ?_)
    · exact ((Complex.continuous_conj.measurable.comp ((F.measurable_apply b).comp
        measurable_snd)).mul ((hXm.comp measurable_snd).mul hΦ)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, RCLike.norm_conj]
      calc _ ≤ B * (‖X q.2‖ * θ q.1) := by
            gcongr
            · exact hB b q.2
            · exact hb q.1 q.2
        _ = _ := by ring
  have h1 := integral_integral_swap (f := fun (a : P) (y : Point) =>
    conj (F.mode b y) * (X y * Φ (a, y))) hi
  simp only [integral_const_mul] at h1
  unfold stepTerm
  rw [← h1, integral_const_mul, integral_const_mul]

/-- A superposition of functions passes through the contribution of a mode vector. -/
theorem pathTerm_integral : ∀ {r : ℕ} {F : Fin r → GapModes} {t : Fin r → ℝ → ℂ}
    {X : Fin r → Point → ℂ}, PathBound F t X B M → ∀ (n : Fin r → ModeIndex)
      {ν : Measure ModeIndex} [SFinite ν] {Φ : ModeIndex × Point → ℂ}, Measurable Φ →
        ∀ {θ : ModeIndex → ℝ}, Integrable θ ν → (∀ a y, ‖Φ (a, y)‖ ≤ θ a) → ∀ z,
          pathTerm r F t X n (fun y => ∫ a, Φ (a, y) ∂ν) z =
            ∫ a, pathTerm r F t X n (fun y => Φ (a, y)) z ∂ν
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | r + 1, F, t, X, hP, n, ν, _, Φ, hΦ, θ, hθ, hb, z => by
    have h1 := funext (stepTerm_integral hP.1 (hP.3 0) (hP.4 0) (hP.5 0) (t 0) (n 0) hΦ hθ hb)
    have h2 : Measurable fun q : ModeIndex × Point =>
        stepTerm (F 0) (t 0) (X 0) (n 0) (fun y => Φ (q.1, y)) q.2 :=
      (measurable_stepTerm (F 0) (hP.7 0) (hP.4 0) hΦ).comp
        (f := fun q : ModeIndex × Point => ((q.1, n 0), q.2)) (by fun_prop)
    have h3 := pathTerm_integral hP.tail (fun j => n j.succ) h2 (hθ.const_mul
      (‖t 0 ((F 0).frequency (n 0))‖ * (B * B * M))) (fun a y =>
        norm_stepTerm_le hP.1 (hP.3 0) (hP.5 0) (hP.6 0) (t 0) (n 0)
          ((norm_nonneg _).trans (hb a 0)) (hb a) y) z
    simp only [pathTerm]
    rw [h1]
    exact h3

end HearingTetrahedra.Wave.RowEvaluation
