import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Slicing integrals over finite products, and partial sums

Integrals over `Fin (n + 1) → V` are sliced in the first or the last
variable.  Two consequences are recorded: a product of measures with densities
has the product density, and passing from increments to partial sums preserves a
translation-invariant product measure.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace HearingTetrahedra.BridgeLaw

variable {V : Type*} [MeasurableSpace V]

/-- Tonelli's theorem in the first variable of a finite power. -/
theorem lintegral_pi_cons (μ : Measure V) [SigmaFinite μ] {n : ℕ}
    {G : (Fin (n + 1) → V) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ d, G d ∂Measure.pi (fun _ => μ) =
      ∫⁻ x, ∫⁻ d : Fin n → V, G (Fin.cons x d) ∂Measure.pi (fun _ => μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← h.lintegral_comp hG]
  refine (lintegral_prod _ (hG.comp h.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun x => lintegral_congr fun d => ?_
  exact congrArg G (Fin.insertNth_zero' x d)

/-- Tonelli's theorem in the last variable of a finite power. -/
theorem lintegral_pi_snoc (μ : Measure V) [SigmaFinite μ] {n : ℕ}
    {G : (Fin (n + 1) → V) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ d, G d ∂Measure.pi (fun _ => μ) =
      ∫⁻ x, ∫⁻ d : Fin n → V, G (Fin.snoc (α := fun _ => V) d x)
        ∂Measure.pi (fun _ => μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)).symm
  rw [← h.lintegral_comp hG]
  refine (lintegral_prod _ (hG.comp h.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun x => ?_
  refine lintegral_congr fun d => ?_
  exact congrArg G (Fin.insertNth_last' x d)

/-- Adding a head element is measurable in the tail. -/
theorem measurable_cons (n : ℕ) (x : V) :
    Measurable (fun d : Fin n → V => (Fin.cons x d : Fin (n + 1) → V)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Fin.cons_zero]
    exact measurable_const
  · simp only [Fin.cons_succ]
    exact measurable_pi_apply k

/-- A finite power of a measure with density has the product density. -/
theorem lintegral_pi_withDensity (μ : Measure V) [SigmaFinite μ] {f : V → ℝ≥0∞}
    (hf : Measurable f) (hft : ∀ x, f x < ∞) [SigmaFinite (μ.withDensity f)] :
    ∀ (n : ℕ) {G : (Fin n → V) → ℝ≥0∞}, Measurable G →
      ∫⁻ d, G d ∂Measure.pi (fun _ => μ.withDensity f) =
        ∫⁻ d, (∏ i, f (d i)) * G d ∂Measure.pi (fun _ => μ) := by
  intro n
  induction n with
  | zero =>
      intro G _
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      rw [Measure.pi_of_empty _ isEmptyElim, Measure.pi_of_empty _ isEmptyElim]
  | succ n ih =>
      intro G hG
      have hp : Measurable fun d : Fin (n + 1) → V => (∏ i, f (d i)) * G d := by fun_prop
      rw [lintegral_pi_cons _ hG, lintegral_pi_cons _ hp,
        lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hf.aemeasurable]
      · refine lintegral_congr fun x => ?_
        have hx : Measurable fun d : Fin n → V => G (Fin.cons x d) :=
          hG.comp (measurable_cons n x)
        simp only [Pi.mul_apply]
        have hq : Measurable fun d : Fin n → V => ∏ i, f (d i) := by fun_prop
        rw [ih hx]
        refine (lintegral_const_mul _ (hq.mul hx)).symm.trans ?_
        refine lintegral_congr fun d => ?_
        rw [Fin.prod_univ_succ]
        simp only [Pi.mul_apply, Fin.cons_zero, Fin.cons_succ, mul_assoc]
      · exact Filter.Eventually.of_forall hft

variable [AddCommGroup V] [MeasurableAdd₂ V]

omit [MeasurableSpace V] [MeasurableAdd₂ V] in
/-- Partial sums starting at `a`, after separating the first increment. -/
theorem add_partialSum_cons {n : ℕ} (a x : V) (d : Fin n → V) :
    (fun j : Fin (n + 1) => a + Fin.partialSum (Fin.cons x d : Fin (n + 1) → V) j.succ) =
      Fin.cons (a + x) (fun j : Fin n => (a + x) + Fin.partialSum d j.succ) := by
  funext j
  rw [Fin.partialSum_succ']
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · simp [add_assoc]

/-- Each partial sum is a measurable function of the increments. -/
@[fun_prop]
theorem measurable_partialSum {n : ℕ} (j : Fin (n + 1)) :
    Measurable fun d : Fin n → V => Fin.partialSum d j := by
  refine Fin.induction ?_ (fun k hk => ?_) j
  · simp only [Fin.partialSum_zero]
    exact measurable_const
  · simp only [Fin.partialSum_succ]
    exact hk.add (measurable_pi_apply k)

/-- The partial-sum transformation preserves a translation-invariant product measure. -/
theorem lintegral_partialSum (μ : Measure V) [SigmaFinite μ] [μ.IsAddLeftInvariant] :
    ∀ (n : ℕ) (a : V) {F : (Fin n → V) → ℝ≥0∞}, Measurable F →
      ∫⁻ d, F (fun j => a + Fin.partialSum d j.succ) ∂Measure.pi (fun _ => μ) =
        ∫⁻ w, F w ∂Measure.pi (fun _ => μ) := by
  intro n
  induction n with
  | zero =>
      intro a F _
      exact lintegral_congr fun d => congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
      intro a F hF
      have hs : Measurable fun d : Fin (n + 1) → V =>
          F (fun j => a + Fin.partialSum d j.succ) := by
        refine hF.comp (measurable_pi_iff.mpr fun j => ?_)
        exact (measurable_partialSum j.succ).const_add a
      rw [lintegral_pi_cons μ hs, lintegral_pi_cons μ hF]
      simp_rw [add_partialSum_cons]
      have hx (x : V) := ih (a + x) (hF.comp (measurable_cons n (a + x)))
      simp only [Function.comp_def] at hx
      simp_rw [hx]
      exact lintegral_add_left_eq_self
        (fun x => ∫⁻ w : Fin n → V, F (Fin.cons x w) ∂Measure.pi (fun _ => μ)) a

end HearingTetrahedra.BridgeLaw
