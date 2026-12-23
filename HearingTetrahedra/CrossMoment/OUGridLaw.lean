import HearingTetrahedra.CrossMoment.OUStopped
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! # Product realization of the stopped Gaussian grid

The recursively integrated transition is the expectation on one finite
product of independent two-dimensional normals. The recursion stops at
the first observed point outside the guard, not at a putative continuous
exit time.
-/
noncomputable section
namespace HearingTetrahedra.CrossMoment.OUGridLaw
open MeasureTheory OUStopped

abbrev Tape (n : ℕ) := Fin n → Plane
abbrev law (n : ℕ) : Measure (Tape n) := Measure.pi (fun _ => noise)

/-- Tail samples, with the first position removed. -/
def tail {n : ℕ} (q : Tape (n+1)) : Tape n :=
  fun j => q ((0 : Fin (n+1)).succAbove j)

open Classical in
/-- Stopped payoff on the finite independent noise record. -/
def payoff (D : Set Plane) (h w : ℝ) (f : Plane → ℝ) :
    (n : ℕ) → Plane → Tape n → ℝ
  | 0, x, _ => f x
  | n+1, x, q =>
      if x ∈ D then w * payoff D h w f n (jump h x (q 0)) (tail q) else f x

private theorem tail_meas (n : ℕ) : Measurable (@tail n) := by
  exact measurable_pi_iff.mpr fun i => measurable_pi_apply _

private theorem jump_joint (h : ℝ) : Measurable (Function.uncurry (jump h)) := by
  change Measurable (fun p : Plane × Plane => fun i : Fin 2 =>
    Real.exp (-h)*p.1 i + Real.sqrt (1-Real.exp (-2*h))*p.2 i)
  fun_prop

/-- Joint measurability in the starting point and all innovations. -/
theorem payoff_meas {D : Set Plane} (hD : MeasurableSet D) (h w : ℝ)
    {f : Plane → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (Function.uncurry (payoff D h w f n)) := by
  induction n with
  | zero => exact hf.comp measurable_fst
  | succ n ih =>
    have j : Measurable (fun p : Plane × Tape (n+1) => jump h p.1 (p.2 0)) :=
      (jump_joint h).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    have t : Measurable (fun p : Plane × Tape (n+1) => tail p.2) :=
      (tail_meas n).comp measurable_snd
    classical
    change Measurable (fun p : Plane × Tape (n+1) => if p.1 ∈ D then
      w * payoff D h w f n (jump h p.1 (p.2 0)) (tail p.2) else f p.1)
    exact Measurable.ite (measurable_fst hD)
      (measurable_const.mul (ih.comp (j.prodMk t))) (hf.comp measurable_fst)

theorem payoff_bound {D : Set Plane} (h w : ℝ) {f : Plane → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (n : ℕ) (x : Plane) (q : Tape n) :
    |payoff D h w f n x q| ≤ max 1 |w| ^ n * B := by
  have hw : 0 ≤ max (1:ℝ) |w| := zero_le_one.trans (le_max_left _ _)
  induction n generalizing x with
  | zero => simpa [payoff] using hf x
  | succ n ih =>
    by_cases hx : x ∈ D
    · simp only [payoff,if_pos hx,abs_mul]
      calc
        _ ≤ |w| * (max 1 |w|^n*B) :=
          mul_le_mul_of_nonneg_left (ih (jump h x (q 0)) (tail q)) (abs_nonneg _)
        _ ≤ max 1 |w| * (max 1 |w|^n*B) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    · simp only [payoff,if_neg hx]
      exact (hf x).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (one_le_pow₀ (le_max_left (1:ℝ) |w|) : 1 ≤ max 1 |w|^(n+1)) hB)

/-- Taking out the first sample gives precisely the transition integral
from the stopped-grid recurrence. -/
theorem expectation {D : Set Plane} (hD : MeasurableSet D) (h w : ℝ)
    {f : Plane → ℝ} (hf : Test f) (n : ℕ) (x : Plane) :
    (∫ q, payoff D h w f n x q ∂law n) = evolve D h w f n x := by
  classical
  induction n generalizing x with
  | zero => simp [payoff,evolve]
  | succ n ih =>
    by_cases hx : x ∈ D
    · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Plane) 0
      let μ : Measure (Plane × Tape n) := noise.prod (law n)
      have hpres : MeasurePreserving e (law (n+1)) μ :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => noise) 0
      let g : Plane × Tape n → ℝ := fun p =>
        payoff D h w f n (jump h x p.1) p.2
      have hg : Measurable g := (payoff_meas hD h w hf.1 n).comp
        ((((jump_joint h).comp (measurable_const.prodMk measurable_fst))).prodMk measurable_snd)
      obtain ⟨B,hB,hfB⟩ := hf.2
      have hgi : Integrable g μ := (integrable_const (max (1:ℝ) |w|^n*B)).mono'
        hg.aestronglyMeasurable (.of_forall fun p => by
          simpa only [g,Real.norm_eq_abs] using payoff_bound h w hB hfB n (jump h x p.1) p.2)
      have eq (q : Tape (n+1)) : payoff D h w f (n+1) x q = w * g (e q) := by
        simp only [payoff,if_pos hx,g,e,MeasurableEquiv.piFinSuccAbove]; rfl
      simp_rw [eq]
      rw [integral_const_mul,hpres.integral_comp' g,integral_prod g hgi]
      simp only [g]
      simp_rw [ih]
      simp only [evolve,advance,if_pos hx]
    · rw [frozen h w f hx (n+1)]
      simp [payoff,hx]

end HearingTetrahedra.CrossMoment.OUGridLaw
