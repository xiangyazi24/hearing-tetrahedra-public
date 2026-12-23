import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # The stopped Euler telescope on a finite Ornstein–Uhlenbeck grid

The transition uses the exact Gaussian OU step for the generator Δ − x·∇.
At the first mesh point outside a guard the endpoint is frozen; the weight
thereafter stops growing. An exit between consecutive mesh points is not
detected by this definition. The terminal exit payoff is kept separately.
-/

noncomputable section

namespace HearingTetrahedra.CrossMoment.OUStopped

open MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev Plane := Fin 2 → ℝ

/-- Two independent real standard normals. -/
abbrev noise : Measure Plane := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)

/-- Exact one-step conditional OU sample with invariant variance one. -/
def jump (h : ℝ) (x z : Plane) (i : Fin 2) : ℝ :=
  Real.exp (-h) * x i + Real.sqrt (1 - Real.exp (-2*h)) * z i

/-- Bounded measurable payoffs suffice on each fixed annular localization. -/
def Test (f : Plane → ℝ) : Prop :=
  Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B

private theorem jump_meas (h : ℝ) :
    Measurable (Function.uncurry (jump h)) := by
  change Measurable (fun p : Plane × Plane => fun i : Fin 2 =>
    Real.exp (-h) * p.1 i + Real.sqrt (1-Real.exp (-2*h)) * p.2 i)
  fun_prop

private theorem test_integrable {f : Plane → ℝ} (hf : Test f) (h : ℝ) (x : Plane) :
    Integrable (fun z => f (jump h x z)) noise := by
  obtain ⟨B,_,H⟩ := hf.2
  have hm : Measurable (fun z => f (jump h x z)) :=
    (hf.1.comp (jump_meas h)).comp measurable_prodMk_left
  exact (integrable_const B).mono' hm.aestronglyMeasurable
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using H (jump h x z))

private theorem abs_expect_le (f : Plane → ℝ) (B : ℝ) (hb : ∀ z, |f z| ≤ B) :
    |∫ z, f z ∂noise| ≤ B := by
  calc
    _ ≤ ∫ z, |f z| ∂noise := by simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ:=noise) f)
    _ ≤ ∫ _z : Plane, B ∂noise := integral_mono_of_nonneg
      (.of_forall fun z => abs_nonneg _) (integrable_const B) (.of_forall hb)
    _ = _ := by simp

/-- One live step earns its weight and uses a fresh independent normal.
A frozen endpoint does neither. -/
def advance (D : Set Plane) (h w : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ := by
  classical
  exact if x ∈ D then w * ∫ z, f (jump h x z) ∂noise else f x

/-- Iterate Gaussian transitions. -/
def evolve (D : Set Plane) (h w : ℝ) (f : Plane → ℝ) : ℕ → Plane → ℝ
  | 0 => f
  | n+1 => advance D h w (evolve D h w f n)

/-- An observed exit freezes its location and its accumulated weight. -/
theorem frozen {D : Set Plane} (h w : ℝ) (f : Plane → ℝ) {x : Plane}
    (hx : x ∉ D) (n : ℕ) : evolve D h w f n x = f x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [evolve,advance,if_neg hx] using ih

private theorem advance_test {D : Set Plane} (hD : MeasurableSet D) (h w : ℝ)
    {f : Plane → ℝ} (hf : Test f) : Test (advance D h w f) := by
  classical
  constructor
  · have joint : StronglyMeasurable (Function.uncurry (fun x z => f (jump h x z))) :=
      (hf.1.comp (jump_meas h)).stronglyMeasurable
    have integ : Measurable (fun x => ∫ z, f (jump h x z) ∂noise) :=
      joint.integral_prod_right.measurable
    exact Measurable.ite hD (measurable_const.mul integ) hf.1
  · obtain ⟨B,b,H⟩ := hf.2
    refine ⟨max (|w| * B) B,b.trans (le_max_right _ _),?_⟩
    intro x
    by_cases hx : x ∈ D
    · simp only [advance,if_pos hx,abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_expect_le _ _ fun z => H (jump h x z))
        (abs_nonneg w)).trans (le_max_left _ _)
    · simpa only [advance,if_neg hx] using (H x).trans (le_max_right (|w| * B) B)

theorem evolve_test {D : Set Plane} (hD : MeasurableSet D) (h w : ℝ)
    {f : Plane → ℝ} (hf : Test f) (n : ℕ) : Test (evolve D h w f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact advance_test hD h w ih

private theorem advance_error {D : Set Plane} {h w : ℝ} (hw : 1 ≤ w)
    {f g : Plane → ℝ} (hf : Test f) (hg : Test g) {B : ℝ} (b : 0 ≤ B)
    (H : ∀ x, |f x - g x| ≤ B) (x : Plane) :
    |advance D h w f x - advance D h w g x| ≤ w*B := by
  classical
  by_cases hx : x ∈ D
  · simp only [advance,if_pos hx,← mul_sub,← integral_sub (test_integrable hf h x)
      (test_integrable hg h x),abs_mul,abs_of_nonneg (zero_le_one.trans hw)]
    exact mul_le_mul_of_nonneg_left (abs_expect_le _ _ fun z => H (jump h x z)) (zero_le_one.trans hw)
  · simp only [advance,if_neg hx]
    exact (H x).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw b)

/-- A one-step bound on live rows propagates through the entire stopped grid.
No local Taylor bound at all is imposed outside the localization. -/
theorem telescope {D : Set Plane} (hD : MeasurableSet D) {h w η : ℝ}
    (hw : 1 ≤ w) (hη : 0 ≤ η) {f : Plane → ℝ} (hf : Test f)
    (localError : ∀ x ∈ D, |w * (∫ z, f (jump h x z) ∂noise) - f x| ≤ η)
    (n : ℕ) (x : Plane) : |evolve D h w f n x - f x| ≤ (n:ℝ)*w^n*η := by
  classical
  have w0 := zero_le_one.trans hw
  induction n generalizing x with
  | zero => simp [evolve]
  | succ n ih =>
    have e : |advance D h w f x - f x| ≤ η := by
      by_cases hx : x ∈ D
      · simpa only [advance,if_pos hx] using localError x hx
      · simp [advance,hx,hη]
    have g := advance_error (D:=D) (h:=h) hw (evolve_test hD h w hf n) hf
      (show 0 ≤ (n:ℝ)*w^n*η by positivity) ih x
    have pay : η ≤ w^(n+1)*η := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ((one_le_pow₀ hw : 1 ≤ w^(n+1))) hη
    calc
      _ = |(advance D h w (evolve D h w f n) x - advance D h w f x) +
           (advance D h w f x - f x)| := by simp only [evolve,sub_add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add g e)
      _ ≤ w * ((n:ℝ)*w^n*η) + w^(n+1)*η := add_le_add le_rfl pay
      _ = _ := by rw [pow_succ,Nat.cast_succ]; ring

private theorem indicator_test {s : Set Plane} (hs : MeasurableSet s) {f : Plane → ℝ}
    (hf : Test f) : Test (s.indicator f) := by
  classical
  obtain ⟨B,b,H⟩ := hf.2
  refine ⟨hf.1.indicator hs,B,b,?_⟩
  intro x
  by_cases hx : x ∈ s
  · simpa [hx] using H x
  · simp [hx,b]

private theorem abs_test {f : Plane → ℝ} (hf : Test f) : Test (fun x => |f x|) := by
  obtain ⟨B,b,H⟩ := hf.2
  exact ⟨hf.1.abs,B,b,fun x => by simpa only [abs_abs] using H x⟩

private theorem evolution_difference {D : Set Plane} (hD : MeasurableSet D)
    {h w : ℝ} (hw : 0 ≤ w) {f g b : Plane → ℝ}
    (hf : Test f) (hg : Test g) (hb : Test b) (H : ∀ x, |f x-g x| ≤ b x)
    (n : ℕ) (x : Plane) :
    |evolve D h w f n x - evolve D h w g n x| ≤ evolve D h w b n x := by
  classical
  induction n generalizing x with
  | zero => exact H x
  | succ n ih =>
    by_cases hx : x ∈ D
    · simp only [evolve,advance,if_pos hx,← mul_sub,abs_mul,abs_of_nonneg hw]
      apply mul_le_mul_of_nonneg_left _ hw
      rw [← integral_sub (test_integrable (evolve_test hD h w hf n) h x)
        (test_integrable (evolve_test hD h w hg n) h x)]
      calc
        _ ≤ ∫ z, |evolve D h w f n (jump h x z) - evolve D h w g n (jump h x z)| ∂noise := by
          simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=noise)
            (fun z => evolve D h w f n (jump h x z) - evolve D h w g n (jump h x z)))
        _ ≤ _ := integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
          (test_integrable (evolve_test hD h w hb n) h x) (.of_forall fun z => ih (jump h x z))
    · simpa only [evolve,advance,if_neg hx] using ih x

private theorem remove_growth {D : Set Plane} (hD : MeasurableSet D) {h w : ℝ}
    (hw : 1 ≤ w) {b : Plane → ℝ} (hb : Test b) (b0 : ∀ x, 0 ≤ b x)
    (n : ℕ) (x : Plane) :
    evolve D h w b n x ≤ w^n * evolve D h 1 b n x := by
  classical
  have w0 := zero_le_one.trans hw
  induction n generalizing x with
  | zero => simp [evolve]
  | succ n ih =>
    by_cases hx : x ∈ D
    · simp only [evolve,advance,if_pos hx,one_mul]
      calc
        _ ≤ w * ∫ z, w^n * evolve D h 1 b n (jump h x z) ∂noise := by
          apply mul_le_mul_of_nonneg_left _ w0
          exact integral_mono (test_integrable (evolve_test hD h w hb n) h x)
            ((test_integrable (evolve_test hD h 1 hb n) h x).const_mul (w^n))
            (fun z => ih (jump h x z))
        _ = _ := by rw [integral_const_mul,pow_succ]; ring
    · rw [frozen _ _ _ hx,frozen _ _ _ hx]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ((one_le_pow₀ hw : 1 ≤ w^(n+1))) (b0 x)

/-- Terminal values are set to zero precisely on detected exits. Their
contribution is bounded by the frozen endpoint's *unweighted*
outside payoff, with at most n growth factors. -/
theorem killed_error {D : Set Plane} (hD : MeasurableSet D) {h w η : ℝ}
    (hw : 1 ≤ w) (hη : 0 ≤ η) {f : Plane → ℝ} (hf : Test f)
    (localError : ∀ x ∈ D, |w * (∫ z, f (jump h x z) ∂noise) - f x| ≤ η)
    (n : ℕ) (x : Plane) :
    |evolve D h w (D.indicator f) n x - f x| ≤
      (n:ℝ)*w^n*η + w^n * evolve D h 1 (Dᶜ.indicator (fun y => |f y|)) n x := by
  classical
  let b := Dᶜ.indicator (fun y => |f y|)
  have b0 (y : Plane) : 0 ≤ b y := by
    by_cases hy : y ∈ D <;> simp [b,hy]
  have start (y : Plane) : |D.indicator f y-f y| ≤ b y := by
    by_cases hy : y ∈ D <;> simp [b,hy]
  have hb : Test b := indicator_test hD.compl (abs_test hf)
  have H := (evolution_difference hD (h:=h) (zero_le_one.trans hw)
    (indicator_test hD hf) hf hb start n x).trans (remove_growth hD hw hb b0 n x)
  have G := telescope hD hw hη hf localError n x
  calc
    _ = |(evolve D h w (D.indicator f) n x-evolve D h w f n x) +
         (evolve D h w f n x-f x)| := by rw [sub_add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add H G)
    _ = _ := add_comm _ _

end HearingTetrahedra.CrossMoment.OUStopped
