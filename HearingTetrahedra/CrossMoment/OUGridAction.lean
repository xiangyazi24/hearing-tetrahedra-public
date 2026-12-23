import HearingTetrahedra.CrossMoment.OUJumpLaw
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace HearingTetrahedra.CrossMoment.OUGridAction
open OUGaussianKernel OUKilledDyadic

def action (θ : ℝ) (n : ℕ) (t : ℝ) (f : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ z in wedge θ, killed θ n t x z * f z

open Classical in
def step (θ h : ℝ) (f : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ :=
  if x ∈ wedge θ then
    ∫⁻ q, (wedge θ).indicator f (OUStopped.jump h x q) ∂OUStopped.noise
  else 0

theorem action_meas (θ : ℝ) (n : ℕ) (t : ℝ) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    Measurable (action θ n t f) :=
  ((measurable_killed θ n t).mul (hf.comp measurable_snd)).lintegral_prod_right'
    (ν := volume.restrict (wedge θ))

theorem action_zero (θ : ℝ) {h : ℝ} (hh : 0 < h) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    action θ 0 h f = step θ h f := by
  classical
  funext x
  by_cases hx : x ∈ wedge θ
  · unfold action step
    rw [if_pos hx,OUJumpLaw.jump_lintegral hh x (hf.indicator (wedge_measurable θ))]
    have e (z : Plane) : free h x z * (wedge θ).indicator f z =
        (wedge θ).indicator (fun y ↦ free h x y*f y) z := by
      by_cases hz : z ∈ wedge θ <;> simp [hz]
    simp_rw [e]
    rw [lintegral_indicator (wedge_measurable θ)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (wedge_measurable θ)] with z hz
    rw [killed_of_mem hx hz]; rfl
  · simp [action,step,killed_left_out hx,hx]

private lemma sectionL (θ : ℝ) (n : ℕ) (t : ℝ) (x : Plane) :
    Measurable (fun z ↦ killed θ n t x z) :=
  (measurable_killed θ n t).comp (measurable_const.prodMk measurable_id)
private lemma sectionR (θ : ℝ) (n : ℕ) (t : ℝ) (z : Plane) :
    Measurable (fun x ↦ killed θ n t x z) :=
  (measurable_killed θ n t).comp (measurable_id.prodMk measurable_const)

theorem action_succ (θ : ℝ) (n : ℕ) (t : ℝ) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    action θ (n+1) t f = action θ n (t/2) (action θ n (t/2) f) := by
  funext x
  let m := volume.restrict (wedge θ)
  let K := killed θ n (t/2)
  have hK : Measurable (fun p : Plane × Plane ↦ K p.1 p.2) := measurable_killed _ _ _
  have hm (z : Plane) : Measurable (fun y ↦ K x y*K y z) :=
    (sectionL _ _ _ _).mul (sectionR _ _ _ _)
  have hj : Measurable (fun p : Plane × Plane ↦ (K x p.2*K p.2 p.1)*f p.1) :=
    (((sectionL θ n (t/2) x).comp measurable_snd).mul (hK.comp measurable_swap)).mul
      (hf.comp measurable_fst)
  change (∫⁻ z, killed θ (n+1) t x z * f z ∂m) =
    ∫⁻ y, K x y * (∫⁻ z, K y z * f z ∂m) ∂m
  calc
    _ = ∫⁻ z, (∫⁻ y, (K x y*K y z)*f z ∂m) ∂m := by
      apply lintegral_congr
      intro z
      rw [killed_succ,lintegral_mul_const (f z) (hm z)]
    _ = ∫⁻ y, (∫⁻ z, (K x y*K y z)*f z ∂m) ∂m :=
      lintegral_lintegral_swap (f := fun z y ↦ (K x y*K y z)*f z) hj.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      simp_rw [mul_assoc]
      exact lintegral_const_mul (K x y) ((sectionL _ _ _ _).mul hf)

theorem action_pow (θ : ℝ) (n : ℕ) {h : ℝ} (hh : 0 < h) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    action θ n ((2:ℝ)^n*h) f = (step θ h)^[2^n] f := by
  induction n generalizing f with
  | zero => simpa using action_zero θ hh hf
  | succ n ih =>
    have T : (2:ℝ)^(n+1)*h/2 = 2^n*h := by rw [pow_succ]; ring
    have N : (2:ℕ)^(n+1) = 2^n+2^n := by rw [pow_succ]; omega
    rw [action_succ θ n _ hf,T,N,Function.iterate_add_apply,
      ih (action_meas θ n _ hf),ih hf]

private lemma evolve_nonneg (θ h : ℝ) {f : Plane → ℝ} (hn : ∀ x, 0 ≤ f x) (k : ℕ) (x : Plane) :
    0 ≤ OUStopped.evolve (wedge θ) h 1 f k x := by
  induction k generalizing x with
  | zero => exact hn x
  | succ k ih =>
    by_cases hx : x ∈ wedge θ
    · simp only [OUStopped.evolve,OUStopped.advance,if_pos hx,one_mul]
      exact integral_nonneg (fun q ↦ ih _)
    · simpa only [OUStopped.evolve,OUStopped.advance,if_neg hx] using ih x

private lemma sample_int {g : Plane → ℝ} (hg : OUStopped.Test g) (h : ℝ) (x : Plane) :
    Integrable (fun q ↦ g (OUStopped.jump h x q)) OUStopped.noise := by
  obtain ⟨hm,B,_,hb⟩ := hg
  have hj : Measurable (OUStopped.jump h x) := by unfold OUStopped.jump; fun_prop
  exact (integrable_const B).mono' (hm.comp hj).aestronglyMeasurable
    (Eventually.of_forall (fun q ↦ by simpa only [Real.norm_eq_abs] using hb (OUStopped.jump h x q)))

private lemma iterate_evolve (θ h : ℝ) {f : Plane → ℝ} (hf : OUStopped.Test f)
    (fnn : ∀ x, 0 ≤ f x) (fout : ∀ x ∉ wedge θ, f x = 0) (k : ℕ) :
    (step θ h)^[k] (fun y ↦ ENNReal.ofReal (f y)) =
      fun x ↦ ENNReal.ofReal (OUStopped.evolve (wedge θ) h 1 f k x) := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    let g := OUStopped.evolve (wedge θ) h 1 f k
    have hg := OUStopped.evolve_test (wedge_measurable θ) h 1 hf k
    have keep (y : Plane) :
        (wedge θ).indicator (fun z ↦ ENNReal.ofReal (g z)) y = ENNReal.ofReal (g y) := by
      by_cases hy : y ∈ wedge θ
      · rw [indicator_of_mem hy]
      · have h0 : g y = 0 := (OUStopped.frozen h 1 f hy k).trans (fout y hy)
        simp [hy,h0]
    funext x
    by_cases hx : x ∈ wedge θ
    · change (if x ∈ wedge θ then ∫⁻ q,
          (wedge θ).indicator (fun z ↦ ENNReal.ofReal (g z)) (OUStopped.jump h x q) ∂OUStopped.noise
        else 0) = ENNReal.ofReal (OUStopped.advance (wedge θ) h 1 g x)
      simp only [if_pos hx,OUStopped.advance,one_mul,keep]
      exact (ofReal_integral_eq_lintegral_ofReal (sample_int hg h x) (Eventually.of_forall
        (fun q ↦ evolve_nonneg θ h fnn k (OUStopped.jump h x q)))).symm
    · simp [step,hx,OUStopped.frozen h 1 f hx (k+1),fout x hx]

/-- Finite product of independent jumps with killing exactly at observed exits. -/
theorem tape_nonneg (θ : ℝ) (n : ℕ) {h : ℝ} (hh : 0 < h) {f : Plane → ℝ}
    (hf : OUStopped.Test f) (fnn : ∀ y, 0 ≤ f y) (fout : ∀ y ∉ wedge θ, f y = 0)
    (x : Plane) :
    (∫ q, OUGridLaw.payoff (wedge θ) h 1 f (2^n) x q ∂OUGridLaw.law (2^n)) =
      (action θ n ((2:ℝ)^n*h) (fun y ↦ ENNReal.ofReal (f y)) x).toReal := by
  rw [OUGridLaw.expectation (wedge_measurable θ) h 1 hf,
    action_pow θ n hh hf.1.ennreal_ofReal,iterate_evolve θ h hf fnn fout]
  rw [ENNReal.toReal_ofReal (evolve_nonneg θ h fnn _ x)]

end HearingTetrahedra.CrossMoment.OUGridAction
