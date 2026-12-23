import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Independent innovations for a pinned Brownian sample
The endpoint-subtracted process is defined on the original probability
space. No conditional probability at a fixed null endpoint is used.
The time array need not be uniform. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
namespace HearingTetrahedra.CrossMoment.BridgeInnovations
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {B : ℝ≥0 → Ω → ℝ}

/-- Coefficient of the earlier observation in the endpoint interpolation. -/
def keep (T u v : ℝ≥0) : ℝ := ((T:ℝ)-v)/((T:ℝ)-u)

/-- Centered innovation before the variance-two rescaling. -/
def error (B : ℝ≥0 → Ω → ℝ) (T u v : ℝ≥0) (w : Ω) : ℝ :=
  B v w - keep T u v * B u w - (1-keep T u v)*B T w

/-- Conditional scalar variance before rescaling. -/
def clockVar (T u v : ℝ≥0) : ℝ := ((v:ℝ)-u)*keep T u v

/-- The bridge of duration `T` from `x` to `x` with covariance `2 (min s s' - s s' / T)`, made from a
pre-Brownian motion. -/
def pinned (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (T u : ℝ≥0) (w : Ω) : ℝ :=
  x + Real.sqrt 2 * (B u w - (u:ℝ)/(T:ℝ)*B T w)

private theorem interp {T u v : ℝ≥0} (hu : u < T) :
    (v:ℝ) - keep T u v*u - (1-keep T u v)*T = 0 := by
  have h : (u:ℝ) < T := by exact_mod_cast hu
  unfold keep
  field_simp [sub_ne_zero.mpr h.ne']; ring

omit [MeasurableSpace Ω] in
/-- This exact recursion reconstructs the pinned path on the original space. -/
theorem pinned_step (x : ℝ) {T u v : ℝ≥0} (hu : u < T) (w : Ω) :
    pinned B x T v w = x + keep T u v * (pinned B x T u w - x) +
      Real.sqrt 2 * error B T u v w := by
  have hT : (T:ℝ) ≠ 0 := by exact_mod_cast (lt_of_le_of_lt (bot_le : (0:ℝ≥0) ≤ u) hu).ne'
  have H : (v:ℝ)/(T:ℝ) = keep T u v*((u:ℝ)/(T:ℝ)) + (1-keep T u v) := by
    field_simp [hT]; nlinarith [interp (v := v) hu]
  unfold pinned error
  rw [H]
  ring

private theorem lp (h : IsPreBrownianReal B P) (t : ℝ≥0) : MemLp (B t) 2 P :=
  (h.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

private theorem errlp (h : IsPreBrownianReal B P) (T u v : ℝ≥0) :
    MemLp (error B T u v) 2 P :=
  ((lp h v).sub ((lp h u).const_mul _)).sub ((lp h T).const_mul _)

private theorem cov_left (h : IsPreBrownianReal B P) (T u v : ℝ≥0)
    (Z : Ω → ℝ) (hZ : MemLp Z 2 P) :
    cov[error B T u v, Z; P] =
      cov[B v,Z;P] - keep T u v*cov[B u,Z;P] - (1-keep T u v)*cov[B T,Z;P] := by
  let : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  unfold error
  have h1 : MemLp (fun w => B v w - keep T u v * B u w) 2 P := (lp h v).sub ((lp h u).const_mul _)
  have h2 : MemLp (fun w => keep T u v * B u w) 2 P := (lp h u).const_mul _
  have h3 : MemLp (fun w => (1-keep T u v) * B T w) 2 P := (lp h T).const_mul _
  rw [covariance_fun_sub_left h1 h3 hZ,
      covariance_fun_sub_left (lp h v) h2 hZ,
      covariance_const_mul_left,covariance_const_mul_left]

private theorem cov_eval (h : IsPreBrownianReal B P) (T u v t : ℝ≥0) :
    cov[error B T u v,B t;P] =
      ((min v t : ℝ≥0):ℝ) - keep T u v * ((min u t : ℝ≥0):ℝ) -
        (1-keep T u v)*((min T t : ℝ≥0):ℝ) := by
  rw [cov_left h T u v (B t) (lp h t),h.covariance_eval,h.covariance_eval,h.covariance_eval]

/-- The error is orthogonal to every observation at or before the previous point. -/
theorem cov_past (h : IsPreBrownianReal B P) {T u v t : ℝ≥0} (ht : t ≤ u)
    (huv : u ≤ v) (hvT : v ≤ T) : cov[error B T u v,B t;P] = 0 := by
  rw [cov_eval h,min_eq_right (ht.trans huv),min_eq_right ht,min_eq_right ((ht.trans huv).trans hvT)]
  ring

/-- Orthogonality also holds against the terminal observation. -/
theorem cov_end (h : IsPreBrownianReal B P) {T u v : ℝ≥0}
    (hu : u < T) (hv : v ≤ T) : cov[error B T u v,B T;P] = 0 := by
  rw [cov_eval h,min_eq_left hv,min_eq_left hu.le,min_self]
  exact interp hu

/-- Variance from the Brownian covariance, not a distributional hypothesis. -/
theorem error_variance (h : IsPreBrownianReal B P) {T u v : ℝ≥0}
    (huv : u ≤ v) (hu : u < T) (hv : v ≤ T) :
    Var[error B T u v;P] = clockVar T u v := by
  have hc (s : ℝ≥0) : cov[B s,error B T u v;P] = cov[error B T u v,B s;P] := covariance_comm _ _
  rw [← covariance_self (errlp h T u v).aestronglyMeasurable.aemeasurable,
    cov_left h T u v _ (errlp h T u v),hc v,hc u,hc T,
    cov_past h le_rfl huv hv,cov_end h hu hv,cov_eval h,
    min_self,min_eq_left huv,min_eq_right hv]
  unfold clockVar
  ring

/-- The vector is jointly Gaussian: all terminal coordinates refer to one observation. -/
theorem gaussian_vector (h : IsPreBrownianReal B P) {n : ℕ}
    (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0) :
    HasGaussianLaw (fun w (i : Fin n) ↦ error B T (t i.castSucc) (t i.succ) w) P := by
  classical
  let I := insert T (Finset.univ.image t)
  let J (i : Fin (n+1)) : I := ⟨t i, by simp [I]⟩
  let k : I := ⟨T, by simp [I]⟩
  let L : (I → ℝ) →L[ℝ] Fin n → ℝ :=
    { toFun := fun f i ↦ f (J i.succ) - keep T (t i.castSucc) (t i.succ)*f (J i.castSucc) -
        (1-keep T (t i.castSucc) (t i.succ))*f k
      map_add' := by intro f g; ext i; simp; ring
      map_smul' := by intro r f; ext i; simp [smul_eq_mul]; ring }
  exact (h.isGaussianProcess.hasGaussianLaw I).map L

private theorem err_mean (h : IsPreBrownianReal B P) (T u v : ℝ≥0) :
    (∫ w, error B T u v w ∂P) = 0 := by
  unfold error
  have h2 : Integrable (fun w => keep T u v * B u w) P := (h.integrable_eval u).const_mul _
  have h1 : Integrable (fun w => B v w - keep T u v * B u w) P := (h.integrable_eval v).sub h2
  have h3 : Integrable (fun w => (1-keep T u v) * B T w) P := (h.integrable_eval T).const_mul _
  rw [integral_sub h1 h3,
      integral_sub (h.integrable_eval v) h2,
      integral_const_mul,integral_const_mul,h.integral_eval,h.integral_eval,h.integral_eval]
  ring

/-- Nonoverlapping steps are uncorrelated, including adjacent steps. -/
theorem error_covariance_zero (h : IsPreBrownianReal B P) {T u v s t : ℝ≥0}
    (huv : u ≤ v) (hvs : v ≤ s) (hst : s < t) (ht : t ≤ T) :
    cov[error B T u v,error B T s t;P] = 0 := by
  rw [cov_left h T u v _ (errlp h T s t),
      show cov[B v,error B T s t;P] = 0 from (covariance_comm _ _).trans (cov_past h hvs hst.le ht),
      show cov[B u,error B T s t;P] = 0 from
        (covariance_comm _ _).trans (cov_past h (huv.trans hvs) hst.le ht),
      show cov[B T,error B T s t;P] = 0 from (covariance_comm _ _).trans (cov_end h (hst.trans_le ht) ht)]
  ring

/-- The consecutive innovations are mutually independent. -/
theorem independent_errors (h : IsPreBrownianReal B P) {n : ℕ}
    (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0) (hm : StrictMono t) (ht : ∀ k, t k ≤ T) :
    iIndepFun (fun i : Fin n ↦ error B T (t i.castSucc) (t i.succ)) P := by
  apply (gaussian_vector h T t).iIndepFun_of_covariance_eq_zero
  have ordered (i j : Fin n) (hij : i < j) :
      cov[error B T (t i.castSucc) (t i.succ),error B T (t j.castSucc) (t j.succ);P] = 0 :=
    error_covariance_zero h (hm (Fin.castSucc_lt_succ : i.castSucc < i.succ)).le
      (hm.monotone (show i.succ ≤ j.castSucc by exact hij))
      (hm (Fin.castSucc_lt_succ : j.castSucc < j.succ)) (ht j.succ)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact ordered i j hij
  · exact (covariance_comm _ _).trans (ordered j i hij)

/-- Exact product law of the variance-two innovations on any ordered finite array. -/
theorem innovation_product (h : IsPreBrownianReal B P) {n : ℕ}
    (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0) (hm : StrictMono t) (ht : ∀ k, t k ≤ T) :
    P.map (fun w (i : Fin n) ↦ Real.sqrt 2 * error B T (t i.castSucc) (t i.succ) w) =
      Measure.pi (fun i : Fin n ↦ gaussianReal 0
        ((2 * clockVar T (t i.castSucc) (t i.succ)).toNNReal)) := by
  let E (i : Fin n) := error B T (t i.castSucc) (t i.succ)
  have hi := (independent_errors h T t hm ht).comp (fun _ z ↦ Real.sqrt 2*z)
    (fun _ ↦ by fun_prop)
  have hga (i : Fin n) : HasGaussianLaw (E i) P := (gaussian_vector h T t).eval i
  have hscaled (i : Fin n) : HasGaussianLaw (fun w ↦ Real.sqrt 2 * E i w) P :=
    (hga i).fun_smul _
  change P.map (fun w (i : Fin n) ↦ Real.sqrt 2 * E i w) = _
  rw [iIndepFun.map_fun_eq_pi_map (fun i ↦ (hscaled i).aemeasurable) hi]
  congr 1
  funext i
  rw [(hscaled i).map_eq_gaussianReal,integral_const_mul,err_mean h,mul_zero,
    variance_const_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  dsimp only [E]
  rw [error_variance h (hm (Fin.castSucc_lt_succ : i.castSucc < i.succ)).le
    ((hm (Fin.castSucc_lt_succ : i.castSucc < i.succ)).trans_le (ht i.succ)) (ht i.succ)]

end HearingTetrahedra.CrossMoment.BridgeInnovations
