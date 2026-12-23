import HearingTetrahedra.CrossMoment.BridgeInnovations

/-! # Finite-dimensional law of a constant-mean Brownian bridge

The bridge of duration `T` starts and ends at `x`. It is built from the standard Brownian motion with
the factor `√2`, so its covariance is `2 (min s s' - s s' / T)`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace HearingTetrahedra.BrownianBridgeSamples
open CrossMoment.BridgeInnovations

private def entry {n : ℕ} (e : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then e ⟨k,h⟩ else 0

/-- Triangular reconstruction on a tape of independent innovations. -/
def scan {n : ℕ} (x : ℝ) (a e : Fin n → ℝ) : ℕ → ℝ
  | 0 => x
  | k+1 => x + entry a k * (scan x a e k - x) + entry e k

private theorem scan_meas {n : ℕ} (x : ℝ) (a : Fin n → ℝ) (k : ℕ) :
    Measurable (fun e ↦ scan x a e k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have he : Measurable (fun e : Fin n → ℝ ↦ entry e k) := by
      by_cases h : k < n
      · simpa only [entry,dif_pos h] using (measurable_pi_apply (⟨k,h⟩ : Fin n))
      · simp only [entry,dif_neg h]; exact measurable_const
    exact (measurable_const.add (measurable_const.mul (ih.sub measurable_const))).add he

/-- Includes both the starting observation and every observed endpoint. -/
def samples {n : ℕ} (x : ℝ) (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0)
    (e : Fin n → ℝ) (j : Fin (n+1)) : ℝ :=
  scan x (fun i : Fin n ↦ keep T (t i.castSucc) (t i.succ)) e j.val

def noiseLaw {n : ℕ} (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i : Fin n ↦ gaussianReal 0 ((2*clockVar T (t i.castSucc) (t i.succ)).toNNReal))

/-- The joint law at finitely many times of the bridge with covariance `2 (min s s' - s s' / T)` that
is made from a standard Brownian motion. -/
theorem hasLaw_samples {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B P) {n : ℕ}
    (x : ℝ) (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0) (h0 : t 0 = 0)
    (hm : StrictMono t) (ht : ∀ k, t k ≤ T) :
    HasLaw (fun w j ↦ pinned B x T (t j) w) ((noiseLaw T t).map (samples x T t)) P := by
  let E (w : Ω) (i : Fin n) := Real.sqrt 2 * error B T (t i.castSucc) (t i.succ) w
  let a (i : Fin n) := keep T (t i.castSucc) (t i.succ)
  have hE : HasLaw E (noiseLaw T t) P := by
    refine ⟨aemeasurable_pi_lambda _ (fun i ↦ ?_),innovation_product h T t hm ht⟩
    exact aemeasurable_const.mul ((gaussian_vector h T t).eval i).aemeasurable
  have hS : HasLaw (samples x T t) ((noiseLaw T t).map (samples x T t)) (noiseLaw T t) :=
    ⟨(measurable_pi_iff.mpr fun i : Fin (n+1) ↦ scan_meas x a i.val).aemeasurable,rfl⟩
  apply (hS.comp hE).congr
  filter_upwards [h.eval_zero_ae_eq_zero] with w hw
  have hrec (k : ℕ) (hk : k ≤ n) : pinned B x T (t ⟨k,by omega⟩) w = scan x a (E w) k := by
    induction k with
    | zero =>
      simp only [show (⟨0,by omega⟩ : Fin (n+1)) = 0 by rfl,h0,pinned,
        NNReal.coe_zero,zero_div,zero_mul,sub_zero,hw,mul_zero,add_zero,scan]
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      have step := pinned_step (B := B) x (T := T) (u := t i.castSucc) (v := t i.succ)
        ((hm (Fin.castSucc_lt_succ : i.castSucc < i.succ)).trans_le (ht i.succ)) w
      change pinned B x T (t i.succ) w = _
      rw [step,show pinned B x T (t i.castSucc) w = scan x a (E w) k from ih (by omega)]
      simp only [scan,entry,dif_pos (show k < n by omega),a,E,i]
  funext i
  exact hrec i.val (by omega)

/-- Planar observation law on the independent-coordinate Brownian product.
The two oblique half-space tests are subsequently applied to this single law. -/
theorem planar_samples {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B P) {n : ℕ}
    (x : Fin 2 → ℝ) (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0) (h0 : t 0 = 0)
    (hm : StrictMono t) (ht : ∀ k, t k ≤ T) :
    HasLaw (fun (w : Fin 2 → Ω) (c : Fin 2) (j : Fin (n+1)) ↦ pinned B (x c) T (t j) (w c))
      (Measure.pi fun c : Fin 2 ↦ (noiseLaw T t).map (samples (x c) T t))
      (Measure.pi fun _ : Fin 2 ↦ P) := by
  let : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  let X (c : Fin 2) (w : Ω) (j : Fin (n+1)) := pinned B (x c) T (t j) w
  have hx (c : Fin 2) : HasLaw (X c) ((noiseLaw T t).map (samples (x c) T t)) P :=
    hasLaw_samples h (x c) T t h0 hm ht
  exact (iIndepFun_pi (μ := fun _ : Fin 2 ↦ P) (X := X) (fun c ↦ (hx c).aemeasurable)).hasLaw_pi
    (fun c ↦ (hx c).comp (measurePreserving_eval (fun _ : Fin 2 ↦ P) c).hasLaw)

end HearingTetrahedra.BrownianBridgeSamples
