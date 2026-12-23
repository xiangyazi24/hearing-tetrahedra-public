import HearingTetrahedra.Wave.Nonstationary
import HearingTetrahedra.Wave.RowEvaluation.UniformNonstationary
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Differentiated nonstationary-phase decay

Frequency differentiation inserts powers of the real phase. Each marked amplitude is again
smooth and compactly supported, so the finite-dimensional integration-by-parts theorem applies
after every fixed number of derivatives. This is the nonstationary companion.
-/

noncomputable section

open Complex Filter MeasureTheory Set Function
open scoped Topology ContDiff

namespace HearingTetrahedra.Wave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A compactly supported amplitude marked by a power of the imaginary phase. -/
def phaseMarked (a : E → ℂ) (φ : E → ℝ) (r : ℕ) (x : E) : ℂ :=
  (I * (φ x : ℂ)) ^ r * a x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Phase marking preserves smoothness. -/
theorem contDiff_phaseMarked {a : E → ℂ} {φ : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ) (r : ℕ) :
    ContDiff ℝ ∞ (phaseMarked a φ r) := by
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)).pow r).mul ha

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Phase marking preserves compact support. -/
theorem hasCompactSupport_phaseMarked {a : E → ℂ} {φ : E → ℝ}
    (ha : HasCompactSupport a) (r : ℕ) : HasCompactSupport (phaseMarked a φ r) :=
  ha.mul_left

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The support of a marked amplitude is contained in the original support. -/
theorem tsupport_phaseMarked_subset (a : E → ℂ) (φ : E → ℝ) (r : ℕ) :
    tsupport (phaseMarked a φ r) ⊆ tsupport a := by
  exact tsupport_mul_subset_right

/-- The marked oscillatory integrand. -/
private def physical (a : E → ℂ) (φ : E → ℝ) (r : ℕ) (k : ℝ) (x : E) : ℂ :=
  phaseMarked a φ r x * Complex.exp (I * (k : ℂ) * (φ x : ℂ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The marked integrand is continuous. -/
private theorem physical_cont {a : E → ℂ} {φ : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ) (r : ℕ) (k : ℝ) :
    Continuous (physical a φ r k) := by
  exact (contDiff_phaseMarked ha hφ r).continuous.mul
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp hφ.continuous)))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The oscillatory factor has unit norm. -/
private theorem physical_norm (a : E → ℂ) (φ : E → ℝ) (r : ℕ) (k : ℝ) (x : E) :
    ‖physical a φ r k x‖ = ‖phaseMarked a φ r x‖ := by
  have hz : (I * (k : ℂ) * (φ x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  simp [physical, Complex.norm_exp, hz]

/-- A marked integrand is integrable. -/
private theorem physical_integrable {a : E → ℂ} {φ : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (hφ : ContDiff ℝ ∞ φ)
    (r : ℕ) (k : ℝ) : Integrable (physical a φ r k) := by
  have hi : Integrable (phaseMarked a φ r) :=
    (contDiff_phaseMarked ha hφ r).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_phaseMarked hac r)
  exact hi.norm.mono' (physical_cont ha hφ r k).aestronglyMeasurable
    (.of_forall fun x => (physical_norm a φ r k x).le)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- One frequency derivative inserts the next power of the phase. -/
private theorem physical_deriv (a : E → ℂ) (φ : E → ℝ) (r : ℕ) (k : ℝ) (x : E) :
    HasDerivAt (fun t => physical a φ r t x) (physical a φ (r + 1) k x) k := by
  have hk : HasDerivAt (fun t : ℝ => I * (t : ℂ) * (φ x : ℂ))
      (I * (φ x : ℂ)) k := by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) k := by
      simpa using (hasDerivAt_id k).ofReal_comp
    simpa using (h.const_mul I).mul_const (φ x : ℂ)
  apply ((hasDerivAt_const k (phaseMarked a φ r x)).mul hk.cexp).congr_deriv
  simp only [physical, phaseMarked, pow_succ]
  ring

/-- Differentiation under the integral is dominated by the next marked amplitude. -/
private theorem integral_deriv {a : E → ℂ} {φ : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (hφ : ContDiff ℝ ∞ φ)
    (r : ℕ) (k : ℝ) :
    HasDerivAt (fun t => ∫ x, physical a φ r t x) (∫ x, physical a φ (r + 1) k x) k := by
  have hi : Integrable (phaseMarked a φ (r + 1)) :=
    (contDiff_phaseMarked ha hφ (r + 1)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_phaseMarked hac (r + 1))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := physical a φ r) (F' := physical a φ (r + 1)) (s := Set.univ)
    (bound := fun x => ‖phaseMarked a φ (r + 1) x‖) (μ := volume) (x₀ := k)
    Filter.univ_mem (.of_forall fun t => (physical_cont ha hφ r t).aestronglyMeasurable)
    (physical_integrable ha hac hφ r k) (physical_cont ha hφ (r + 1) k).aestronglyMeasurable
    (.of_forall fun x t _ => (physical_norm a φ (r + 1) t x).le)
    hi.norm (.of_forall fun x t _ => physical_deriv a φ r t x)).2

/-- The marked integrand is the integrand of the complex oscillatory integral. -/
private theorem integral_phaseMarked {a : E → ℂ} {φ : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (hφ : ContDiff ℝ ∞ φ)
    (r : ℕ) (k : ℝ) :
    (∫ x, physical a φ r k x) = complexOscillatory (phaseMarked a φ r) φ k := by
  rw [complexOscillatory_eq_integral φ k (contDiff_phaseMarked ha hφ r)
    (hasCompactSupport_phaseMarked hac r) hφ]
  apply integral_congr_ae
  exact .of_forall fun _ => rfl

/-- Every frequency derivative is the oscillatory integral of the marked amplitude. -/
theorem iterated_complexOscillatory {a : E → ℂ} {φ : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (hφ : ContDiff ℝ ∞ φ) (r : ℕ) :
    iteratedDeriv r (complexOscillatory a φ) =
      fun k => complexOscillatory (phaseMarked a φ r) φ k := by
  induction r with
  | zero =>
    have hb : phaseMarked a φ 0 = a := by
      funext x
      simp [phaseMarked]
    simp only [iteratedDeriv_zero, hb]
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext k
    have h := (integral_deriv ha hac hφ r k).deriv
    have h0 : (fun t => ∫ x, physical a φ r t x) =
        complexOscillatory (phaseMarked a φ r) φ :=
      funext (integral_phaseMarked ha hac hφ r)
    have h1 : (∫ x, physical a φ (r + 1) k x) =
        complexOscillatory (phaseMarked a φ (r + 1)) φ k :=
      integral_phaseMarked ha hac hφ (r + 1) k
    rw [h0, h1] at h
    exact h

/-- Nonstationary decay holds after every fixed number of frequency derivatives. -/
theorem exists_complexOscillatory_decay_iterated {φ : E → ℝ} {a : E → ℂ} {K : Set E}
    (hK : IsCompact K) (haK : tsupport a ⊆ K)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (hφ : ContDiff ℝ ∞ φ)
    (hgrad : ∀ x ∈ K, fderiv ℝ φ x ≠ 0) (N r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k →
      ‖iteratedDeriv r (complexOscillatory a φ) k‖ ≤ C / k ^ N := by
  rw [iterated_complexOscillatory ha hac hφ]
  exact exists_complexOscillatory_decay_of_gradient_ne_zero hK
    ((tsupport_phaseMarked_subset a φ r).trans haK)
    (contDiff_phaseMarked ha hφ r) (hasCompactSupport_phaseMarked hac r) hφ hgrad N

/-- Jointly smooth nonstationary data have one decay constant for all parameters
and for every fixed frequency derivative. The varying direction and all smooth
transport seminorms are handled by the joint integration-by-parts estimate. -/
theorem exists_uniform_decay_iterated_joint {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ψ : P × E → ℝ} {a : P × E → ℂ} {v : P → E}
    (hψ : ContDiff ℝ ∞ ψ) (hv : ContDiff ℝ ∞ v)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hn : ∀ z ∈ tsupport a, RowEvaluation.sliceDeriv v ψ z ≠ 0) (N r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : P) (K : ℝ), 0 < K →
      ‖iteratedDeriv r (fun k => ∫ x, RowEvaluation.wave k (ψ (p, x)) * a (p, x)) K‖ ≤
        C / K ^ N := by
  let g : P × E → ℂ := fun z => (I * (ψ z : ℂ)) ^ r * a z
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hψ)).pow r).mul ha
  have hgc : HasCompactSupport g := hac.mul_left
  have hgs : tsupport g ⊆ tsupport a := tsupport_mul_subset_right
  have hgn : ∀ z ∈ tsupport g, RowEvaluation.sliceDeriv v ψ z ≠ 0 :=
    fun z hz => hn z (hgs hz)
  obtain ⟨C, hC, h⟩ := RowEvaluation.exists_uniform_decay volume hψ hv N hg hgc hgn
  refine ⟨C, hC, fun p K hK => ?_⟩
  have has : ContDiff ℝ ∞ (fun x => a (p, x)) := ha.comp (contDiff_const.prodMk contDiff_id)
  have hacs : HasCompactSupport (fun x => a (p, x)) := RowEvaluation.hasCompactSupport_slice hac p
  have hps : ContDiff ℝ ∞ (fun x => ψ (p, x)) := hψ.comp (contDiff_const.prodMk contDiff_id)
  have heq : (fun k => ∫ x, RowEvaluation.wave k (ψ (p, x)) * a (p, x)) =
      complexOscillatory (fun x => a (p, x)) (fun x => ψ (p, x)) := by
    funext k
    rw [complexOscillatory_eq_integral (fun x => ψ (p, x)) k has hacs hps]
    apply integral_congr_ae
    exact .of_forall fun x => by
      unfold RowEvaluation.wave
      push_cast
      ring_nf
  rw [heq, iterated_complexOscillatory has hacs hps]
  dsimp only
  rw [complexOscillatory_eq_integral (fun x => ψ (p, x)) K
    (contDiff_phaseMarked has hps r) (hasCompactSupport_phaseMarked hacs r) hps]
  have hbound := h p K hK
  apply (congrArg norm (integral_congr_ae (.of_forall fun x => ?_))).trans_le hbound
  change phaseMarked (fun y => a (p, y)) (fun y => ψ (p, y)) r x *
      Complex.exp (I * (K : ℂ) * (ψ (p, x) : ℂ)) =
    RowEvaluation.wave K (ψ (p, x)) * g (p, x)
  unfold phaseMarked g RowEvaluation.wave
  push_cast
  ring_nf

end HearingTetrahedra.Wave
