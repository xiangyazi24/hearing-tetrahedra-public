import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # Turning differentiated Taylor estimates into frequency-symbol estimates

A derivative bound near zero is transferred to the positive high-frequency axis by reciprocal
substitution and a real homogeneous weight. The weighted residual is differentiated before it is
estimated. The constants are uniform in an arbitrary (not necessarily topological) index of
amplitudes. This is the product-rule calculation at the end. -/

noncomputable section
open Filter Real Complex
open scoped ContDiff Topology
namespace HearingTetrahedra.StationaryPhase.FrequencySymbol

/-- Multiply a residual sampled at inverse frequency by its homogeneous factor.
Only strictly positive frequencies are used in derivative assertions. -/
def weighted (b : ℝ) (F : ℝ → ℂ) (K : ℝ) : ℂ := ((K^b : ℝ) : ℂ) * F K⁻¹

/-- Positive-frequency smoothness of the weighted reciprocal residual. -/
private theorem weighted_smooth {F : ℝ → ℂ} (h : ContDiff ℝ ∞ F) (b : ℝ)
    {K : ℝ} (hk : 0 < K) (n : ℕ) : ContDiffAt ℝ n (weighted b F) K := by
  have hx := Real.contDiffAt_rpow_const_of_ne (p := b) (n := (n : ℕ∞ω)) hk.ne'
  have hi : ContDiffAt ℝ n (fun x : ℝ => x⁻¹) K := by fun_prop (disch := positivity)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp K hx).mul
    ((contDiff_infty.mp h n).contDiffAt.comp K hi)

/-- The product rule for a weighted reciprocal residual. -/
private theorem weighted_deriv {F : ℝ → ℂ} (h : Differentiable ℝ F) (b : ℝ)
    {K : ℝ} (hk : 0 < K) :
    deriv (weighted b F) K = (b : ℂ)*weighted (b-1) F K - weighted (b-2) (deriv F) K := by
  have hb := (Real.hasDerivAt_rpow_const (x := K) (p := b) (Or.inl hk.ne')).ofReal_comp
  have hi := ((h K⁻¹).hasDerivAt.scomp K (hasDerivAt_inv hk.ne'))
  have hD := (hb.mul hi).deriv
  change deriv ((fun y : ℝ => ((y^b : ℝ) : ℂ)) * (F ∘ Inv.inv)) K = _
  rw [hD]
  have hm : K^(b-2) = K^b / K^2 := by
    rw [Real.rpow_sub hk]
    norm_num
  simp only [Function.comp_apply, weighted, hm, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_inv]
  ring

/-- For fixed r, bounds on the first r Taylor residual derivatives,
evaluated at 1/K, imply full symbol decay through order r for the weighted
residual. Here v may be any real order. The price C is independent of both
the amplitude index p and K≥1. No inference from a value-only big-O occurs. -/
theorem weighted_estimate {P : Type*} (r : ℕ) (b v : ℝ) (F : P → ℝ → ℂ)
    (hs : ∀ p, ContDiff ℝ ∞ (F p))
    (price : ∀ j ≤ r, ∃ A : ℝ, 0 ≤ A ∧ ∀ p (K : ℝ), 1 ≤ K →
      ‖iteratedDeriv j (F p) K⁻¹‖ ≤ A * K^((j:ℝ)-v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p (K : ℝ), 1 ≤ K →
      ‖iteratedDeriv r (weighted b (F p)) K‖ ≤ C * K^(b-v-r) := by
  induction r generalizing b v F with
  | zero =>
    obtain ⟨A,hA,h⟩ := price 0 (by omega)
    refine ⟨A,hA,fun p K hK => ?_⟩
    have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hp := h p K hK
    simp only [iteratedDeriv_zero, Nat.cast_zero] at hp ⊢
    rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hk.le _)]
    calc
      _ ≤ K^b * (A * K^(0-v)) := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hk.le _)
      _ = A * K^(b-v-0) := by
        rw [mul_left_comm, ← Real.rpow_add hk]
        congr 2
        ring_nf
  | succ r ih =>
    have p0 : ∀ j ≤ r, ∃ A : ℝ, 0 ≤ A ∧ ∀ p (K : ℝ), 1 ≤ K →
        ‖iteratedDeriv j (F p) K⁻¹‖ ≤ A * K^((j:ℝ)-v) :=
      fun j hj => price j (by omega)
    have hs' (p) : ContDiff ℝ ∞ (deriv (F p)) := by
      apply ContDiff.deriv'
      simpa using hs p
    have p1 : ∀ j ≤ r, ∃ A : ℝ, 0 ≤ A ∧ ∀ p (K : ℝ), 1 ≤ K →
        ‖iteratedDeriv j (deriv (F p)) K⁻¹‖ ≤ A * K^((j:ℝ)-(v-1)) := by
      intro j hj
      obtain ⟨A,hA,h⟩ := price (j+1) (by omega)
      refine ⟨A,hA,fun p K hk => ?_⟩
      have eq : (j:ℝ)-(v-1) = ((j+1 : ℕ):ℝ)-v := by push_cast; ring
      rw [eq, ← iteratedDeriv_succ']
      exact h p K hk
    obtain ⟨A,hA,ha⟩ := ih (b-1) v F hs p0
    obtain ⟨B,hB,hb⟩ := ih (b-2) (v-1) (fun p => deriv (F p)) hs' p1
    refine ⟨|b| * A+B, by positivity, fun p K hK => ?_⟩
    have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have e : deriv (weighted b (F p)) =ᶠ[𝓝 K]
        ((fun u => (b:ℂ)*weighted (b-1) (F p) u) - weighted (b-2) (deriv (F p))) := by
      filter_upwards [lt_mem_nhds hk] with u hu
      exact weighted_deriv ((hs p).differentiable (by simp)) b hu
    have s0 := weighted_smooth (hs p) (b-1) hk r
    have s1 := weighted_smooth (hs' p) (b-2) hk r
    rw [iteratedDeriv_succ', e.iteratedDeriv_eq r,
      iteratedDeriv_sub (contDiffAt_const.mul s0) s1, iteratedDeriv_const_mul _ s0]
    have e0 : b-1-v-(r:ℝ) = b-v-((r+1 : ℕ):ℝ) := by push_cast; ring
    have e1 : b-2-(v-1)-(r:ℝ) = b-v-((r+1 : ℕ):ℝ) := by push_cast; ring
    have h0 := ha p K hK
    have h1 := hb p K hK
    rw [e0] at h0
    rw [e1] at h1
    calc
      _ ≤ ‖(b:ℂ) * iteratedDeriv r (weighted (b-1) (F p)) K‖ +
          ‖iteratedDeriv r (weighted (b-2) (deriv (F p))) K‖ := norm_sub_le _ _
      _ ≤ |b| * (A * K^(b-v-((r+1:ℕ):ℝ))) + B * K^(b-v-((r+1:ℕ):ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)) h1
      _ = _ := by push_cast; ring

end HearingTetrahedra.StationaryPhase.FrequencySymbol
