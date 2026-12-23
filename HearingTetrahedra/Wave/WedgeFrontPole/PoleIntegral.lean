import HearingTetrahedra.Wave.WedgeFrontPole.BoundedPiece

/-!
# The principal value over pairs of directions

The principal value over the distance to an isolated optical azimuth is an absolutely convergent
integral over pairs of directions, averaged with the reflection in the hyperplane of the pole.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The product of the angular kernel with an amplitude, averaged with its reflection. -/
def polePiece (ν s₀ τ : ℝ) (Q : Direction → ℂ) (p : Direction) : ℂ :=
  Complex.I * (((angularKernel ν (s₀ + (p.2.1 - τ * p.2.2)) : ℂ) * Q p +
    (angularKernel ν (s₀ + -(p.2.1 - τ * p.2.2)) : ℂ) * Q (p.1, τ * p.2.2, τ * p.2.1)) / 2)

/-- The averaged integrand is bounded and measurable with compact support. -/
theorem boundedPiece_pole {ν s₀ ℓ τ : ℝ} (hν : 0 < ν) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (hopt : IsolatedOptical ν s₀ ℓ) (hτ : τ = 1 ∨ τ = -1) {Q : Direction → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hc : HasCompactSupport Q)
    (hs : ∀ p : Direction, ℓ < |p.2.1 - τ * p.2.2| → Q p = 0) :
    BoundedPiece (polePiece ν s₀ τ Q) := by
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hτa : |τ| = 1 := by rcases hτ with rfl | rfl <;> simp
  let m : Direction → Direction := fun p => (p.1, τ * p.2.2, τ * p.2.1)
  have hm : Continuous m := by fun_prop
  have hmm (p : Direction) : m (m p) = p := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [m]
      linear_combination p.2.1 * hτ2
    · simp only [m]
      linear_combination p.2.2 * hτ2
  refine ⟨?_, ?_, ?_⟩
  · have c1 : Measurable fun p : Direction => s₀ + (p.2.1 - τ * p.2.2) := by fun_prop
    have c2 : Measurable fun p : Direction => s₀ + -(p.2.1 - τ * p.2.2) := by fun_prop
    have c3 := Complex.measurable_ofReal.comp ((measurable_angularKernel ν).comp c1)
    have c4 := Complex.measurable_ofReal.comp ((measurable_angularKernel ν).comp c2)
    exact (((c3.mul hQ.continuous.measurable).add
      (c4.mul (hQ.continuous.comp hm).measurable)).div_const 2).const_mul Complex.I
  · obtain ⟨C, hC, h1⟩ := hopt.exists_bound hν hsin
    obtain ⟨M, hM⟩ : ∃ M, LipschitzWith M Q :=
      hQ.lipschitzWith_of_hasCompactSupport hc (by simp)
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hQ.continuous
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    refine ⟨C * (M + B), fun p => ?_⟩
    rw [polePiece, norm_mul, Complex.norm_I, one_mul]
    by_cases hp : |p.2.1 - τ * p.2.2| ≤ ℓ
    · obtain ⟨b1, b2⟩ := h1 _ hp
      refine norm_reflected_le b1 b2 hC M.coe_nonneg ?_ (hB _)
      refine (hM.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ M.coe_nonneg)
      have e1 : p - (p.1, τ * p.2.2, τ * p.2.1) =
          (0, p.2.1 - τ * p.2.2, -τ * (p.2.1 - τ * p.2.2)) := by
        refine Prod.ext (sub_self _) (Prod.ext rfl ?_)
        simp only [Prod.snd_sub]
        linear_combination -p.2.2 * hτ2
      rw [e1, Prod.norm_def, Prod.norm_def]
      simp only [norm_zero, norm_mul, norm_neg, Real.norm_eq_abs, hτa, one_mul, max_self]
      exact max_le (abs_nonneg _) le_rfl
    · have h2 := not_le.mp hp
      have e : τ * p.2.2 - τ * (τ * p.2.1) = -(p.2.1 - τ * p.2.2) := by
        linear_combination -p.2.1 * hτ2
      rw [hs p h2, hs (p.1, τ * p.2.2, τ * p.2.1) (by
        change ℓ < |τ * p.2.2 - τ * (τ * p.2.1)|
        rwa [e, abs_neg])]
      simp only [mul_zero, add_zero, zero_div, norm_zero]
      positivity
  · refine ⟨tsupport Q ∪ m '' tsupport Q, hc.isCompact.union (hc.isCompact.image hm),
      fun p hp => ?_⟩
    have e1 : Q p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (Or.inl h)
    have e2 : Q (p.1, τ * p.2.2, τ * p.2.1) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hp (Or.inr ⟨_, h, hmm p⟩)
    rw [polePiece, e1, e2]
    simp

/-- The principal value over the distance to the pole is the integral of the averaged
integrand over pairs of directions. -/
theorem integral_pole {ν s₀ ℓ τ : ℝ} (hν : 0 < ν) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (hopt : IsolatedOptical ν s₀ ℓ) (hτ : τ = 1 ∨ τ = -1) {Q : Direction → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hc : HasCompactSupport Q)
    (hs : ∀ p : Direction, ℓ < |p.2.1 - τ * p.2.2| → Q p = 0) :
    ∫ q, evenMean (fun q => Complex.I * ((angularKernel ν (s₀ + q) : ℂ) *
      ∫ w : ℝ × ℝ, Q (w.1, w.2, τ * (w.2 - q)))) q = ∫ p, polePiece ν s₀ τ Q p := by
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hR := boundedPiece_pole hν hsin hopt hτ hQ hc hs
  let m : Direction → Direction := fun p => (p.2.1, p.2.2, τ * (p.2.2 - p.1))
  let n : Direction → Direction := fun p => (p.2.1 - τ * p.2.2, p.1, p.2.1)
  have hm : Continuous m := by fun_prop
  have hn : Continuous n := by fun_prop
  have hnm (p : Direction) : n (m p) = p := by
    refine Prod.ext ?_ rfl
    simp only [n, m]
    linear_combination -(p.2.2 - p.1) * hτ2
  have hD := hR.comp hm hn hnm
  have hslice (q : ℝ) : Integrable fun w : ℝ × ℝ => Q (w.1, w.2, τ * (w.2 - q)) := by
    have k1 : Continuous fun w : ℝ × ℝ => ((w.1, w.2, τ * (w.2 - q)) : Direction) := by fun_prop
    have k2 : Continuous fun p : Direction => (p.1, p.2.1) := by fun_prop
    exact ((BoundedPiece.of_continuous hQ.continuous hc).comp k1 k2 fun _ => rfl).integrable
  have hshift (q : ℝ) : ∫ w : ℝ × ℝ, Q (w.1, w.2 - q, τ * w.2) =
      ∫ w : ℝ × ℝ, Q (w.1, w.2, τ * (w.2 - -q)) := by
    rw [← integral_add_right_eq_self (fun w : ℝ × ℝ => Q (w.1, w.2 - q, τ * w.2)) ((0 : ℝ), q)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Prod.fst_add, Prod.snd_add, add_zero, add_sub_cancel_right, sub_neg_eq_add]
  have hslice' (q : ℝ) : Integrable fun w : ℝ × ℝ => Q (w.1, w.2 - q, τ * w.2) := by
    have h1 := (hslice (-q)).comp_add_right ((0 : ℝ), -q)
    refine h1.congr (ae_of_all _ fun w => ?_)
    simp only [Prod.fst_add, Prod.snd_add, add_zero, sub_neg_eq_add, ← sub_eq_add_neg,
      sub_add_cancel]
  have h1 : ∫ p, polePiece ν s₀ τ Q (m p) = ∫ p, polePiece ν s₀ τ Q p := by
    rw [hD.integral_first, hR.integral_iterated]
    refine integral_congr_ae (ae_of_all _ fun θ => integral_congr_ae (ae_of_all _ fun α => ?_))
    have h2 := integral_longitude hτ (fun t => polePiece ν s₀ τ Q (θ, α, t)) 0 α
    simp only [zero_add] at h2
    exact h2
  have h3 : ∫ p, polePiece ν s₀ τ Q (m p) =
      ∫ q : ℝ, ∫ w : ℝ × ℝ, polePiece ν s₀ τ Q (m (q, w)) := integral_prod _ hD.integrable
  rw [← h1, h3]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  beta_reduce
  have e1 (w : ℝ × ℝ) : polePiece ν s₀ τ Q (m (q, w)) =
      Complex.I / 2 * (angularKernel ν (s₀ + q) : ℂ) * Q (w.1, w.2, τ * (w.2 - q)) +
        Complex.I / 2 * (angularKernel ν (s₀ + -q) : ℂ) * Q (w.1, w.2 - q, τ * w.2) := by
    have k1 : w.2 - τ * (τ * (w.2 - q)) = q := by linear_combination -(w.2 - q) * hτ2
    have k2 : τ * (τ * (w.2 - q)) = w.2 - q := by linear_combination (w.2 - q) * hτ2
    simp only [polePiece, m]
    rw [k1, k2]
    ring
  simp only [e1]
  rw [integral_add ((hslice q).const_mul _) ((hslice' q).const_mul _), integral_const_mul,
    integral_const_mul, hshift, evenMean]
  ring

/-- The exchange of the two longitudes with a common sign preserves integrals. -/
theorem integral_exchange {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {S : Direction → ℂ}
    (hS : BoundedPiece S) : ∫ p : Direction, S (p.1, τ * p.2.2, τ * p.2.1) = ∫ p, S p := by
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  let m : Direction → Direction := fun p => (p.1, τ * p.2.2, τ * p.2.1)
  have hm : Continuous m := by fun_prop
  have hmm (p : Direction) : m (m p) = p := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [m]
      linear_combination p.2.1 * hτ2
    · simp only [m]
      linear_combination p.2.2 * hτ2
  have h1 : ∫ p, S (m p) = ∫ a : ℝ, ∫ w : ℝ × ℝ, S (m (a, w)) :=
    integral_prod _ (hS.comp hm hm hmm).integrable
  have h2 : ∫ p, S p = ∫ a : ℝ, ∫ w : ℝ × ℝ, S (a, w) := integral_prod S hS.integrable
  change ∫ p, S (m p) = _
  rw [h1, h2]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h3 : ∫ w : ℝ × ℝ, S (a, w.swap) = ∫ w : ℝ × ℝ, S (a, w) :=
    integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      fun w : ℝ × ℝ => S (a, w)
  rcases hτ with rfl | rfl
  · simp only [m, one_mul]
    exact h3
  · have h4 := integral_neg_eq_self (fun w : ℝ × ℝ => S (a, w.swap)) volume
    simp only [m, neg_one_mul]
    exact h4.trans h3

end HearingTetrahedra.Wave.WedgeFrontPole
