import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Commutator
import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Time

/-! # The exact identity for two consecutive flights

The weights at the two ends and in the middle of two consecutive tested flights are
exchanged. The terms with the generator of the flow combine to a derivative of the middle
mark, by the product rule. All words in the identity have scalar marks. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate Distributions ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

variable {U : Opens Point}

theorem mul_mem_physical (a : Weight) (x : Physical U) :
    a.mul ℂ (x : Ambient ℂ) ∈ (testLp (V := ℂ) U).range.topologicalClosure := by
  refine map_mem_closure (a.mul ℂ).continuous x.property ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨a.test inter_subset_right f, a.testLp_test inter_subset_right f⟩

/-- Multiplication by a weight on the physical space. -/
def weightOp (U : Opens Point) (a : Weight) : Physical U →L[ℂ] Physical U :=
  ((a.mul ℂ).comp ((testLp (V := ℂ) U).range.topologicalClosure).subtypeL).codRestrict _
    (mul_mem_physical a)

theorem coe_weightOp (a : Weight) (x : Physical U) :
    ((weightOp U a x : Physical U) : Ambient ℂ) = a.mul ℂ (x : Ambient ℂ) := rfl

theorem inner_weightOp_left (a : Weight) (x y : Physical U) :
    ⟪weightOp U a x, y⟫_ℂ = ⟪x, weightOp U a y⟫_ℂ := a.inner_mul_left (x : Ambient ℂ) y

/-- Products of weights. -/
theorem weightOp_mul {a b c : Weight} (h : ∀ x ∈ U, c x = a x * b x) (x : Physical U) :
    weightOp U c x = weightOp U a (weightOp U b x) := by
  apply Subtype.ext
  rw [coe_weightOp, coe_weightOp, coe_weightOp]
  apply Lp.ext
  filter_upwards [c.coeFn_mul (x : Ambient ℂ), b.coeFn_mul (x : Ambient ℂ),
    a.coeFn_mul (b.mul ℂ (x : Ambient ℂ)), physical_ae_zero x] with y h1 h2 h3 h4
  rw [h1, h3, h2, smul_smul, ← Complex.ofReal_mul]
  by_cases hy : y ∈ (U : Set Point)
  · rw [h y hy]
  · rw [h4 hy, smul_zero, smul_zero]

/-- The tested exchange formula for a scalar function. -/
theorem TimeTest.integral_mul_eq (β : TimeTest) {w : ℝ} (hw : 0 < w) (c : ℝ) {A₀ G₀ F₀ : ℂ}
    {y : ℝ → ℂ} (hy : ∀ t, β t ≠ 0 → y t = (Real.cos (w * t) : ℂ) * A₀ +
      ((t * (Real.sin (w * t) / w) : ℝ) : ℂ) * G₀ +
      ((c * (t ^ 2 * Real.cos (w * t) - t * (Real.sin (w * t) / w)) : ℝ) : ℂ) * F₀) :
    ∫ t, β t * y t = -β.der.sinSymbol w * A₀ + β.time.sinSymbol w * (G₀ - c * F₀) +
      -β.timeSq.der.sinSymbol w * (c * F₀) := by
  have hc1 : Continuous fun t : ℝ => ((Real.sin (w * t) / w : ℝ) : ℂ) := by fun_prop
  have hc2 : Continuous fun t : ℝ => ((Real.cos (w * t) : ℝ) : ℂ) := by fun_prop
  have j1 := (β.integrable_mul hc2).mul_const A₀
  have j2 := (β.time.integrable_mul hc1).mul_const (G₀ - c * F₀)
  have j3 := (β.timeSq.integrable_mul hc2).mul_const (c * F₀)
  rw [← β.cosSymbol_eq hw, ← β.timeSq.cosSymbol_eq hw, cosSymbol, sinSymbol, cosSymbol,
    ← integral_mul_const, ← integral_mul_const, ← integral_mul_const, ← integral_add j1 j2]
  refine Eq.trans ?_ (integral_add (j1.add j2) j3)
  refine integral_congr_ae (.of_forall fun t => ?_)
  change β t * y t = (β t * ((Real.cos (w * t) : ℝ) : ℂ)) * A₀ +
    ((t * β t) * ((Real.sin (w * t) / w : ℝ) : ℂ)) * (G₀ - c * F₀) +
    (((t : ℂ) ^ 2 * β t) * ((Real.cos (w * t) : ℝ) : ℂ)) * (c * F₀)
  by_cases h0 : β t = 0
  · rw [h0]
    ring
  · rw [hy t h0]
    push_cast
    ring

theorem neg_exchange (d t q A₀ G₀ F₀ c : ℂ) :
    -(-d * A₀ + t * (G₀ - c * F₀) + -q * (c * F₀)) =
      d * A₀ - t * G₀ + c * (q + t) * F₀ := by
  ring

namespace Quadratic

variable {W : Quadratic} {a : Weight} (B : DirichletEigenbasis U)
  (hU : Bornology.IsBounded (U : Set Point))

/-- The exchange formula for a tested flight. -/
theorem Preserves.tested_exchange {x₀ : Point} {r r₀ T : ℝ} (hW : W.Preserves U x₀ r)
    (ha : W.Agrees a U) (hr₀ : 0 ≤ r₀) (hT : r₀ + T < r) {v : Energy U}
    (hv : Off ((inclusion U v : Physical U) : Ambient ℂ) (Metric.closedBall x₀ r₀)) (n : ℕ)
    (β : TimeTest) (hβ : ∀ t, β t ≠ 0 → |t| < T) :
    ⟪inclusion U v, (dirichletForm B hU).sinWave β.der (weightOp U a (B.basis n))⟫_ℂ =
      β.der.sinSymbol (eigenFrequency B n) * ⟪inclusion U v, weightOp U a (B.basis n)⟫_ℂ -
      β.time.sinSymbol (eigenFrequency B n) * ⟪((inclusion U v : Physical U) : Ambient ℂ),
        W.gen a (modeValue B n) (modeGrad B hU n)⟫_ℂ +
      (W.square : ℂ) * (β.timeSq.der.sinSymbol (eigenFrequency B n) +
        β.time.sinSymbol (eigenFrequency B n)) * ⟪inclusion U v, B.basis n⟫_ℂ := by
  have h1 := (dirichletForm B hU).integral_inner_cosWave β (inclusion U v)
    (weightOp U a (B.basis n))
  have h2 := β.integral_mul_eq ((dirichletForm B hU).freq_pos n) W.square
    (y := fun t => ⟪(dirichletForm B hU).cosWave t (inclusion U v), weightOp U a (B.basis n)⟫_ℂ)
    fun t ht => hW.exchange B hU ha hr₀ hT hv n (hβ t ht)
  have h3 := neg_eq_iff_eq_neg.mp (h1.symm.trans h2)
  rw [h3]
  exact neg_exchange _ _ _ _ _ _ _

/-- The exchange formula for a tested flight, with the weight on the left. -/
theorem Preserves.tested_exchange_left {x₀ : Point} {r r₀ T : ℝ} (hW : W.Preserves U x₀ r)
    (ha : W.Agrees a U) (hr₀ : 0 ≤ r₀) (hT : r₀ + T < r) {v : Energy U}
    (hv : Off ((inclusion U v : Physical U) : Ambient ℂ) (Metric.closedBall x₀ r₀)) (n : ℕ)
    (β : TimeTest) (hβ : ∀ t, β t ≠ 0 → |t| < T) :
    ⟪weightOp U a (B.basis n), (dirichletForm B hU).sinWave β.der (inclusion U v)⟫_ℂ =
      β.der.sinSymbol (eigenFrequency B n) * ⟪weightOp U a (B.basis n), inclusion U v⟫_ℂ -
      β.time.sinSymbol (eigenFrequency B n) * ⟪W.gen a (modeValue B n) (modeGrad B hU n),
        ((inclusion U v : Physical U) : Ambient ℂ)⟫_ℂ +
      (W.square : ℂ) * (β.timeSq.der.sinSymbol (eigenFrequency B n) +
        β.time.sinSymbol (eigenFrequency B n)) * ⟪B.basis n, inclusion U v⟫_ℂ := by
  have h := hW.tested_exchange B hU ha hr₀ hT hv n β.star fun t ht => hβ t fun h0 =>
    ht (by rw [TimeTest.star_apply, h0, map_zero])
  have h1 := congrArg conj h
  have hc (x y : Physical U) : conj ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := inner_conj_symm y x
  have e1 : conj ⟪inclusion U v, (dirichletForm B hU).sinWave β.star.der
      (weightOp U a (B.basis n))⟫_ℂ =
      ⟪weightOp U a (B.basis n), (dirichletForm B hU).sinWave β.der (inclusion U v)⟫_ℂ := by
    rw [hc, β.star_der, DiscreteForm.inner_sinWave_star]
  rw [e1] at h1
  rw [h1]
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, TimeTest.star_der, TimeTest.star_time,
    TimeTest.star_timeSq, TimeTest.star_sinSymbol,
    hc, conj_inner]

end Quadratic

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
