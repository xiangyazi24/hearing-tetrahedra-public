import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Scale
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-! # The flow of a quadratic weight and its generator

The gradient field of `W x = c ‖x‖ ^ 2 + ⟪b, x⟫` generates a flow of dilations with a
shift. The isometric action of this flow has the skew generator `∇W · ∇ + 3 c`. On the
form domain, pairings with the flow have a second order expansion whose error is
controlled by the generator alone. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate Distributions ContDiff
  BoundedContinuousFunction
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

namespace Weight

variable (a : Weight)

/-- The pairing of a vector with the gradient of a weight, as a bounded field. -/
def gradientDual : Point →ᵇ (Jet →L[ℂ] ℂ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => innerSL ℂ (a.complexGradient x))
    ((innerSL ℂ (E := Jet)).continuous.comp a.continuous_gradient) a.slope.choose (fun x => by
      rw [innerSL_apply_norm, a.norm_gradient]
      exact a.slope.choose_spec x)

/-- The derivative of a field in the direction of the gradient of a weight. -/
def slopeDot : Ambient Jet →L[ℂ] Ambient ℂ := pointwise a.gradientDual

/-- The directional derivative, pointwise. -/
theorem coeFn_slopeDot (G : Ambient Jet) :
    a.slopeDot G =ᵐ[volume] fun x => ⟪a.complexGradient x, G x⟫_ℂ := coeFn_pointwise _ G

/-- The directional derivative is adjoint to the product with the gradient. -/
theorem inner_slopeDot_left (G : Ambient Jet) (w : Ambient ℂ) :
    ⟪a.slopeDot G, w⟫_ℂ = ⟪G, a.slopeMul w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.coeFn_slopeDot G, a.coeFn_slopeMul w] with x h1 h2
  rw [h1, h2, inner_smul_right, RCLike.inner_apply]
  congr 1
  exact inner_conj_symm _ _

end Weight

end HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open LocalModel

/-- An expansion with a quadratic bound passes to the closure of a set of pairs. -/
theorem quadratic_bound_closure {D X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] (a : D → X) (b : D → Y) (G : X → Y → X)
    (hG : Continuous fun z : X × Y => G z.1 z.2) (T : X → X) (hT : Continuous T) (c : ℂ) (K : ℝ)
    (h : ∀ f g, ‖⟪a f, T (a g)⟫_ℂ - ⟪a f, a g⟫_ℂ - c * ⟪a f, G (a g) (b g)⟫_ℂ‖ ≤
      K * (‖G (a f) (b f)‖ * ‖G (a g) (b g)‖))
    {p q : X} {P Q : Y} (hp : (p, P) ∈ closure (range fun f => (a f, b f)))
    (hq : (q, Q) ∈ closure (range fun f => (a f, b f))) :
    ‖⟪p, T q⟫_ℂ - ⟪p, q⟫_ℂ - c * ⟪p, G q Q⟫_ℂ‖ ≤ K * (‖G p P‖ * ‖G q Q‖) := by
  have h1 (f : D) : ‖⟪a f, T q⟫_ℂ - ⟪a f, q⟫_ℂ - c * ⟪a f, G q Q⟫_ℂ‖ ≤
      K * (‖G (a f) (b f)‖ * ‖G q Q‖) := by
    have hc : IsClosed {z : X × Y | ‖⟪a f, T z.1⟫_ℂ - ⟪a f, z.1⟫_ℂ - c * ⟪a f, G z.1 z.2⟫_ℂ‖ ≤
        K * (‖G (a f) (b f)‖ * ‖G z.1 z.2‖)} := by
      refine isClosed_le ?_ ?_ <;> fun_prop
    refine closure_minimal ?_ hc hq
    rintro _ ⟨g, rfl⟩
    exact h f g
  have hc : IsClosed {z : X × Y | ‖⟪z.1, T q⟫_ℂ - ⟪z.1, q⟫_ℂ - c * ⟪z.1, G q Q⟫_ℂ‖ ≤
      K * (‖G z.1 z.2‖ * ‖G q Q‖)} := by
    refine isClosed_le ?_ ?_ <;> fun_prop
  refine closure_minimal ?_ hc hp
  rintro _ ⟨f, rfl⟩
  exact h1 f

/-- A quadratic weight `c ‖x‖ ^ 2 + ⟪b, x⟫`. -/
structure Quadratic where
  /-- The coefficient of the squared length. -/
  square : ℝ
  /-- The linear part. -/
  linear : Point

namespace Quadratic

variable (W : Quadratic)

/-- The value of the quadratic weight. -/
def value (x : Point) : ℝ := W.square * ‖x‖ ^ 2 + ⟪W.linear, x⟫_ℝ

/-- The gradient of the quadratic weight. -/
def grad (x : Point) : Point := (2 * W.square) • x + W.linear

theorem contDiff_value : ContDiff ℝ ∞ W.value :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).add (contDiff_const.inner ℝ contDiff_id)

theorem hasFDerivAt_value (x : Point) : HasFDerivAt W.value (innerSL ℝ (W.grad x)) x := by
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul W.square).add
    (innerSL ℝ W.linear).hasFDerivAt
  refine h1.congr_fderiv ?_
  ext y
  simp only [grad, add_apply, smul_apply,
    innerSL_apply_apply, inner_add_left, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The displacement of the flow in the direction of the linear part. -/
def offset (s : ℝ) : ℝ :=
  if W.square = 0 then s else (Real.exp (2 * W.square * s) - 1) / (2 * W.square)

theorem offset_zero : W.offset 0 = 0 := by simp [offset]

theorem mul_offset (s : ℝ) : 2 * W.square * W.offset s + 1 = Real.exp (2 * W.square * s) := by
  unfold offset
  split
  · next h => simp [h]
  · next h =>
    have h2 : 2 * W.square ≠ 0 := mul_ne_zero two_ne_zero h
    rw [mul_div_cancel₀ _ h2]
    ring

theorem hasDerivAt_exp_rate (k s : ℝ) :
    HasDerivAt (fun s => Real.exp (k * s)) (k * Real.exp (k * s)) s := by
  refine ((hasDerivAt_id' s).const_mul k).exp.congr_deriv ?_
  ring

theorem hasDerivAt_offset (s : ℝ) :
    HasDerivAt W.offset (Real.exp (2 * W.square * s)) s := by
  by_cases h : W.square = 0
  · have h1 : W.offset = fun s => s := funext fun s => by simp [offset, h]
    rw [h1, h]
    simpa using hasDerivAt_id' s
  · have h1 : W.offset = fun s => (Real.exp (2 * W.square * s) - 1) / (2 * W.square) :=
      funext fun s => by simp [offset, h]
    rw [h1]
    refine (((hasDerivAt_exp_rate (2 * W.square) s).sub_const 1).div_const _).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero h)]

theorem offset_neg (s : ℝ) :
    W.offset (-s) = -((Real.exp (2 * W.square * s))⁻¹ * W.offset s) := by
  unfold offset
  split
  · next h => simp [h]
  · next h =>
    have h1 := Real.exp_ne_zero (2 * W.square * s)
    rw [mul_neg, Real.exp_neg]
    field_simp
    ring

/-- The flow of the gradient field at time `s`. -/
def flow (s : ℝ) : Scaling where
  rate := Real.exp (2 * W.square * s)
  rate_pos := Real.exp_pos _
  shift := W.offset s • W.linear

theorem flow_inv (s : ℝ) : (W.flow s).inv = W.flow (-s) := by
  unfold flow Scaling.inv
  congr 1
  · rw [mul_neg, Real.exp_neg]
  · rw [W.offset_neg, smul_smul, neg_smul]

theorem flow_zero_act (x : Point) : (W.flow 0).act x = x := by
  simp [flow, Scaling.act, offset_zero]

theorem amp_flow (s : ℝ) : (W.flow s).amp = Real.exp (3 * W.square * s) := by
  have h : (W.flow s).rate ^ 3 = Real.exp (3 * W.square * s) ^ 2 := by
    change Real.exp (2 * W.square * s) ^ 3 = _
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Scaling.amp, h, Real.sqrt_sq (Real.exp_pos _).le]

/-- The flow equation. -/
theorem hasDerivAt_flow (x : Point) (s : ℝ) :
    HasDerivAt (fun s => (W.flow s).act x) (W.grad ((W.flow s).act x)) s := by
  have h1 := ((hasDerivAt_exp_rate (2 * W.square) s).smul_const x).add
    ((W.hasDerivAt_offset s).smul_const W.linear)
  refine h1.congr_deriv ?_
  change (2 * W.square * Real.exp (2 * W.square * s)) • x +
    Real.exp (2 * W.square * s) • W.linear = (2 * W.square) •
      (Real.exp (2 * W.square * s) • x + W.offset s • W.linear) + W.linear
  conv_lhs => rw [← W.mul_offset s]
  rw [← W.mul_offset s]
  module

variable {U : Opens Point}

/-- The generator applied to a test function. -/
def genTest (f : 𝓓(U, ℂ)) : 𝓓(U, ℂ) where
  toFun := fun x => fderiv ℝ f x (W.grad x) + (3 * W.square : ℝ) • f x
  contDiff' := by
    have h1 : ContDiff ℝ ∞ (fun x => fderiv ℝ f x (W.grad x)) :=
      (f.contDiff.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])).clm_apply
        ((contDiff_id.const_smul (2 * W.square)).add contDiff_const)
    exact h1.add (f.contDiff.const_smul (3 * W.square))
  hasCompactSupport' := by
    refine f.hasCompactSupport.mono' fun x hx => ?_
    by_contra h
    apply hx
    have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport h
    have h2 : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => h (tsupport_fderiv_subset ℝ h3)
    simp [h1, h2]
  tsupport_subset' := by
    refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport (f : Point → ℂ))).trans
      f.tsupport_subset
    by_contra h
    apply hx
    have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport h
    have h2 : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => h (tsupport_fderiv_subset ℝ h3)
    simp [h1, h2]

theorem genTest_apply (f : 𝓓(U, ℂ)) (x : Point) :
    W.genTest f x = fderiv ℝ f x (W.grad x) + (3 * W.square : ℝ) • f x := rfl

/-- The pointwise derivative of the flow on a test function. -/
theorem hasDerivAt_flow_test (f : 𝓓(U, ℂ)) (x : Point) (s : ℝ) :
    HasDerivAt (fun s => ((W.flow s).amp : ℂ) • f ((W.flow s).act x))
      (((W.flow s).amp : ℂ) • W.genTest f ((W.flow s).act x)) s := by
  have h1 : HasDerivAt (fun s => ((W.flow s).amp : ℂ))
      ((3 * W.square * Real.exp (3 * W.square * s) : ℝ) : ℂ) s := by
    simp only [amp_flow]
    exact (hasDerivAt_exp_rate (3 * W.square) s).ofReal_comp
  have h2 : HasDerivAt (fun s => f ((W.flow s).act x))
      (fderiv ℝ f ((W.flow s).act x) (W.grad ((W.flow s).act x))) s :=
    ((f.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
      (W.hasDerivAt_flow x s)
  refine (h1.smul h2).congr_deriv ?_
  rw [genTest_apply, amp_flow, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- Pairings of test functions with the flow are differentiable. -/
theorem hasDerivAt_inner_flow_test (p f : 𝓓(U, ℂ)) (s : ℝ) :
    HasDerivAt (fun s => ⟪testLp U p, (W.flow s).lift ℂ (testLp U f)⟫_ℂ)
      ⟪testLp U p, (W.flow s).lift ℂ (testLp U (W.genTest f))⟫_ℂ s := by
  have key (g : 𝓓(U, ℂ)) (s : ℝ) : ⟪testLp U p, (W.flow s).lift ℂ (testLp U g)⟫_ℂ =
      ∫ x, conj (p x) * (((W.flow s).amp : ℂ) • g ((W.flow s).act x)) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_testLp p, (W.flow s).coeFn_lift (testLp U g),
      (W.flow s).quasi.ae (coeFn_testLp g)] with x h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply']
  simp only [key]
  obtain ⟨K, hK⟩ := (W.genTest f).hasCompactSupport.exists_bound_of_continuous
    (W.genTest f).continuous
  have hc (g : 𝓓(U, ℂ)) (s : ℝ) : Continuous fun x =>
      conj (p x) * (((W.flow s).amp : ℂ) • g ((W.flow s).act x)) :=
    (Complex.continuous_conj.comp p.continuous).mul
      ((g.continuous.comp (W.flow s).continuous_act).const_smul ((W.flow s).amp : ℂ))
  have hi (g : 𝓓(U, ℂ)) (s : ℝ) : Integrable fun x =>
      conj (p x) * (((W.flow s).amp : ℂ) • g ((W.flow s).act x)) :=
    (hc g s).integrable_of_hasCompactSupport
      ((p.hasCompactSupport.comp_left (g := fun z : ℂ => conj z) (by simp)).mul_right)
  let R : ℝ := Real.exp (|3 * W.square| * (|s| + 1))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s 1)
    (F' := fun s x => conj (p x) * (((W.flow s).amp : ℂ) • W.genTest f ((W.flow s).act x)))
    (bound := fun x => ‖p x‖ * (R * K)) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun s => (hc f s).aestronglyMeasurable) (hi f s)
    (hc (W.genTest f) s).aestronglyMeasurable (.of_forall fun x σ hσ => ?_)
    ((p.continuous.norm.integrable_of_hasCompactSupport p.hasCompactSupport.norm).mul_const _)
    (.of_forall fun x σ _ => ?_)).2
  · rw [norm_mul, RCLike.norm_conj, norm_smul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hK _) (norm_nonneg _)
      (Real.exp_pos _).le) (norm_nonneg _)
    rw [Complex.norm_real, amp_flow, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have h1 : |σ| ≤ |s| + 1 := by
      have h2 := abs_sub_abs_le_abs_sub σ s
      have h3 := Metric.mem_ball.mp hσ
      rw [Real.dist_eq] at h3
      linarith
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
  · exact (W.hasDerivAt_flow_test f x σ).const_mul _

/-- Second order expansion of the pairings of test functions with the flow. -/
theorem norm_flow_expansion_test (p f : 𝓓(U, ℂ)) (s : ℝ) :
    ‖⟪testLp U p, (W.flow s).lift ℂ (testLp U f)⟫_ℂ - ⟪testLp U p, testLp U f⟫_ℂ -
      (s : ℂ) * ⟪testLp U p, testLp U (W.genTest f)⟫_ℂ‖ ≤
      s ^ 2 * (‖testLp U (W.genTest p)‖ * ‖testLp U (W.genTest f)‖) := by
  set K := ‖testLp U (W.genTest p)‖ * ‖testLp U (W.genTest f)‖ with hK
  have h0 (g : Ambient ℂ) : (W.flow 0).lift ℂ g = g := by
    apply Lp.ext
    filter_upwards [(W.flow 0).coeFn_lift g] with x hx
    rw [hx, W.flow_zero_act, amp_flow]
    simp
  have hswap (p g : 𝓓(U, ℂ)) (s : ℝ) : ⟪testLp U p, (W.flow s).lift ℂ (testLp U g)⟫_ℂ =
      conj ⟪testLp U g, (W.flow (-s)).lift ℂ (testLp U p)⟫_ℂ := by
    rw [Scaling.inner_lift_right, W.flow_inv]
    exact (inner_conj_symm _ _).symm
  let d : ℝ → ℂ := fun s => ⟪testLp U p, (W.flow s).lift ℂ (testLp U (W.genTest f))⟫_ℂ
  have hd (s : ℝ) : HasDerivAt d (-conj ⟪testLp U (W.genTest f),
      (W.flow (-s)).lift ℂ (testLp U (W.genTest p))⟫_ℂ) s := by
    have h1 : d = fun s => conj ⟪testLp U (W.genTest f),
        (W.flow (-s)).lift ℂ (testLp U p)⟫_ℂ := funext fun s => hswap p (W.genTest f) s
    rw [h1]
    have h2 := (W.hasDerivAt_inner_flow_test (W.genTest f) p (-s)).scomp s (hasDerivAt_neg s)
    have h3 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h2
    refine h3.congr_deriv ?_
    simp
  have hd' (s : ℝ) : ‖-conj ⟪testLp U (W.genTest f),
      (W.flow (-s)).lift ℂ (testLp U (W.genTest p))⟫_ℂ‖ ≤ K := by
    rw [norm_neg, RCLike.norm_conj, hK, mul_comm]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map])
  have h1 (σ : ℝ) : ‖d σ - d 0‖ ≤ K * |σ| := by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := d) (C := K)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hd' x) (mem_univ 0) (mem_univ σ)
    simpa using h
  have hd0 : d 0 = ⟪testLp U p, testLp U (W.genTest f)⟫_ℂ := by
    simp only [d, h0]
  have h2 := (convex_closedBall (0 : ℝ) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => ⟪testLp U p, (W.flow s).lift ℂ (testLp U f)⟫_ℂ - (s : ℂ) * d 0)
    (f' := fun s => d s - d 0) (C := K * |s|) (x := 0) (y := s)
    (fun x _ => by
      have h := (W.hasDerivAt_inner_flow_test p f x).sub
        ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (d 0))
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp [d])
    (fun x hx => (h1 x).trans (mul_le_mul_of_nonneg_left (by simpa using hx) (by positivity)))
    (by simp) (by simp)
  simp only [h0, Complex.ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs, hd0] at h2
  have h3 : s ^ 2 * K = K * |s| * |s| := by
    rw [mul_assoc, abs_mul_abs_self]
    ring
  rw [h3]
  refine le_trans (le_of_eq ?_) h2
  congr 1
  ring

/-- A weight agrees with the quadratic weight on an open set. -/
def Agrees (a : Weight) (U : Opens Point) : Prop := ∀ x ∈ U, a x = W.value x

/-- The generator of the flow on the form domain. -/
def gen (a : Weight) (q : Ambient ℂ) (Q : Ambient Jet) : Ambient ℂ :=
  a.slopeDot Q + ((3 * W.square : ℝ) : ℂ) • q

variable {W} {a : Weight}

theorem Agrees.fderiv_eq (h : W.Agrees a U) {x : Point} (hx : x ∈ U) :
    fderiv ℝ a x = innerSL ℝ (W.grad x) := by
  have h1 : a.toFun =ᶠ[𝓝 x] W.value := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy using h y hy
  exact h1.fderiv_eq.trans (W.hasFDerivAt_value x).fderiv

/-- The generator on test functions. -/
theorem Agrees.gen_test (h : W.Agrees a U) (f : 𝓓(U, ℂ)) :
    W.gen a (testLp U f) (gradientLp U f) = testLp U (W.genTest f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (a.slopeDot (gradientLp U f))
      (((3 * W.square : ℝ) : ℂ) • testLp U f), a.coeFn_slopeDot (gradientLp U f),
    Lp.coeFn_smul ((3 * W.square : ℝ) : ℂ) (testLp U f), coeFn_testLp f, coeFn_gradientLp f,
    coeFn_testLp (W.genTest f)] with x h1 h2 h3 h4 h5 h6
  rw [gen, h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, h5, h6, genTest_apply]
  congr 1
  by_cases hx : x ∈ U
  · have h7 (i : Fin 3) : a.complexGradient x i = ((⟪W.grad x, frame i⟫_ℝ : ℝ) : ℂ) := by
      change ((fderiv ℝ a x (frame i) : ℝ) : ℂ) = _
      rw [h.fderiv_eq hx, innerSL_apply_apply]
    have h8 : W.grad x = ∑ i, ⟪frame i, W.grad x⟫_ℝ • frame i :=
      by
      conv_lhs => rw [← frame.sum_repr (W.grad x)]
      simp only [frame.repr_apply_apply]
    conv_rhs => rw [h8, map_sum]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h7, map_smul, RCLike.inner_apply', Complex.conj_ofReal, real_inner_comm,
      Complex.real_smul]
    rfl
  · have h7 : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => hx (f.tsupport_subset (tsupport_fderiv_subset ℝ h3))
    simp [h7]

/-- Second order expansion of the pairings with the flow on the form domain. -/
theorem Agrees.norm_flow_expansion (h : W.Agrees a U) {p q : Ambient ℂ} {P Q : Ambient Jet}
    (hp : InForm U p P) (hq : InForm U q Q) (s : ℝ) :
    ‖⟪p, (W.flow s).lift ℂ q⟫_ℂ - ⟪p, q⟫_ℂ - (s : ℂ) * ⟪p, W.gen a q Q⟫_ℂ‖ ≤
      s ^ 2 * (‖W.gen a p P‖ * ‖W.gen a q Q‖) := by
  refine quadratic_bound_closure (testLp U) (gradientLp U) (W.gen a) ?_ ((W.flow s).lift ℂ)
    ((W.flow s).lift ℂ).continuous s (s ^ 2) (fun f g => ?_) hp hq
  · exact (a.slopeDot.continuous.comp continuous_snd).add
      (continuous_fst.const_smul ((3 * W.square : ℝ) : ℂ))
  · rw [h.gen_test, h.gen_test]
    exact W.norm_flow_expansion_test f g s

/-- A function with a quadratic error has the derivative of its linear part. -/
theorem hasDerivAt_of_quadratic {y : ℝ → ℂ} {d : ℂ} {K : ℝ}
    (h : ∀ s, ‖y s - y 0 - (s : ℂ) * d‖ ≤ s ^ 2 * K) : HasDerivAt y d 0 := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun s : ℝ => y s - y 0 - (s - 0) • d) =O[𝓝 0] fun s : ℝ => s ^ 2 := by
    refine Asymptotics.IsBigO.of_bound K (.of_forall fun s => ?_)
    rw [sub_zero, Complex.real_smul, Real.norm_of_nonneg (sq_nonneg s), mul_comm K]
    exact h s
  refine h1.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two

/-- Pairings with the flow are differentiable at time zero. -/
theorem Agrees.hasDerivAt_flow (h : W.Agrees a U) {p q : Ambient ℂ} {P Q : Ambient Jet}
    (hp : InForm U p P) (hq : InForm U q Q) :
    HasDerivAt (fun s => ⟪p, (W.flow s).lift ℂ q⟫_ℂ) ⟪p, W.gen a q Q⟫_ℂ 0 := by
  have h0 : (W.flow 0).lift ℂ q = q := by
    apply Lp.ext
    filter_upwards [(W.flow 0).coeFn_lift q] with x hx
    rw [hx, W.flow_zero_act, amp_flow]
    simp
  refine hasDerivAt_of_quadratic (K := ‖W.gen a p P‖ * ‖W.gen a q Q‖) fun s => ?_
  rw [h0]
  exact h.norm_flow_expansion hp hq s

/-- The generator is skew on the form domain. -/
theorem Agrees.gen_skew (h : W.Agrees a U) {p q : Ambient ℂ} {P Q : Ambient Jet}
    (hp : InForm U p P) (hq : InForm U q Q) :
    ⟪p, W.gen a q Q⟫_ℂ = -⟪W.gen a p P, q⟫_ℂ := by
  have h1 := h.hasDerivAt_flow hp hq
  have h2 : HasDerivAt (fun s => ⟪q, (W.flow s).lift ℂ p⟫_ℂ) ⟪q, W.gen a p P⟫_ℂ (-0) := by
    rw [neg_zero]
    exact h.hasDerivAt_flow hq hp
  have h3 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h2.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)))
  have h4 : (fun s => ⟪p, (W.flow s).lift ℂ q⟫_ℂ) =
      fun s => conj ⟪q, (W.flow (-s)).lift ℂ p⟫_ℂ := by
    funext s
    rw [Scaling.inner_lift_right, W.flow_inv]
    exact (inner_conj_symm _ _).symm
  rw [h4] at h1
  refine (h1.unique h3).trans ?_
  have h5 : conj ⟪q, W.gen a p P⟫_ℂ = ⟪W.gen a p P, q⟫_ℂ := inner_conj_symm _ _
  simp [h5]

/-- Moving the weight across the Dirichlet form produces the generator. -/
theorem Agrees.form_weight (h : W.Agrees a U) {p q : Ambient ℂ} {P Q : Ambient Jet}
    (hp : InForm U p P) (hq : InForm U q Q) :
    ⟪P, a.mul Jet Q + a.slopeMul q⟫_ℂ =
      ⟪a.mul Jet P + a.slopeMul p, Q⟫_ℂ - 2 * ⟪p, W.gen a q Q⟫_ℂ := by
  have h1 := h.gen_skew hp hq
  have h2 : ⟪a.slopeMul p, Q⟫_ℂ = ⟪p, a.slopeDot Q⟫_ℂ := by
    have e1 : conj ⟪Q, a.slopeMul p⟫_ℂ = ⟪a.slopeMul p, Q⟫_ℂ := inner_conj_symm _ _
    have e2 : conj ⟪a.slopeDot Q, p⟫_ℂ = ⟪p, a.slopeDot Q⟫_ℂ := inner_conj_symm _ _
    rw [← e1, ← e2, a.inner_slopeDot_left]
  rw [inner_add_right, inner_add_left, h2, ← a.inner_slopeDot_left, a.inner_mul_left]
  simp only [gen, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal] at h1 ⊢
  linear_combination h1

end Quadratic

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
