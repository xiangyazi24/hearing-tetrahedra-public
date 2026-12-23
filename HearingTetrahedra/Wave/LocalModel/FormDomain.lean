import HearingTetrahedra.Wave.LocalModel.PointwiseMaps

/-!
# The Dirichlet form domain and weak resolvent equations

The form domain of an open set is the closure of the pairs (test function, gradient).
Multiplication by a weight maps the form domain of `U` to that of every open set containing the
part of `U` on the support of the weight. Testing the equation `(A + l²) w = u` with `a² w`
gives the weighted energy identities.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

variable {U U' : Opens Point} {w u φ : Ambient ℂ} {G Φ : Ambient Jet} {l : ℝ}

/-- `w` lies in the form domain of `U` and `G` is its gradient. -/
def InForm (U : Opens Point) (w : Ambient ℂ) (G : Ambient Jet) : Prop :=
  (w, G) ∈ closure (range fun f : 𝓓(U, ℂ) => (testLp U f, gradientLp U f))

/-- `w` is a weak solution of `(A + l²) w = u` for the Dirichlet operator `A` of `U`,
with gradient `G`. -/
structure Resolves (U : Opens Point) (l : ℝ) (u w : Ambient ℂ) (G : Ambient Jet) : Prop where
  /-- The solution lies in the form domain. -/
  inForm : InForm U w G
  /-- The equation tested with compactly supported smooth functions. -/
  weak : ∀ f : 𝓓(U, ℂ), ⟪gradientLp U f, G⟫_ℂ + (l : ℂ) ^ 2 * ⟪testLp U f, w⟫_ℂ =
    ⟪testLp U f, u⟫_ℂ

/-- A linear relation between pairings passes to the closure of a set of pairs. -/
theorem pairing_of_mem_closure {D X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (a : D → X) (b : D → Y) (G : Y) (w u : X)
    (c : ℂ) (h : ∀ d, ⟪b d, G⟫_ℂ + c * ⟪a d, w⟫_ℂ = ⟪a d, u⟫_ℂ) {x : X} {y : Y}
    (hx : (x, y) ∈ closure (range fun d => (a d, b d))) :
    ⟪y, G⟫_ℂ + c * ⟪x, w⟫_ℂ = ⟪x, u⟫_ℂ := by
  have h1 : Continuous fun p : X × Y => ⟪p.2, G⟫_ℂ := continuous_snd.inner continuous_const
  have h2 (z : X) : Continuous fun p : X × Y => ⟪p.1, z⟫_ℂ :=
    continuous_fst.inner continuous_const
  have h3 : IsClosed {p : X × Y | ⟪p.2, G⟫_ℂ + c * ⟪p.1, w⟫_ℂ = ⟪p.1, u⟫_ℂ} :=
    isClosed_eq (h1.add (continuous_const.mul (h2 w))) (h2 u)
  have h4 : range (fun d => (a d, b d)) ⊆
      {p : X × Y | ⟪p.2, G⟫_ℂ + c * ⟪p.1, w⟫_ℂ = ⟪p.1, u⟫_ℂ} := by
    rintro _ ⟨d, rfl⟩
    exact h d
  exact closure_minimal h4 h3 hx

/-- The weak equation holds against the whole form domain. -/
theorem Resolves.pair (h : Resolves U l u w G) (hφ : InForm U φ Φ) :
    ⟪Φ, G⟫_ℂ + (l : ℂ) ^ 2 * ⟪φ, w⟫_ℂ = ⟪φ, u⟫_ℂ :=
  pairing_of_mem_closure (testLp U) (gradientLp U) G w u _ h.weak hφ

/-- The product of a test function with a weight, supported in a second open set. -/
def Weight.test (a : Weight) (h : tsupport a ∩ (U : Set Point) ⊆ U') (f : 𝓓(U, ℂ)) :
    𝓓(U', ℂ) where
  toFun := fun x => (a x : ℂ) * f x
  contDiff' := (Complex.ofRealCLM.contDiff.comp a.smooth).mul f.contDiff
  hasCompactSupport' := f.hasCompactSupport.mul_left
  tsupport_subset' := by
    have h1 : tsupport (fun x => (a x : ℂ) * f x) ⊆ tsupport a := by
      apply closure_mono
      intro x hx hz
      exact hx (by simp [hz])
    have h2 : tsupport (fun x => (a x : ℂ) * f x) ⊆ tsupport f :=
      closure_mono (Function.support_mul_subset_right _ _)
    exact fun x hx => h ⟨h1 hx, f.tsupport_subset (h2 hx)⟩

/-- A square integrable class of a test function is the function almost everywhere. -/
theorem coeFn_testLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] (f : 𝓓(U, V)) : testLp U f =ᵐ[volume] (f : Point → V) :=
  MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)

/-- The gradient of a test function, pointwise. -/
theorem coeFn_gradientLp (f : 𝓓(U, ℂ)) :
    gradientLp U f =ᵐ[volume] fun x => samples (fderiv ℝ f x) := by
  filter_upwards [coeFn_testLp (smoothGradient U f)] with x hx
  exact hx.trans (smoothGradient_apply f x)

/-- Multiplication of a test function by a weight, in square mean. -/
theorem Weight.testLp_test (a : Weight) (h : tsupport a ∩ (U : Set Point) ⊆ U')
    (f : 𝓓(U, ℂ)) : testLp U' (a.test h f) = a.mul ℂ (testLp U f) := by
  apply Lp.ext
  filter_upwards [coeFn_testLp (a.test h f), a.coeFn_mul (testLp U f), coeFn_testLp f]
    with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- The gradient of the product of a test function with a weight. -/
theorem Weight.gradientLp_test (a : Weight) (h : tsupport a ∩ (U : Set Point) ⊆ U')
    (f : 𝓓(U, ℂ)) : gradientLp U' (a.test h f) =
      a.mul Jet (gradientLp U f) + a.slopeMul (testLp U f) := by
  apply Lp.ext
  filter_upwards [coeFn_gradientLp (a.test h f), a.coeFn_mul (gradientLp U f),
    a.coeFn_slopeMul (testLp U f), coeFn_testLp f, coeFn_gradientLp f,
    Lp.coeFn_add (a.mul Jet (gradientLp U f)) (a.slopeMul (testLp U f))]
    with x h1 h2 h3 h4 h5 h6
  rw [h6, Pi.add_apply, h1, h2, h3, h4, h5]
  have hd : HasFDerivAt (a.test h f) ((a x : ℂ) • fderiv ℝ f x + f x • a.differential x) x :=
    (a.hasFDerivAt_ofReal x).mul (f.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [hd.fderiv, map_add, map_smul, map_smul]
  rfl

/-- Multiplication by a weight maps form domains to form domains. -/
theorem InForm.mul (hw : InForm U w G) (a : Weight)
    (h : tsupport a ∩ (U : Set Point) ⊆ U') :
    InForm U' (a.mul ℂ w) (a.mul Jet G + a.slopeMul w) := by
  have hc : Continuous fun p : Ambient ℂ × Ambient Jet =>
      (a.mul ℂ p.1, a.mul Jet p.2 + a.slopeMul p.1) := by fun_prop
  refine map_mem_closure (f := fun p : Ambient ℂ × Ambient Jet =>
    (a.mul ℂ p.1, a.mul Jet p.2 + a.slopeMul p.1)) hc hw ?_
  rintro _ ⟨f, rfl⟩
  refine ⟨a.test h f, ?_⟩
  simp only [a.testLp_test h f, a.gradientLp_test h f]

/-- The algebraic form of the weighted energy identity: the pairing of the gradient of
`a² w` with the gradient of `w`. -/
theorem re_inner_weighted (a : Weight) (w : Ambient ℂ) (G : Ambient Jet) :
    (⟪a.mul Jet (a.mul Jet G + a.slopeMul w) + a.slopeMul (a.mul ℂ w), G⟫_ℂ).re =
      ‖a.mul Jet G + a.slopeMul w‖ ^ 2 - ‖a.slopeMul w‖ ^ 2 := by
  set H := a.mul Jet G + a.slopeMul w with hH
  have h1 : a.mul Jet G = H - a.slopeMul w := by rw [hH, add_sub_cancel_right]
  rw [inner_add_left, a.slopeMul_mul, a.inner_mul_left, a.inner_mul_left, h1, inner_sub_right,
    inner_sub_right, Complex.add_re, Complex.sub_re, Complex.sub_re]
  have h2 := inner_re_symm (𝕜 := ℂ) H (a.slopeMul w)
  have h3 := inner_self_eq_norm_sq (𝕜 := ℂ) H
  have h4 := inner_self_eq_norm_sq (𝕜 := ℂ) (a.slopeMul w)
  simp only [RCLike.re_to_complex] at h2 h3 h4
  rw [h2, h3, h4]
  ring

/-- The real part of the weighted square norm. -/
theorem re_inner_square (a : Weight) (l : ℝ) (w : Ambient ℂ) :
    ((l : ℂ) ^ 2 * ⟪a.mul ℂ (a.mul ℂ w), w⟫_ℂ).re = l ^ 2 * ‖a.mul ℂ w‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (a.mul ℂ w)
  rw [RCLike.re_to_complex] at h
  rw [a.inner_mul_left, ← Complex.ofReal_pow, Complex.re_ofReal_mul, h]

/-- The weighted energy identity for a weak solution. -/
theorem Resolves.weighted (h : Resolves U l u w G) (a : Weight) :
    ‖a.mul Jet G + a.slopeMul w‖ ^ 2 + l ^ 2 * ‖a.mul ℂ w‖ ^ 2 =
      ‖a.slopeMul w‖ ^ 2 + (⟪a.mul ℂ w, a.mul ℂ u⟫_ℂ).re := by
  have hs : tsupport a ∩ (U : Set Point) ⊆ U := inter_subset_right
  have h1 := congrArg Complex.re (h.pair ((h.inForm.mul a hs).mul a hs))
  rw [Complex.add_re, re_inner_weighted, re_inner_square, a.inner_mul_left (a.mul ℂ w) u] at h1
  linarith

/-- The energy identity for the difference of two solutions with the same source on two
open sets that agree on the support of the weight. -/
theorem Resolves.weighted_sub {w' : Ambient ℂ} {G' : Ambient Jet} (h : Resolves U l u w G)
    (h' : Resolves U' l u w' G') (a : Weight) (hs : tsupport a ∩ (U : Set Point) ⊆ U')
    (hs' : tsupport a ∩ (U' : Set Point) ⊆ U) :
    ‖a.mul Jet (G - G') + a.slopeMul (w - w')‖ ^ 2 + l ^ 2 * ‖a.mul ℂ (w - w')‖ ^ 2 =
      ‖a.slopeMul (w - w')‖ ^ 2 := by
  have hU : tsupport a ∩ (U : Set Point) ⊆ U := inter_subset_right
  have hU' : tsupport a ∩ (U' : Set Point) ⊆ U' := inter_subset_right
  have e1 := h.pair ((h.inForm.mul a hU).mul a hU)
  have e2 := h.pair ((h'.inForm.mul a hs').mul a hU)
  have e3 := h'.pair ((h.inForm.mul a hs).mul a hU')
  have e4 := h'.pair ((h'.inForm.mul a hU').mul a hU')
  have key : ⟪a.mul Jet (a.mul Jet (G - G') + a.slopeMul (w - w')) +
      a.slopeMul (a.mul ℂ (w - w')), G - G'⟫_ℂ +
      (l : ℂ) ^ 2 * ⟪a.mul ℂ (a.mul ℂ (w - w')), w - w'⟫_ℂ = 0 := by
    simp only [map_sub, map_add, inner_add_left, inner_sub_left, inner_sub_right] at e1 e2 e3 e4 ⊢
    linear_combination e1 - e2 - e3 + e4
  have h1 := congrArg Complex.re key
  rw [Complex.add_re, re_inner_weighted, re_inner_square, Complex.zero_re] at h1
  linarith

end HearingTetrahedra.Wave.LocalModel
