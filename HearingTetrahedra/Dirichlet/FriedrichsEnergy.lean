import HearingTetrahedra.TetraGram
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Complex.Basic

/-!
# Friedrichs energy and variational resolvent

The gradient closure of compactly supported smooth functions, its bounded inclusion into physical L²,
and the positive self-adjoint variational resolvent. Compactness is retained only as an implication of
compact inclusion; no Rellich theorem or second-order boundary regularity is assumed.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet
open TetraGram MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff Topology NNReal ENNReal InnerProductSpace

/-- Complex Euclidean three-space used for first derivatives. -/
abbrev Jet := EuclideanSpace ℂ (Fin 3)
/-- Ambient vector-valued L² space over the tetrahedral domain. -/
abbrev Ambient (V : Type*) [NormedAddCommGroup V] := Lp V 2 (MeasureTheory.volume : Measure Point)
/-- The open interior of the convex hull of four vertices. -/
def tetrahedronInterior (v : Face → Point) : Opens Point :=
  ⟨interior (convexHull ℝ (range v)), isOpen_interior⟩

/-- A nondegenerate tetrahedron has nonempty interior. -/
theorem interior_nonempty {v : Face → Point} (h : AffineIndependent ℝ v) :
    (tetrahedronInterior v : Set Point).Nonempty := by
  change (interior (convexHull ℝ (range v))).Nonempty
  rw [Convex.interior_nonempty_iff_affineSpan_eq_top]
  apply top_unique
  calc
    ⊤ = affineSpan ℝ (range v) := (h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).symm
    _ ≤ affineSpan ℝ (convexHull ℝ (range v)) := affineSpan_mono ℝ (subset_convexHull ℝ _)
  exact convex_convexHull ℝ _

/-- No finite total measure assumption: these test functions have compact support. -/
def testLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V]
    (U : Opens Point) : 𝓓(U,V) →ₗ[ℂ] Ambient V where
  toFun f := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The standard coordinate frame in three dimensions. -/
def frame := EuclideanSpace.basisFun (Fin 3) ℝ

/-- Collect directional derivatives into a complex three-vector, as a linear map. -/
def samplesL : (Point →L[ℝ] ℂ) →ₗ[ℂ] Jet where
  toFun d := WithLp.toLp 2 (fun i => d (frame i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Collect directional derivatives into a complex three-vector, as a continuous map. -/
def samples : (Point →L[ℝ] ℂ) →L[ℂ] Jet :=
  { samplesL with cont := (samplesL.restrictScalars ℝ).continuous_of_finiteDimensional }

/-- Package the derivative of a smooth scalar test as a smooth three-vector. -/
def smoothGradient (U : Opens Point) : 𝓓(U,ℂ) →L[ℂ] 𝓓(U,Jet) :=
  (TestFunction.postcompCLM samples).comp (TestFunction.fderivCLM ℂ ⊤ ⊤)

/-- Evaluate the packaged smooth gradient at a point. -/
theorem smoothGradient_apply {U : Opens Point} (f : 𝓓(U,ℂ)) (x : Point) :
    smoothGradient U f x = samples (fderiv ℝ f x) := by
  have hd := TestFunction.fderivCLM_apply_of_le (k := ⊤) (𝕜 := ℂ) f (by simp)
  change samples ((TestFunction.fderivCLM ℂ ⊤ ⊤ f) x) = _
  rw [congrFun hd x]

/-- Map a smooth scalar test function to its gradient in ambient L². -/
def gradientLp (U : Opens Point) : 𝓓(U,ℂ) →ₗ[ℂ] Ambient Jet :=
  (testLp U).comp (smoothGradient U).toLinearMap

/-- L²(Ω) in its zero-extension realization. -/
abbrev Physical (U : Opens Point) := ↥(testLp (V := ℂ) U).range.topologicalClosure
/-- The gradient-norm completion, in the Hilbert space of vector fields. -/
abbrev Energy (U : Opens Point) := ↥(gradientLp U).range.topologicalClosure

section Closure
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
/-- Restrict a linear map to the closure of its range. -/
def toClosedRange (A : X →ₗ[ℂ] Y) : X →ₗ[ℂ] A.range.topologicalClosure :=
  A.codRestrict _ (fun x => A.range.le_topologicalClosure (LinearMap.mem_range_self A x))

/-- The codomain-restricted map has dense range in the closed range. -/
theorem dense_toClosedRange (A : X →ₗ[ℂ] Y) : DenseRange (toClosedRange A) := by
  intro x
  apply closure_subtype.mpr
  have eqr : Subtype.val '' range (toClosedRange A) = range A := by
    ext z
    constructor
    · rintro ⟨_, ⟨t,rfl⟩,rfl⟩; exact ⟨t,rfl⟩
    · rintro ⟨t,rfl⟩; exact ⟨_,⟨t,rfl⟩,rfl⟩
  rw [eqr]
  exact x.property
end Closure

/-- Embed a smooth scalar test into the closed scalar L² range. -/
abbrev testValue (U : Opens Point) := toClosedRange (testLp (V := ℂ) U)
/-- Embed a smooth scalar test into the closed gradient L² range. -/
abbrev testEnergy (U : Opens Point) := toClosedRange (gradientLp U)

/-- The pure gradient inner product on energy space. -/
def form {U : Opens Point} (u w : Energy U) : ℂ := inner ℂ u w

/-- The bounded inclusion from gradient energy to physical L². -/
def inclusion (U : Opens Point) : Energy U →L[ℂ] Physical U :=
  (testValue U).extendOfNorm (testEnergy U)

/-- The operator norm of a differential is bounded by its three coordinate samples. -/
private theorem sampled_bound (d : Point →L[ℝ] ℂ) : ‖d‖ ≤ 3 * ‖samples d‖ := by
  refine d.opNorm_le_bound (hMp := mul_nonneg (by norm_num) (norm_nonneg _)) ?_
  intro x
  have he : d x = ∑ i, (frame.repr x i) • d (frame i) := by
    conv_lhs => rw [← frame.sum_repr x, map_sum]
    simp
  rw [he]
  calc
    _ ≤ ∑ i : Fin 3, ‖(frame.repr x i) • d (frame i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖x‖ * ‖samples d‖ := by
      apply Finset.sum_le_sum; intro i _
      rw [norm_smul]
      apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
      · simpa using (PiLp.norm_apply_le (frame.repr x) i)
      · exact PiLp.norm_apply_le (samples d) i
    _ = (3 * ‖samples d‖) * ‖x‖ := by simp; ring

/-- Bound the scalar L² norm by a multiple of the gradient norm on a bounded domain. -/
theorem core_poincare (U : Opens Point) (hU : Bornology.IsBounded (U : Set Point)) :
    ∃ C : ℝ, ∀ f : 𝓓(U,ℂ), ‖testValue U f‖ ≤ C * ‖testEnergy U f‖ := by
  let c : ℝ≥0 := MeasureTheory.eLpNormLESNormFDerivOfLeConst ℂ MeasureTheory.volume (U : Set Point) 2 2
  refine ⟨(c : ℝ) * 3, ?_⟩
  intro f
  let g := smoothGradient U f
  have hp := MeasureTheory.eLpNorm_le_eLpNorm_fderiv (μ := (MeasureTheory.volume : Measure Point))
    (u := (f : Point → ℂ)) (s := (U : Set Point)) (p := (2 : ℝ≥0))
    (f.contDiff.of_le (by simp)) (subset_tsupport _ |>.trans f.tsupport_subset)
    (by norm_num) (by rw [finrank_euclideanSpace_fin]; norm_num) hU
  have hc : eLpNorm (fderiv ℝ f) 2 (MeasureTheory.volume : Measure Point) ≤
      ENNReal.ofReal 3 * eLpNorm (g : Point → Jet) 2 MeasureTheory.volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    exact Filter.Eventually.of_forall (fun x => by
      rw [show g x = samples (fderiv ℝ f x) from smoothGradient_apply f x]
      exact sampled_bound _)
  have full : eLpNorm (f : Point → ℂ) 2 MeasureTheory.volume ≤ (c : ℝ≥0∞) *
      (ENNReal.ofReal 3 * eLpNorm (g : Point → Jet) 2 MeasureTheory.volume) :=
    hp.trans (mul_le_mul_of_nonneg_left hc (by finiteness))
  have hg : MemLp g 2 (MeasureTheory.volume : Measure Point) := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
  have ht : (c : ℝ≥0∞) * (ENNReal.ofReal 3 * eLpNorm (g : Point → Jet) 2 MeasureTheory.volume) ≠ ⊤ := by
    finiteness [hg.eLpNorm_lt_top.ne]
  have hr := ENNReal.toReal_mono ht full
  change ‖(f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f‖ ≤
    ((c : ℝ)*3) * ‖hg.toLp g‖
  simpa only [Lp.norm_toLp, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3), mul_assoc] using hr

/-- The inclusion agrees with the scalar embedding on smooth tests. -/
theorem inclusion_on_test {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point)) (f : 𝓓(U,ℂ)) :
    inclusion U (testEnergy U f) = testValue U f :=
  LinearMap.extendOfNorm_eq (dense_toClosedRange _) (core_poincare U hU) f

/-- The inclusion has dense range in physical L². -/
theorem inclusion_dense {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point)) :
    DenseRange (inclusion U) := by
  apply (dense_toClosedRange (testLp (V := ℂ) U)).mono
  rintro _ ⟨f,rfl⟩; exact ⟨_,inclusion_on_test hU f⟩

/-- A bounded, non-shifted inverse on the data space, via Riesz in the pure gradient norm. -/
def resolvent (U : Opens Point) : Physical U →L[ℂ] Physical U :=
  (inclusion U).comp (inclusion U).adjoint

/-- The adjoint of inclusion satisfies the variational identity. -/
theorem variational_identity {U : Opens Point} (f : Physical U) (w : Energy U) :
    form ((inclusion U).adjoint f) w = inner ℂ f (inclusion U w) :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- The variational resolvent is self-adjoint. -/
theorem resolvent_selfAdjoint (U : Opens Point) : IsSelfAdjoint (resolvent U) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  simp [resolvent]

/-- The variational resolvent is positive. -/
theorem resolvent_positive {U : Opens Point} (f : Physical U) :
    0 ≤ (inner ℂ f (resolvent U f)).re := by
  change 0 ≤ (inner ℂ f (inclusion U ((inclusion U).adjoint f))).re
  rw [← variational_identity (U:=U) f ((inclusion U).adjoint f)]
  change 0 ≤ (inner ℂ ((inclusion U).adjoint f) ((inclusion U).adjoint f)).re
  exact inner_self_nonneg (𝕜 := ℂ) (x := ((inclusion U).adjoint f : Energy U))

/-- The variational resolvent is injective on bounded domains. -/
theorem resolvent_injective {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point)) :
    Function.Injective (resolvent U) := by
  apply (inclusion U).self_comp_adjoint_injective_iff.mpr
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [← ContinuousLinearMap.orthogonal_range, ← Submodule.orthogonal_closure]
  have hd : (inclusion U).range.topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp (inclusion_dense hU)
  simp [hd]

/-- The Friedrichs graph is a relation on physical L², not an arbitrary H² definition. -/
def graph (U : Opens Point) (u f : Physical U) : Prop :=
  ∃ v : Energy U, inclusion U v = u ∧ ∀ z : Energy U, form v z = inner ℂ f (inclusion U z)

/-- Characterize the variational graph by the resolvent. -/
theorem graph_iff_resolvent {U : Opens Point} (u f : Physical U) :
    graph U u f ↔ resolvent U f = u := by
  constructor
  · rintro ⟨v,hu,hv⟩
    have he : (inclusion U).adjoint f = v := by
      apply ext_inner_right ℂ
      intro z
      exact (variational_identity f z).trans (hv z).symm
    simpa [resolvent,he] using hu
  · intro h
    exact ⟨_,h,variational_identity f⟩

/-- Compactness of inclusion implies compactness of the resolvent. -/
theorem resolvent_compact_of_inclusion {U : Opens Point} (hj : IsCompactOperator (inclusion U)) :
    IsCompactOperator (resolvent U) := hj.comp_clm _

/-- Differentiate a test function in one coordinate direction. -/
private def D (U : Opens Point) (i : Fin 3) : 𝓓(U, ℂ) →L[ℂ] 𝓓(U, ℂ) := TestFunction.lineDerivCLM ℂ (frame i)

/-- Coordinate differentiation is evaluation of the Fréchet derivative on the frame. -/
private theorem D_apply {U : Opens Point} (f : 𝓓(U, ℂ)) (i : Fin 3) (x : Point) : D U i f x = fderiv ℝ f x (frame i) := by
  change TestFunction.lineDerivCLM ℂ (frame i) f x = _
  rw [TestFunction.lineDerivCLM_eq_fderivCLM]
  have h := TestFunction.fderivCLM_apply_of_le (k := ⊤) (𝕜 := ℂ) f (by simp)
  exact congrArg (fun (p : Point → Point →L[ℝ] ℂ) => p x (frame i)) h

/-- Coordinates of the packaged gradient agree with coordinate derivatives. -/
private theorem coord_grad {U : Opens Point} (f : 𝓓(U, ℂ)) (i : Fin 3) (x : Point) : (smoothGradient U f x) i = D U i f x := by
  rw [smoothGradient_apply, D_apply]; rfl

/-- Products of compactly supported smooth scalar tests are integrable. -/
private theorem scalar_integrable {U : Opens Point} (a b : 𝓓(U, ℂ)) : Integrable (fun x => star (a x) * b x) (MeasureTheory.volume : Measure Point) :=
  (a.continuous.star.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left

/-- Compact support permits integration by parts in each coordinate direction. -/
private theorem scalar_green {U : Opens Point} (f g : 𝓓(U, ℂ)) (i : Fin 3) :
    (∫ x, star (f x) * (D U i g x)) = -(∫ x, star (D U i f x) * g x) := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (B := B) (μ := MeasureTheory.volume) (v := frame i) (f := (f : Point → ℂ)) (g := (g : Point → ℂ)) (f' := (D U i f : Point → ℂ)) (g' := (D U i g : Point → ℂ))
    (scalar_integrable (D U i f) g) (scalar_integrable f (D U i g)) (scalar_integrable f g)
    (fun x _ => by rw [D_apply]; exact ((f.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt _))
    (fun x _ => by rw [D_apply]; exact ((g.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt _))

/-- The L² pairing of embedded smooth tests is the integral of their pointwise pairing. -/
private theorem core_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V] {U : Opens Point} (f g : 𝓓(U, V)) :
  inner ℂ (testLp U f) (testLp U g) = ∫ x, inner ℂ (f x) (g x) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hf : (testLp U f : Point → V) =ᵐ[MeasureTheory.volume] (f : Point → V) :=
    MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
  have hg : (testLp U g : Point → V) =ᵐ[MeasureTheory.volume] (g : Point → V) :=
    MemLp.coeFn_toLp (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport)
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy]

/-- The scalar pairing on the dense test range is the usual integral pairing. -/
private theorem core_value_pair {U : Opens Point} (f g : 𝓓(U,ℂ)) :
  inner ℂ (testValue U f) (testValue U g) = ∫ x, star (f x) * g x := by
  change inner ℂ (testLp U f) (testLp U g) = _
  rw [core_pair]
  simp only [RCLike.inner_apply', starRingEnd_apply]

/-- On smooth tests, the gradient pairing is pairing with the negative coordinate Laplacian. -/
private theorem core_green {U : Opens Point} (f t : 𝓓(U,ℂ)) :
    inner ℂ (testEnergy U f) (testEnergy U t) = inner ℂ (-∑ i, testValue U (D U i (D U i f))) (testValue U t) := by
  have hsum : (∫ x, inner ℂ (smoothGradient U f x) (smoothGradient U t x)) =
      ∫ x, ∑ i, star (D U i f x) * D U i t x := by
    refine integral_congr_ae (G := ℂ) ?_
    filter_upwards [] with x
    simp only [PiLp.inner_apply (𝕜 := ℂ), coord_grad, RCLike.inner_apply',
      starRingEnd_apply]
  change inner ℂ (testLp U (smoothGradient U f)) (testLp U (smoothGradient U t)) = _
  calc
    _ = ∫ x, inner ℂ (smoothGradient U f x) (smoothGradient U t x) :=
      core_pair (smoothGradient U f) (smoothGradient U t)
    _ = ∫ x, ∑ i, star (D U i f x) * D U i t x := hsum
    _ = ∑ i, ∫ x, star (D U i f x) * D U i t x :=
      integral_finsetSum _ (fun i _ => scalar_integrable _ _)
    _ = ∑ i, -inner ℂ (testValue U (D U i (D U i f))) (testValue U t) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [core_value_pair]
      exact scalar_green (D U i f) t i
    _ = inner ℂ (-∑ i, testValue U (D U i (D U i f))) (testValue U t) := by
      symm
      calc
        _ = -inner ℂ (∑ i, testValue U (D U i (D U i f))) (testValue U t) :=
          inner_neg_left _ _
        _ = -∑ i, inner ℂ (testValue U (D U i (D U i f))) (testValue U t) :=
          congrArg Neg.neg (sum_inner (𝕜 := ℂ) Finset.univ _ _)
        _ = _ := (Finset.sum_neg_distrib
          (fun i : Fin 3 => inner ℂ (testValue U (D U i (D U i f))) (testValue U t))).symm

/-- The pairing of the energy space with a test function is the pairing of the physical space with
the negative Laplacian of the function. -/
private theorem inner_testEnergy {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (f : 𝓓(U,ℂ)) (x : Energy U) : inner ℂ (testEnergy U f) x =
      inner ℂ (-∑ i, testValue U (D U i (D U i f))) (inclusion U x) :=
  congrFun (DenseRange.equalizer (dense_toClosedRange (gradientLp U))
    (g := fun x : Energy U => inner ℂ (testEnergy U f) x)
    (h := fun x : Energy U => inner ℂ (-∑ i, testValue U (D U i (D U i f))) (inclusion U x))
    (innerSL ℂ (testEnergy U f)).continuous
    ((innerSL ℂ (-∑ i, testValue U (D U i (D U i f)))).comp (inclusion U)).continuous
    (funext fun t => (core_green f t).trans (congrArg
      (fun y : Physical U => inner ℂ (-∑ i, testValue U (D U i (D U i f))) y)
      (inclusion_on_test hU t).symm))) x

/-- The inclusion is injective on bounded domains. -/
theorem inclusion_injective {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point)) : Function.Injective (inclusion U) := by
  refine (injective_iff_map_eq_zero (inclusion U)).mpr fun z hz => ?_
  have orth : (fun x : Energy U => inner ℂ x z) = fun _ => (0 : ℂ) :=
    DenseRange.equalizer (dense_toClosedRange (gradientLp U))
      (innerSLFlip ℂ z).continuous continuous_const
      (funext fun f => (inner_testEnergy hU f z).trans
        ((congrArg (fun y : Physical U => inner ℂ (-∑ i, testValue U (D U i (D U i f))) y) hz).trans
          (inner_zero_right _)))
  exact inner_self_eq_zero.mp (congrFun orth z)

end HearingTetrahedra.Dirichlet
