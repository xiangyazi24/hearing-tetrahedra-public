import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Pointwise linear maps on square integrable fields

A bounded continuous field of linear maps acts on square integrable vector fields.
Multiplication by a smooth weight and multiplication of a scalar by the gradient of the weight
are the two instances used in energy estimates.
-/

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff BoundedContinuousFunction InnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The square integrability of a pointwise image. -/
theorem memLp_pointwise (B : Point →ᵇ (V →L[ℂ] W)) (w : Ambient V) :
    MemLp (fun x => B x (w x)) 2 volume := by
  refine (Lp.memLp w).of_le_mul (c := ‖B‖) ?_ (.of_forall fun x => ?_)
  · exact (ContinuousLinearMap.id ℂ (V →L[ℂ] W)).aestronglyMeasurable_comp₂
      B.continuous.aestronglyMeasurable (Lp.aestronglyMeasurable w)
  · exact ((B x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (B.norm_coe_le_norm x) (norm_nonneg _))

/-- The action of a bounded continuous field of linear maps on square integrable
fields. -/
def pointwise (B : Point →ᵇ (V →L[ℂ] W)) : Ambient V →L[ℂ] Ambient W :=
  LinearMap.mkContinuous
    { toFun := fun w => (memLp_pointwise B w).toLp _
      map_add' := fun w z => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add w z] with x hx
        rw [hx, Pi.add_apply, map_add, Pi.add_apply]
      map_smul' := fun c w => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c w] with x hx
        rw [hx, Pi.smul_apply, map_smul, Pi.smul_apply] }
    ‖B‖ fun w => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(memLp_pointwise B w).coeFn_toLp] with x hx
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx]
      exact ((B x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (B.norm_coe_le_norm x) (norm_nonneg _))

/-- The pointwise formula. -/
theorem coeFn_pointwise (B : Point →ᵇ (V →L[ℂ] W)) (w : Ambient V) :
    pointwise B w =ᵐ[volume] fun x => B x (w x) :=
  (memLp_pointwise B w).coeFn_toLp

/-- A pointwise comparison of two fields of linear maps gives a comparison of norms. -/
theorem norm_pointwise_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (B : Point →ᵇ (V →L[ℂ] W)) (A : Point →ᵇ (V →L[ℂ] Y)) {c : ℝ}
    (h : ∀ x v, ‖B x v‖ ≤ c * ‖A x v‖) (w : Ambient V) :
    ‖pointwise B w‖ ≤ c * ‖pointwise A w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_pointwise B w, coeFn_pointwise A w] with x h1 h2
  rw [h1, h2]
  exact h x _

/-- A real weight with bounded values and bounded slope. -/
structure Weight where
  /-- The weight function. -/
  toFun : Point → ℝ
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- Bounded values. -/
  bounded : ∃ c, ∀ x, |toFun x| ≤ c
  /-- Bounded slope. -/
  slope : ∃ c, ∀ x, ‖fderiv ℝ toFun x‖ ≤ c

instance : CoeFun Weight fun _ => Point → ℝ := ⟨Weight.toFun⟩

namespace Weight

variable (a : Weight)

/-- The complexified differential of the weight. -/
def differential (x : Point) : Point →L[ℝ] ℂ := Complex.ofRealCLM.comp (fderiv ℝ a x)

/-- The gradient of the weight as a complex vector. -/
def complexGradient (x : Point) : Jet := samples (a.differential x)

/-- The complexified weight has the complexified differential. -/
theorem hasFDerivAt_ofReal (x : Point) :
    HasFDerivAt (fun y => (a y : ℂ)) (a.differential x) x :=
  Complex.ofRealCLM.hasFDerivAt.comp x
    (a.smooth.differentiable (by simp) x).hasFDerivAt

/-- The Euclidean length of the gradient is the norm of the differential. -/
theorem norm_gradient (x : Point) : ‖a.complexGradient x‖ = ‖fderiv ℝ a x‖ := by
  let y : Point := (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ a x)
  have h1 (i : Fin 3) : a.complexGradient x i = ((⟪frame i, y⟫_ℝ : ℝ) : ℂ) := by
    change ((fderiv ℝ a x (frame i) : ℝ) : ℂ) = _
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have h2 : ‖a.complexGradient x‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← frame.sum_sq_norm_inner_right y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, Complex.norm_real]
  rw [← (InnerProductSpace.toDual ℝ Point).symm.norm_map (fderiv ℝ a x)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- The gradient depends continuously on the point. -/
theorem continuous_gradient : Continuous a.complexGradient :=
  samples.continuous.comp ((ContinuousLinearMap.compL ℝ Point ℝ ℂ Complex.ofRealCLM).continuous.comp
    (a.smooth.continuous_fderiv (by simp)))

/-- Multiplication by the weight, as a bounded field of linear maps. -/
def multiplier (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] : Point →ᵇ (V →L[ℂ] V) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (a x : ℂ) • ContinuousLinearMap.id ℂ V)
    ((Complex.continuous_ofReal.comp a.smooth.continuous).smul continuous_const)
    a.bounded.choose (fun x => by
      rw [norm_smul, Complex.norm_real]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (a.bounded.choose_spec x))

/-- Multiplication of a scalar by the gradient of the weight, as a bounded field of
linear maps. -/
def gradientField : Point →ᵇ (ℂ →L[ℂ] Jet) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ContinuousLinearMap.toSpanSingleton ℂ (a.complexGradient x))
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := Jet)).continuous.comp
      a.continuous_gradient)
    a.slope.choose (fun x => by
      rw [ContinuousLinearMap.norm_toSpanSingleton, a.norm_gradient]
      exact a.slope.choose_spec x)

/-- Multiplication of square integrable fields by the weight. -/
def mul (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] : Ambient V →L[ℂ] Ambient V :=
  pointwise (a.multiplier V)

/-- Multiplication of a square integrable function by the gradient of the weight. -/
def slopeMul : Ambient ℂ →L[ℂ] Ambient Jet := pointwise a.gradientField

/-- Pointwise value of the multiplication. -/
theorem multiplier_apply (x : Point) (v : V) : a.multiplier V x v = (a x : ℂ) • v := rfl

/-- Pointwise value of the multiplication by the gradient. -/
theorem gradientField_apply (x : Point) (v : ℂ) : a.gradientField x v = v • a.complexGradient x := rfl

/-- The weighted field, pointwise. -/
theorem coeFn_mul (w : Ambient V) : a.mul V w =ᵐ[volume] fun x => (a x : ℂ) • w x :=
  coeFn_pointwise _ w

/-- The product with the gradient, pointwise. -/
theorem coeFn_slopeMul (w : Ambient ℂ) :
    a.slopeMul w =ᵐ[volume] fun x => w x • a.complexGradient x :=
  coeFn_pointwise _ w

/-- Multiplication by a real weight is symmetric. -/
theorem inner_mul_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (w z : Ambient V) : ⟪a.mul V w, z⟫_ℂ = ⟪w, a.mul V z⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.coeFn_mul w, a.coeFn_mul z] with x h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- The two kinds of multiplication commute. -/
theorem slopeMul_mul (w : Ambient ℂ) : a.slopeMul (a.mul ℂ w) = a.mul Jet (a.slopeMul w) := by
  apply Lp.ext
  filter_upwards [a.coeFn_slopeMul (a.mul ℂ w), a.coeFn_mul w, a.coeFn_mul (a.slopeMul w),
    a.coeFn_slopeMul w] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_assoc]

end Weight

end HearingTetrahedra.Wave.LocalModel
