import HearingTetrahedra.Wave.LocalModel.SolutionSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! # Dilations with a shift on square integrable fields

The affine map `x ↦ r x + b`, with `r > 0`, acts on square integrable fields by
composition and the factor `r ^ (3/2)`. This is an isometry whose adjoint is the action
of the inverse map. It maps the form domain of `U` to the form domain of every open set
containing the preimage of `U`, and it multiplies gradients by `r`. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate Distributions ContDiff ENNReal
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open LocalModel

/-- The affine map `x ↦ rate • x + shift` with a positive rate. -/
structure Scaling where
  /-- The dilation factor. -/
  rate : ℝ
  /-- The dilation factor is positive. -/
  rate_pos : 0 < rate
  /-- The translation. -/
  shift : Point

namespace Scaling

variable (S : Scaling)

/-- The affine map of a scaling. -/
def act (x : Point) : Point := S.rate • x + S.shift

/-- The inverse scaling. -/
def inv : Scaling where
  rate := S.rate⁻¹
  rate_pos := inv_pos.mpr S.rate_pos
  shift := -(S.rate⁻¹ • S.shift)

/-- The inverse scaling undoes the scaling. -/
theorem inv_act (x : Point) : S.inv.act (S.act x) = x := by
  simp [act, inv, smul_smul, inv_mul_cancel₀ S.rate_pos.ne']

/-- The scaling undoes the inverse scaling. -/
theorem act_inv (x : Point) : S.act (S.inv.act x) = x := by
  simp [act, inv, smul_smul, mul_inv_cancel₀ S.rate_pos.ne']

theorem continuous_act : Continuous S.act := by
  unfold act
  fun_prop

/-- The affine map as a homeomorphism. -/
def homeo : Point ≃ₜ Point where
  toFun := S.act
  invFun := S.inv.act
  left_inv := S.inv_act
  right_inv := S.act_inv
  continuous_toFun := S.continuous_act
  continuous_invFun := S.inv.continuous_act

/-- Change of variables for the affine map. -/
theorem integral_act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Point → E) :
    ∫ x, h (S.act x) = (S.rate ^ 3)⁻¹ • ∫ x, h x := by
  have h1 := Measure.integral_comp_smul (volume : Measure Point) (fun x => h (x + S.shift)) S.rate
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos S.rate_pos 3)),
    integral_add_right_eq_self] at h1
  exact h1

/-- The image of the volume. -/
theorem map_act : Measure.map S.act volume =
    ENNReal.ofReal ((S.rate ^ 3)⁻¹) • (volume : Measure Point) := by
  have h1 : S.act = (fun y => y + S.shift) ∘ fun x => S.rate • x := rfl
  rw [h1, ← Measure.map_map (measurable_add_const _) (measurable_const_smul _),
    Measure.map_addHaar_smul volume S.rate_pos.ne', Measure.map_smul,
    (measurePreserving_add_right volume S.shift).map_eq, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos S.rate_pos 3))]

/-- Null sets are preserved. -/
theorem quasi : Measure.QuasiMeasurePreserving S.act volume (volume : Measure Point) :=
  ⟨S.continuous_act.measurable, by
    rw [S.map_act]
    exact Measure.smul_absolutelyContinuous⟩

/-- The amplitude which makes the action isometric. -/
def amp : ℝ := Real.sqrt (S.rate ^ 3)

theorem amp_sq : S.amp ^ 2 = S.rate ^ 3 := Real.sq_sqrt (pow_pos S.rate_pos 3).le

theorem amp_mul_inv : S.amp * S.inv.amp = 1 := by
  rw [amp, amp, ← Real.sqrt_mul (pow_pos S.rate_pos 3).le, inv, ← mul_pow,
    mul_inv_cancel₀ S.rate_pos.ne', one_pow, Real.sqrt_one]

section Fields

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The composition is square integrable. -/
theorem memLp_act (f : Ambient V) : MemLp (fun x => (S.amp : ℂ) • f (S.act x)) 2 volume := by
  have h1 : AEStronglyMeasurable (fun x => f x) (Measure.map S.act volume) := by
    rw [S.map_act]
    exact (Lp.aestronglyMeasurable f).smul_measure _
  have h2 : MemLp ((fun x => f x) ∘ S.act) 2 volume := by
    refine (memLp_map_measure_iff h1 S.continuous_act.aemeasurable).1 ?_
    rw [S.map_act]
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  exact h2.const_smul (S.amp : ℂ)

private def liftFun (f : Ambient V) : Ambient V := (S.memLp_act f).toLp _

private theorem coeFn_liftFun (f : Ambient V) :
    S.liftFun f =ᵐ[volume] fun x => (S.amp : ℂ) • f (S.act x) := (S.memLp_act f).coeFn_toLp

private theorem inner_liftFun (f g : Ambient V) : ⟪S.liftFun f, S.liftFun g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ x, ⟪S.liftFun f x, S.liftFun g x⟫_ℂ =
      ∫ x, (S.rate ^ 3 : ℝ) • ⟪f (S.act x), g (S.act x)⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [S.coeFn_liftFun f, S.coeFn_liftFun g] with x h1 h2
    rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← S.amp_sq, Complex.real_smul]
    push_cast
    ring
  rw [h1, integral_smul, S.integral_act (fun x => ⟪f x, g x⟫_ℂ), smul_smul,
    mul_inv_cancel₀ (pow_pos S.rate_pos 3).ne', one_smul]

variable (V) in
/-- The isometric action of a scaling on square integrable fields. -/
def lift : Ambient V →ₗᵢ[ℂ] Ambient V :=
  LinearMap.isometryOfInner
    { toFun := S.liftFun
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [S.coeFn_liftFun (f + g), S.coeFn_liftFun f, S.coeFn_liftFun g,
          Lp.coeFn_add (S.liftFun f) (S.liftFun g), S.quasi.ae (Lp.coeFn_add f g)]
          with x h1 h2 h3 h4 h5
        rw [h4, Pi.add_apply, h1, h2, h3, h5, Pi.add_apply, smul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [S.coeFn_liftFun (c • f), S.coeFn_liftFun f,
          Lp.coeFn_smul c (S.liftFun f), S.quasi.ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h3, Pi.smul_apply, h1, h2, h4, Pi.smul_apply, smul_comm] }
    S.inner_liftFun

/-- The action, pointwise. -/
theorem coeFn_lift (f : Ambient V) :
    S.lift V f =ᵐ[volume] fun x => (S.amp : ℂ) • f (S.act x) := S.coeFn_liftFun f

/-- The action undoes the action of the inverse. -/
theorem lift_lift_inv (f : Ambient V) : S.lift V (S.inv.lift V f) = f := by
  apply Lp.ext
  filter_upwards [S.coeFn_lift (S.inv.lift V f), S.quasi.ae (S.inv.coeFn_lift f)] with x h1 h2
  rw [h1, h2, S.inv_act, smul_smul, ← Complex.ofReal_mul, S.amp_mul_inv, Complex.ofReal_one,
    one_smul]

/-- The adjoint of the action is the action of the inverse. -/
theorem inner_lift_left (f g : Ambient V) :
    ⟪S.lift V f, g⟫_ℂ = ⟪f, S.inv.lift V g⟫_ℂ := by
  conv_lhs => rw [← S.lift_lift_inv g]
  exact (S.lift V).inner_map_map _ _

/-- The adjoint of the action of the inverse is the action. -/
theorem inner_lift_right (f g : Ambient V) :
    ⟪f, S.lift V g⟫_ℂ = ⟪S.inv.lift V f, g⟫_ℂ := by
  have h1 : conj ⟪S.lift V g, f⟫_ℂ = ⟪f, S.lift V g⟫_ℂ := inner_conj_symm _ _
  have h2 : conj ⟪g, S.inv.lift V f⟫_ℂ = ⟪S.inv.lift V f, g⟫_ℂ := inner_conj_symm _ _
  rw [← h1, ← h2, S.inner_lift_left]

end Fields

variable {U U' : Opens Point}

/-- The composition of a test function with a scaling. -/
def test (h : S.act ⁻¹' (U : Set Point) ⊆ U') (f : 𝓓(U, ℂ)) : 𝓓(U', ℂ) where
  toFun := fun x => (S.amp : ℂ) • f (S.act x)
  contDiff' := (f.contDiff.comp ((contDiff_id.const_smul S.rate).add contDiff_const)).const_smul _
  hasCompactSupport' := (f.hasCompactSupport.comp_homeomorph S.homeo).smul_left
    (f := fun _ => (S.amp : ℂ))
  tsupport_subset' := (tsupport_smul_subset_right (fun _ => (S.amp : ℂ)) _).trans
    ((tsupport_comp_subset_preimage _ S.continuous_act).trans
      ((preimage_mono f.tsupport_subset).trans h))

theorem test_apply (h : S.act ⁻¹' (U : Set Point) ⊆ U') (f : 𝓓(U, ℂ)) (x : Point) :
    S.test h f x = (S.amp : ℂ) • f (S.act x) := rfl

/-- The class of a scaled test function. -/
theorem testLp_test (h : S.act ⁻¹' (U : Set Point) ⊆ U') (f : 𝓓(U, ℂ)) :
    testLp U' (S.test h f) = S.lift ℂ (testLp U f) := by
  apply Lp.ext
  filter_upwards [coeFn_testLp (S.test h f), S.coeFn_lift (testLp U f),
    S.quasi.ae (coeFn_testLp f)] with x h1 h2 h3
  rw [h1, h2, h3, test_apply]

/-- The gradient of a scaled test function. -/
theorem gradientLp_test (h : S.act ⁻¹' (U : Set Point) ⊆ U') (f : 𝓓(U, ℂ)) :
    gradientLp U' (S.test h f) = (S.rate : ℂ) • S.lift Jet (gradientLp U f) := by
  apply Lp.ext
  filter_upwards [coeFn_gradientLp (S.test h f), S.coeFn_lift (gradientLp U f),
    S.quasi.ae (coeFn_gradientLp f), Lp.coeFn_smul (S.rate : ℂ) (S.lift Jet (gradientLp U f))]
    with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2, h3]
  have hs : HasFDerivAt S.act (S.rate • ContinuousLinearMap.id ℝ Point) x :=
    ((hasFDerivAt_id x).const_smul S.rate).add_const _
  have hd : HasFDerivAt (S.test h f) ((S.amp : ℂ) •
      (fderiv ℝ f (S.act x)).comp (S.rate • ContinuousLinearMap.id ℝ Point)) x :=
    (((f.contDiff.differentiable (by simp) (S.act x)).hasFDerivAt).comp x hs).const_smul
      (S.amp : ℂ)
  rw [hd.fderiv]
  ext i
  change (S.amp : ℂ) • (fderiv ℝ f (S.act x)) (S.rate • frame i) =
    (S.rate : ℂ) • ((S.amp : ℂ) • (fderiv ℝ f (S.act x)) (frame i))
  rw [map_smul, Complex.real_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Scalings move the form domain. -/
theorem inForm {w : Ambient ℂ} {G : Ambient Jet} (hw : InForm U w G)
    (h : S.act ⁻¹' (U : Set Point) ⊆ U') :
    InForm U' (S.lift ℂ w) ((S.rate : ℂ) • S.lift Jet G) := by
  have hc : Continuous fun p : Ambient ℂ × Ambient Jet =>
      (S.lift ℂ p.1, (S.rate : ℂ) • S.lift Jet p.2) :=
    ((S.lift ℂ).continuous.comp continuous_fst).prodMk
      (((S.lift Jet).continuous.comp continuous_snd).const_smul (S.rate : ℂ))
  refine map_mem_closure (f := fun p : Ambient ℂ × Ambient Jet =>
    (S.lift ℂ p.1, (S.rate : ℂ) • S.lift Jet p.2)) hc hw ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨S.test h f, by simp only [S.testLp_test h f, S.gradientLp_test h f]⟩

end Scaling

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
