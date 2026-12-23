import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Functions which are holomorphic in each of two variables

A continuous function of two complex variables which is holomorphic in each variable is analytic,
and so is its difference quotient in the first variable.  Both follow from the integral formula on
a product of two circles, because the kernel is an analytic function with values in the
commutative Banach algebra of continuous functions on the product.
-/

noncomputable section

open Metric Set MeasureTheory
open scoped Real

namespace HearingTetrahedra.LowContactFormula

/-- The parameters of the two circles. -/
private abbrev Torus : Type := Icc (0 : ℝ) (2 * π) × Icc (0 : ℝ) (2 * π)

/-- The length of the parameter interval is nonnegative. -/
private theorem two_pi_nonneg : (0 : ℝ) ≤ 2 * π := Real.two_pi_pos.le

/-- The projection of the line onto the parameter interval of a circle. -/
private def circleParam (s : ℝ) : Icc (0 : ℝ) (2 * π) := projIcc 0 (2 * π) two_pi_nonneg s

/-- The projection onto the parameter interval is continuous. -/
private theorem continuous_circleParam : Continuous circleParam :=
  continuous_projIcc (h := two_pi_nonneg)

/-- The projection fixes the points of the parameter interval. -/
private theorem circleParam_coe {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (2 * π)) :
    ((circleParam s : Icc (0 : ℝ) (2 * π)) : ℝ) = s := by
  rw [circleParam, projIcc_of_mem _ hs]

/-- A continuous function on the torus is a continuous function of two real parameters. -/
private theorem continuous_slice (g : C(Torus, ℂ)) :
    Continuous fun p : ℝ × ℝ => g (circleParam p.1, circleParam p.2) :=
  g.continuous.comp ((continuous_circleParam.comp continuous_fst).prodMk
    (continuous_circleParam.comp continuous_snd))

/-- The integral over the second circle depends continuously on the first parameter. -/
private theorem continuous_inner_integral (g : C(Torus, ℂ)) :
    Continuous fun s : ℝ => ∫ t in (0 : ℝ)..2 * π, g (circleParam s, circleParam t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (continuous_slice g) _ _

/-- The double integral as a continuous linear functional. -/
private def torusFunctional : C(Torus, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ s in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π,
        g (circleParam s, circleParam t)
      map_add' := fun g h => by
        have h1 (g : C(Torus, ℂ)) (s : ℝ) : IntervalIntegrable
            (fun t : ℝ => g (circleParam s, circleParam t)) volume 0 (2 * π) :=
          ((continuous_slice g).comp (Continuous.prodMk_right s)).intervalIntegrable _ _
        simp only [ContinuousMap.add_apply]
        rw [← intervalIntegral.integral_add ((continuous_inner_integral g).intervalIntegrable _ _)
          ((continuous_inner_integral h).intervalIntegrable _ _)]
        exact intervalIntegral.integral_congr fun s _ =>
          intervalIntegral.integral_add (h1 g s) (h1 h s)
      map_smul' := fun c g => by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, intervalIntegral.integral_smul] }
    (2 * π * (2 * π)) fun g => by
      have h1 (s : ℝ) : ‖∫ t in (0 : ℝ)..2 * π, g (circleParam s, circleParam t)‖ ≤
          ‖g‖ * (2 * π) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
          (f := fun t => g (circleParam s, circleParam t)) (C := ‖g‖)
          fun t _ => g.norm_coe_le_norm _
        rwa [sub_zero, abs_of_nonneg two_pi_nonneg] at h
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
        (f := fun s => ∫ t in (0 : ℝ)..2 * π, g (circleParam s, circleParam t))
        (C := ‖g‖ * (2 * π)) fun s _ => h1 s
      rw [sub_zero, abs_of_nonneg two_pi_nonneg] at h
      refine h.trans (le_of_eq ?_)
      ring

/-- The value of the functional is the double integral. -/
private theorem torusFunctional_apply (g : C(Torus, ℂ)) : torusFunctional g =
    ∫ s in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π, g (circleParam s, circleParam t) := rfl

/-- The points of the first circle. -/
private def firstPoint (c : ℂ) (R : ℝ) : C(Torus, ℂ) :=
  ⟨fun p => circleMap c R p.1, (continuous_circleMap c R).comp
    (continuous_subtype_val.comp continuous_fst)⟩

/-- The points of the second circle. -/
private def secondPoint (c : ℂ) (R : ℝ) : C(Torus, ℂ) :=
  ⟨fun p => circleMap c R p.2, (continuous_circleMap c R).comp
    (continuous_subtype_val.comp continuous_snd)⟩

/-- An element without zeros is a unit, with the pointwise inverse. -/
private theorem inverse_apply (g : C(Torus, ℂ)) (h : ∀ p, g p ≠ 0) :
    IsUnit g ∧ ∀ p, Ring.inverse g p = (g p)⁻¹ := by
  let g' : C(Torus, ℂ) := ⟨fun p => (g p)⁻¹, g.continuous.inv₀ h⟩
  have h1 : g * g' = 1 := ContinuousMap.ext fun p => mul_inv_cancel₀ (h p)
  have h2 : g' * g = 1 := ContinuousMap.ext fun p => inv_mul_cancel₀ (h p)
  let u : C(Torus, ℂ)ˣ := ⟨g, g', h1, h2⟩
  have h3 : Ring.inverse (u : C(Torus, ℂ)) = g' := Ring.inverse_unit u
  exact ⟨⟨u, rfl⟩, fun p => congrArg (fun f : C(Torus, ℂ) => f p) h3⟩

/-- The inverse of `g - w` in the algebra of continuous functions is analytic in `w` away from the
values of `g`. -/
private theorem analyticAt_kernel (g : C(Torus, ℂ)) {z : ℂ} (h : ∀ p, g p ≠ z) :
    AnalyticAt ℂ (fun w : ℂ => Ring.inverse (g - w • (1 : C(Torus, ℂ)))) z := by
  obtain ⟨⟨u, hu⟩, -⟩ := inverse_apply (g - z • (1 : C(Torus, ℂ))) fun p => by
    change g p - z * 1 ≠ 0
    rw [mul_one]
    exact sub_ne_zero.mpr (h p)
  have h1 : AnalyticAt ℂ (fun w : ℂ => g - w • (1 : C(Torus, ℂ))) z :=
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  refine AnalyticAt.fun_comp (g := Ring.inverse) ?_ h1
  rw [← hu]
  exact analyticAt_inverse u

/-- The inverse in the algebra of continuous functions is computed pointwise. -/
private theorem kernel_apply (g : C(Torus, ℂ)) {z : ℂ} (h : ∀ p, g p ≠ z) (p : Torus) :
    Ring.inverse (g - z • (1 : C(Torus, ℂ))) p = (g p - z)⁻¹ := by
  rw [(inverse_apply (g - z • (1 : C(Torus, ℂ))) fun p => by
    change g p - z * 1 ≠ 0
    rw [mul_one]
    exact sub_ne_zero.mpr (h p)).2 p]
  change (g p - z * 1)⁻¹ = _
  rw [mul_one]

/-- A point of the open disc does not lie on its boundary circle. -/
private theorem circle_ne {c z : ℂ} {R : ℝ} (hR : 0 < R) (hz : z ∈ ball c R) (θ : ℝ) :
    circleMap c R θ ≠ z := fun h => by
  have h1 := circleMap_mem_sphere c hR.le θ
  rw [h, mem_sphere] at h1
  rw [mem_ball] at hz
  exact hz.ne h1

/-- **The integral formula on two circles**, for a function which is holomorphic in each
variable. -/
private theorem torus_formula {f : ℂ × ℂ → ℂ} {c : ℂ × ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall c.1 R ×ˢ closedBall c.2 R))
    (h₁ : ∀ z₂ ∈ closedBall c.2 R, DifferentiableOn ℂ (fun z₁ => f (z₁, z₂)) (ball c.1 R))
    (h₂ : ∀ z₁ ∈ closedBall c.1 R, DifferentiableOn ℂ (fun z₂ => f (z₁, z₂)) (ball c.2 R)) :
    ∃ h : C(Torus, ℂ), ∀ z₁ ∈ ball c.1 R, ∀ z₂ ∈ ball c.2 R,
      f (z₁, z₂) = torusFunctional (h * Ring.inverse (firstPoint c.1 R - z₁ • 1) *
        Ring.inverse (secondPoint c.2 R - z₂ • 1)) := by
  have hmem₁ (θ : ℝ) := circleMap_mem_closedBall c.1 hR.le θ
  have hmem₂ (θ : ℝ) := circleMap_mem_closedBall c.2 hR.le θ
  let k : ℂ := (2 * π * Complex.I)⁻¹
  let h : C(Torus, ℂ) := ⟨fun p => k * k * (deriv (circleMap c.1 R) p.1 *
      deriv (circleMap c.2 R) p.2 * f (circleMap c.1 R p.1, circleMap c.2 R p.2)), by
    simp only [deriv_circleMap]
    refine continuous_const.mul ((((continuous_circleMap 0 R).comp
      (continuous_subtype_val.comp continuous_fst)).mul continuous_const).mul
        (((continuous_circleMap 0 R).comp (continuous_subtype_val.comp continuous_snd)).mul
          continuous_const) |>.mul ?_)
    exact hf.comp_continuous (((continuous_circleMap c.1 R).comp
      (continuous_subtype_val.comp continuous_fst)).prodMk ((continuous_circleMap c.2 R).comp
        (continuous_subtype_val.comp continuous_snd))) fun p => ⟨hmem₁ _, hmem₂ _⟩⟩
  refine ⟨h, fun z₁ hz₁ z₂ hz₂ => ?_⟩
  have hk : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have f₁ : f (z₁, z₂) = k * ∮ ζ in C(c.1, R), (ζ - z₁)⁻¹ • f (ζ, z₂) := by
    have h3 : ContinuousOn (fun ζ => f (ζ, z₂)) (closedBall c.1 R) :=
      hf.comp (by fun_prop) fun ζ hζ => ⟨hζ, ball_subset_closedBall hz₂⟩
    have h4 : DiffContOnCl ℂ (fun ζ => f (ζ, z₂)) (ball c.1 R) :=
      ⟨h₁ z₂ (ball_subset_closedBall hz₂), by rwa [closure_ball _ hR.ne']⟩
    rw [h4.circleIntegral_sub_inv_smul hz₁, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  have f₂ (ζ : ℂ) (hζ : ζ ∈ closedBall c.1 R) :
      f (ζ, z₂) = k * ∮ η in C(c.2, R), (η - z₂)⁻¹ • f (ζ, η) := by
    have h3 : ContinuousOn (fun η => f (ζ, η)) (closedBall c.2 R) :=
      hf.comp (by fun_prop) fun η hη => ⟨hζ, hη⟩
    have h4 : DiffContOnCl ℂ (fun η => f (ζ, η)) (ball c.2 R) :=
      ⟨h₂ ζ hζ, by rwa [closure_ball _ hR.ne']⟩
    rw [h4.circleIntegral_sub_inv_smul hz₂, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  have hI {s : ℝ} (hs : s ∈ uIcc 0 (2 * π)) : s ∈ Icc (0 : ℝ) (2 * π) := by
    rwa [uIcc_of_le two_pi_nonneg] at hs
  rw [f₁, torusFunctional_apply, circleIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [f₂ _ (hmem₁ s), circleIntegral, ← intervalIntegral.integral_const_mul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply,
    kernel_apply _ (fun p => circle_ne hR hz₁ _), kernel_apply _ (fun p => circle_ne hR hz₂ _)]
  change _ = k * k * (deriv (circleMap c.1 R) (circleParam s : ℝ) *
      deriv (circleMap c.2 R) (circleParam t : ℝ) *
        f (circleMap c.1 R (circleParam s : ℝ), circleMap c.2 R (circleParam t : ℝ))) *
      (circleMap c.1 R (circleParam s : ℝ) - z₁)⁻¹ * (circleMap c.2 R (circleParam t : ℝ) - z₂)⁻¹
  rw [circleParam_coe (hI hs), circleParam_coe (hI ht), smul_eq_mul, smul_eq_mul]
  ring

/-- **Analyticity in two variables**, with the analytic difference quotient in the first
variable. -/
theorem analyticAt_of_separate {f : ℂ × ℂ → ℂ} {c : ℂ × ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall c.1 R ×ˢ closedBall c.2 R))
    (h₁ : ∀ z₂ ∈ closedBall c.2 R, DifferentiableOn ℂ (fun z₁ => f (z₁, z₂)) (ball c.1 R))
    (h₂ : ∀ z₁ ∈ closedBall c.1 R, DifferentiableOn ℂ (fun z₂ => f (z₁, z₂)) (ball c.2 R)) :
    AnalyticAt ℂ f c ∧ ∃ q : ℂ × ℂ → ℂ, AnalyticAt ℂ q c ∧
      ∀ z₁ ∈ ball c.1 R, ∀ z₂ ∈ ball c.2 R,
        f (z₁, z₂) = f (c.1, z₂) + (z₁ - c.1) * q (z₁, z₂) := by
  obtain ⟨h, hh⟩ := torus_formula hR hf h₁ h₂
  have n₁ (z : ℂ) (hz : z ∈ ball c.1 R) (p : Torus) : firstPoint c.1 R p ≠ z := circle_ne hR hz _
  have n₂ (z : ℂ) (hz : z ∈ ball c.2 R) (p : Torus) : secondPoint c.2 R p ≠ z := circle_ne hR hz _
  have k₁ : AnalyticAt ℂ (fun z : ℂ × ℂ => Ring.inverse (firstPoint c.1 R -
      z.1 • (1 : C(Torus, ℂ)))) c :=
    (analyticAt_kernel _ (n₁ c.1 (mem_ball_self hR))).fun_comp analyticAt_fst
  have k₂ : AnalyticAt ℂ (fun z : ℂ × ℂ => Ring.inverse (secondPoint c.2 R -
      z.2 • (1 : C(Torus, ℂ)))) c :=
    (analyticAt_kernel _ (n₂ c.2 (mem_ball_self hR))).fun_comp analyticAt_snd
  constructor
  · have h3 : AnalyticAt ℂ (fun z : ℂ × ℂ => torusFunctional (h *
        Ring.inverse (firstPoint c.1 R - z.1 • 1) * Ring.inverse (secondPoint c.2 R - z.2 • 1))) c
            :=
      (torusFunctional.analyticAt _).fun_comp ((analyticAt_const.mul k₁).mul k₂)
    refine h3.congr ?_
    filter_upwards [prod_mem_nhds (ball_mem_nhds c.1 hR) (ball_mem_nhds c.2 hR)] with z hz
    exact (hh z.1 hz.1 z.2 hz.2).symm
  · refine ⟨fun z => torusFunctional (h * Ring.inverse (firstPoint c.1 R - c.1 • 1) *
      Ring.inverse (firstPoint c.1 R - z.1 • 1) * Ring.inverse (secondPoint c.2 R - z.2 • 1)),
      (torusFunctional.analyticAt _).fun_comp ((analyticAt_const.mul k₁).mul k₂),
      fun z₁ hz₁ z₂ hz₂ => ?_⟩
    have h5 : h * Ring.inverse (firstPoint c.1 R - z₁ • 1) *
          Ring.inverse (secondPoint c.2 R - z₂ • 1) =
        h * Ring.inverse (firstPoint c.1 R - c.1 • 1) *
            Ring.inverse (secondPoint c.2 R - z₂ • 1) +
          (z₁ - c.1) • (h * Ring.inverse (firstPoint c.1 R - c.1 • 1) *
            Ring.inverse (firstPoint c.1 R - z₁ • 1) *
              Ring.inverse (secondPoint c.2 R - z₂ • 1)) := by
      ext p
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
        smul_eq_mul, kernel_apply _ (n₁ z₁ hz₁), kernel_apply _ (n₁ c.1 (mem_ball_self hR)),
        kernel_apply _ (n₂ z₂ hz₂)]
      have d₁ := sub_ne_zero.mpr (n₁ z₁ hz₁ p)
      have d₂ := sub_ne_zero.mpr (n₁ c.1 (mem_ball_self hR) p)
      field_simp
      ring
    rw [hh z₁ hz₁ z₂ hz₂, hh c.1 (mem_ball_self hR) z₂ hz₂]
    change _ = _ + (z₁ - c.1) * torusFunctional (h * Ring.inverse (firstPoint c.1 R - c.1 • 1) *
      Ring.inverse (firstPoint c.1 R - z₁ • 1) * Ring.inverse (secondPoint c.2 R - z₂ • 1))
    rw [h5, map_add, map_smul, smul_eq_mul]

end HearingTetrahedra.LowContactFormula
