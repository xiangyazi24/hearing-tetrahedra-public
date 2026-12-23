import HearingTetrahedra.Wave.WedgeFrontKernel.TimeDirections
import HearingTetrahedra.Wave.WedgeFrontPole.OrderSum
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Integrals over directions as sums over the angular orders

The integral of a smooth function over the directions, for a fixed angle of the broken line, is
a smooth function of the angle. Its terms in the sum over the angular orders are oscillatory
integrals over broken lines and directions.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology Convolution
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The integral over the directions for a fixed angle of the broken line. -/
def fiberIntegral (G : Direction → ℂ) (v : ℝ) : ℂ := ∫ w : ℝ × ℝ, G (v, w)

/-- The integral over the directions is smooth in the angle and has compact support. -/
theorem contDiff_fiberIntegral {G : Direction → ℂ} (hG : ContDiff ℝ ∞ G)
    (hc : HasCompactSupport G) :
    ContDiff ℝ ∞ (fiberIntegral G) ∧ HasCompactSupport (fiberIntegral G) := by
  constructor
  · let g : ℝ → ℝ × ℝ → ℂ := fun v w => G (v, -w)
    let k : Set (ℝ × ℝ) := (fun q : Direction => -q.2) '' tsupport G
    have hm : Continuous fun q : Direction => -q.2 := by fun_prop
    have hk : IsCompact k := hc.isCompact.image hm
    have hgs : ∀ p, ∀ x, p ∈ (univ : Set ℝ) → x ∉ k → g p x = 0 := fun p x _ hx =>
      image_eq_zero_of_notMem_tsupport (f := G) fun h => hx ⟨(p, -x), h, neg_neg x⟩
    have hf : LocallyIntegrable (fun _ : ℝ × ℝ => (1 : ℝ)) volume := locallyIntegrable_const 1
    have hu : ContDiff ℝ ∞ ↿g := by
      have h1 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => (z.1, -z.2) := by fun_prop
      exact hG.comp h1
    have h1 := contDiffOn_convolution_right_with_param (μ := volume) (n := ⊤)
      (ContinuousLinearMap.lsmul ℝ ℝ) isOpen_univ hk hgs hf hu.contDiffOn
    rw [univ_prod_univ, contDiffOn_univ] at h1
    have h2 : ContDiff ℝ ∞ fun v : ℝ => (v, ((0 : ℝ), (0 : ℝ))) := by fun_prop
    have h3 := h1.comp h2
    refine (congrArg (ContDiff ℝ ∞) (funext fun v => ?_)).mpr h3
    simp only [comp_apply, convolution_def, fiberIntegral, ContinuousLinearMap.lsmul_apply,
      one_smul, g]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have e : -(((0 : ℝ), (0 : ℝ)) - w) = w := by
      rw [← Prod.zero_eq_mk, zero_sub, neg_neg]
    beta_reduce
    rw [e]
  · refine HasCompactSupport.intro (hc.isCompact.image continuous_fst) fun v hv => ?_
    have h1 (w : ℝ × ℝ) : G (v, w) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hv ⟨_, h, rfl⟩
    simp only [fiberIntegral, h1, integral_zero]

/-- Integration over the angle against a weight. -/
theorem integral_mul_fiber {G : Direction → ℂ} {w : ℝ → ℂ}
    (hi : Integrable fun q : Direction => w q.1 * G q) :
    ∫ v, w v * fiberIntegral G v = ∫ q : Direction, w q.1 * G q := by
  have h1 : ∫ q : Direction, w q.1 * G q = ∫ v : ℝ, ∫ t : ℝ × ℝ, w v * G (v, t) :=
    integral_prod (fun q : Direction => w q.1 * G q) hi
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  exact (integral_const_mul _ _).symm

/-- The integral over the directions is linear. -/
theorem fiberIntegral_add {F G : Direction → ℂ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (hG : Continuous G) (hGc : HasCompactSupport G) (v : ℝ) :
    fiberIntegral (fun q => F q + G q) v = fiberIntegral F v + fiberIntegral G v := by
  have hs : Continuous fun w : ℝ × ℝ => (v, w) := by fun_prop
  exact integral_add
    ((hF.comp hs).integrable_of_hasCompactSupport (hasCompactSupport_slice hFc v))
    ((hG.comp hs).integrable_of_hasCompactSupport (hasCompactSupport_slice hGc v))

/-- The terms of the sum over the orders for an integral over the directions. -/
theorem orderTerm_fiber {G : Direction → ℂ} (hG : Continuous G) (hc : HasCompactSupport G)
    (ν s : ℝ) (j : ℕ) : orderTerm ν s (fiberIntegral G) j =
      phaseExp (((j : ℝ) + 1) * ν) (-Real.pi) / 2 *
        (wave (((j : ℝ) + 1) * ν) s * (∫ q, wave (((j : ℝ) + 1) * ν) (1 * q.1) * G q) +
          wave (((j : ℝ) + 1) * ν) (-s) *
            ∫ q, wave (((j : ℝ) + 1) * ν) (-1 * q.1) * G q) := by
  rw [orderTerm]
  generalize ((j : ℝ) + 1) * ν = μ
  have hw (σ : ℝ) : Integrable fun q : Direction => wave μ (σ * q.1) * G q := by
    have h3 : Continuous fun q : Direction => σ * q.1 := by fun_prop
    exact (((contDiff_wave _).continuous.comp h3).mul hG).integrable_of_hasCompactSupport
      hc.mul_left
  have h1 : Continuous fun q : Direction => (Real.cos (μ * (s + q.1)) : ℂ) := by fun_prop
  rw [integral_mul_fiber (w := fun v => (Real.cos (μ * (s + v)) : ℂ))
    ((h1.mul hG).integrable_of_hasCompactSupport hc.mul_left)]
  have h5 : ∫ q : Direction, (Real.cos (μ * (s + q.1)) : ℂ) * G q =
      1 / 2 * wave μ s * (∫ q, wave μ (1 * q.1) * G q) +
        1 / 2 * wave μ (-s) * ∫ q, wave μ (-1 * q.1) * G q := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hw 1).const_mul _) ((hw (-1)).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    rw [cos_eq_wave, one_mul, neg_one_mul]
    ring
  rw [h5]
  ring

/-- The integral over all angles. -/
theorem integral_fiber {G : Direction → ℂ} (hG : Continuous G) (hc : HasCompactSupport G) :
    ∫ v, fiberIntegral G v = ∫ q, G q :=
  (integral_prod G (hG.integrable_of_hasCompactSupport hc)).symm

end HearingTetrahedra.Wave.WedgeFrontPole
