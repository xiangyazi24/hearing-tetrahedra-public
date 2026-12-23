import HearingTetrahedra.CrossMoment.OUGaussianKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace HearingTetrahedra.CrossMoment.OUFreeIntegration
open OUGaussianKernel

private theorem normal_product (v : ℝ) (x : Plane) :
    normal v x = (2*Real.pi*v)⁻¹ *
      ∏ i, Real.exp (-((2*v)⁻¹)*(x i)^2) := by
  unfold normal OUGaussianKernel.sq
  rw [Fin.sum_univ_two,Fin.prod_univ_two,← Real.exp_add]
  have e : -((x 0)^2+(x 1)^2)/(2*v) =
      -((2*v)⁻¹)*(x 0)^2 + -((2*v)⁻¹)*(x 1)^2 := by rw [div_eq_mul_inv]; ring
  rw [e,div_eq_mul_inv,mul_comm]

theorem integral_normal {v : ℝ} (hv : 0 < v) : ∫ x : Plane, normal v x = 1 := by
  simp_rw [normal_product]
  rw [integral_const_mul,integral_fintype_prod_volume_eq_pow (ι := Fin 2) (f := fun t : ℝ => Real.exp (-((2*v)⁻¹)*t^2)),integral_gaussian]
  simp only [Fintype.card_fin,Real.sq_sqrt (by positivity : 0 ≤ Real.pi/(2*v)⁻¹)]
  field_simp [hv.ne',Real.pi_pos.ne']

theorem integral_normal_translate {v : ℝ} (hv : 0 < v) (m : Plane) :
    (∫ x : Plane, normal v (fun i ↦ x i-m i)) = 1 := by
  calc
    _ = ∫ x : Plane, normal v x := integral_sub_right_eq_self (normal v) m
    _ = 1 := integral_normal hv

theorem integral_midpoint {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (x z : Plane) :
    (∫ y : Plane, normal (middleVariance a b) (fun i ↦ y i - middleMean a b x z i)) = 1 :=
  integral_normal_translate (middleVariance_pos ha ha1 hb hb1) (middleMean a b x z)

theorem chapman {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (x z : Plane) : (∫ y : Plane, density a x y * density b y z) = density (a*b) x z := by
  simp_rw [midpoint_factorization ha ha1 hb hb1]
  rw [integral_const_mul,integral_midpoint ha ha1 hb hb1,mul_one]

theorem lintegral_chapman {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (x z : Plane) :
    (∫⁻ y : Plane, ENNReal.ofReal (density a x y) * ENNReal.ofReal (density b y z)) =
      ENNReal.ofReal (density (a*b) x z) := by
  have h := chapman ha ha1 hb hb1 x z
  have hab := product_contraction ha ha1 hb hb1
  have hi : Integrable (fun y : Plane ↦ density a x y * density b y z) :=
    Integrable.of_integral_ne_zero (h.trans_ne (density_pos hab.1 hab.2 x z).ne')
  have hn : ∀ y : Plane, 0 ≤ density a x y * density b y z :=
    fun y ↦ mul_nonneg (density_pos ha ha1 x y).le (density_pos hb hb1 y z).le
  calc
    _ = ∫⁻ y : Plane, ENNReal.ofReal (density a x y * density b y z) :=
      lintegral_congr (fun y ↦ (ENNReal.ofReal_mul (density_pos ha ha1 x y).le).symm)
    _ = ENNReal.ofReal (∫ y : Plane, density a x y * density b y z) :=
      (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)).symm
    _ = _ := congrArg ENNReal.ofReal h

end HearingTetrahedra.CrossMoment.OUFreeIntegration
