import HearingTetrahedra.GermFormula.BlockAngularScale
import HearingTetrahedra.GermFormula.BlockBesselMonomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Exact Gaussian moment of the positive regular radial coefficient

This avoids a second (independent) large-argument asymptotic for the
Gamma series. Its normalized moment equals one at every positive scale. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory
open scoped Topology

/-- The same positive radial test is applied to both candidate functions. -/
def normalizedMoment (m R : ℝ) (f : ℝ → ℝ) :=
  (2*exp (-R^2)/R^m) * ∫ s in Ioi (0:ℝ), s^(m+1)*exp (-s^2)*f (2*R*s)

theorem normalizedMoment_const (m R c:ℝ) (f : ℝ → ℝ) :
    normalizedMoment m R (fun z=>c*f z) = c*normalizedMoment m R f := by
  unfold normalizedMoment
  simp_rw [show ∀s:ℝ,s^(m+1)*exp (-s^2)*(c*f (2*R*s)) =
    c*(s^(m+1)*exp (-s^2)*f (2*R*s)) by intro s;ring,integral_const_mul]
  ring

theorem normalizedMoment_congr (m:ℝ) {R:ℝ} (hR:0<R) {f g : ℝ → ℝ}
    (h:∀ z:ℝ, 0<z → f z=g z) :
    normalizedMoment m R f=normalizedMoment m R g := by
  unfold normalizedMoment
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [h _ (mul_pos (by positivity) hs)]

private theorem scalar_series_gaussian {m R s:ℝ} (hR : 0<R) (hs:0<s) :
    2*s^(m+1)*exp (-s^2)*regularCoefficient m (2*R*s) =
    2*s * (R^m * ∑' j:ℕ, radialLaplaceTerm m (R^2) 1 j (s^2)) := by
  have e : 2*R*s/2=R*s := by ring
  rw [regularCoefficient,e,Real.mul_rpow hR.le hs.le]
  have hA : s^(m+1)=s^m*s := by rw [rpow_add hs,rpow_one]
  have hB : ∀ j:ℕ, (s^2)^(m+(j:ℝ))=(s^m)^2*(s^2)^j := by
    intro j
    rw [rpow_add (sq_pos_of_pos hs),rpow_natCast]
    congr 1
    calc (s^2)^m = (s^(2:ℝ))^m := by rw [rpow_two]
         _ = s^((2:ℝ)*m) := (rpow_mul hs.le _ _).symm
         _ = (s^m)^2 := by rw [mul_comm,rpow_mul hs.le,rpow_two]
  simp_rw [radialLaplaceTerm,hB,one_mul]
  rw [show (∑' j:ℕ, (R^2)^j / ((j.factorial:ℝ)*Gamma (m+(j:ℝ)+1)) *
        ((s^m)^2*(s^2)^j * exp (-s^2))) =
      ((s^m)^2*exp (-s^2)) * ∑' j:ℕ, ((R*s)^2)^j/((j.factorial:ℝ)*radialWeight m j) by
        rw [← tsum_mul_left]
        apply tsum_congr; intro j
        simp only [mul_pow,radialWeight]
        ring]
  rw [hA]
  ring

/-- Exact moment at finite scale, obtained by x=s² and the positive Bessel--Gamma Laplace transform. -/
theorem regularCoefficient_moment {m R:ℝ} (hm : -1 < m) (hR:0<R) :
    normalizedMoment m R (regularCoefficient m)=1 := by
  let G:=fun x:ℝ=>R^m*∑' j:ℕ,radialLaplaceTerm m (R^2) 1 j x
  have hsub := integral_comp_rpow_Ioi G (p:=(2:ℝ)) two_ne_zero
  have he : 2*(∫ s in Ioi (0:ℝ),s^(m+1)*exp (-s^2)*regularCoefficient m (2*R*s)) =
      ∫ x in Ioi (0:ℝ),G x := by
    rw [← integral_const_mul,← hsub]
    apply setIntegral_congr_fun measurableSet_Ioi;intro s hs
    simp only [abs_of_pos (by norm_num : (0:ℝ)<2),
      show (2:ℝ)-1=1 by norm_num,rpow_one,rpow_two,smul_eq_mul,G]
    convert scalar_series_gaussian (m:=m) hR hs using 1; ring
  have hG : (∫ x in Ioi (0:ℝ),G x) = R^m*exp (R^2) := by
    unfold G
    rw [integral_const_mul,radialBesselLaplace hm (sq_nonneg R) one_pos]
    simp
  unfold normalizedMoment
  rw [show (2*exp (-R^2)/R^m) * (∫ s in Ioi (0:ℝ),_) =
    (exp (-R^2)/R^m)*(2*(∫ s in Ioi (0:ℝ),s^(m+1)*exp (-s^2)*regularCoefficient m (2*R*s))) by ring,
    he,hG,exp_neg]
  field_simp [(rpow_pos_of_pos hR m).ne',(exp_pos (R^2)).ne']

end HearingTetrahedra.GermFormula.BlockAmplitude
