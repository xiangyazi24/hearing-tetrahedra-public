import HearingTetrahedra.GermFormula.BlockRegularMoment
import Mathlib.MeasureTheory.Group.Integral

/-! # A translated Gaussian reads the normalization constant

The mean radius is R. After the exact shift s=R+u, the phase is
minus u² on the entire line; the clipping u>-R is retained until
dominated convergence. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Set Real Filter MeasureTheory
open scoped Topology

def translatedAngularTest (m R u:ℝ) : ℝ :=
  if 0<R+u then
    sqrt 2 * exp (-u^2) * ((R+u)/R)^(m+1/2) * angularScaled m (2*R*(R+u)) else 0

private theorem moment_weight {R s:ℝ} (hR:0<R) (hs:0<s) (m:ℝ) :
    sqrt 2*(s/R)^(m+1/2)*sqrt (2*R*s) = 2*s^(m+1)/R^m := by
  rw [Real.div_rpow hs.le hR.le, rpow_add hs,rpow_add hR,rpow_add hs m 1,rpow_one,
    ← sqrt_eq_rpow,← sqrt_eq_rpow,Real.sqrt_mul (mul_nonneg (by positivity) hR.le),
    Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  field_simp [(rpow_pos_of_pos hR m).ne',(sqrt_pos.mpr hR).ne']
  ring_nf; simp [sq_sqrt hs.le,sq_sqrt (show (0:ℝ)≤2 by norm_num)]; ring

theorem normalizedMoment_eq_translated (m:ℝ) {R:ℝ} (hR:0<R) :
    normalizedMoment m R (angularCoefficient m) = ∫ u:ℝ,translatedAngularTest m R u := by
  classical
  let F:=fun s:ℝ=>(2*exp (-R^2)/R^m)*(s^(m+1)*exp (-s^2)*angularCoefficient m (2*R*s))
  unfold normalizedMoment
  rw [← integral_const_mul,← integral_indicator measurableSet_Ioi]
  change (∫ s:ℝ,(Ioi 0).indicator F s) = _
  rw [← integral_add_left_eq_self R (f:=(Ioi 0).indicator F)]
  apply integral_congr_ae; refine ae_of_all _ (fun u => ?_)
  dsimp only
  by_cases hs : 0<R+u
  · rw [Set.indicator_of_mem (show R+u ∈ Ioi (0:ℝ) from hs),translatedAngularTest,if_pos hs]
    unfold F angularScaled
    have hW:=moment_weight hR hs m
    have e : exp (-u^2)*exp (-(2*R*(R+u))) = exp (-R^2)*exp (-(R+u)^2) := by
      rw [← exp_add,← exp_add];congr 1;ring
    calc _ = (2*(R+u)^(m+1)/R^m) * (exp (-R^2)*exp (-(R+u)^2)) *
                  angularCoefficient m (2*R*(R+u)) := by ring
         _ = _ := by rw [← hW,← e];ring
  · simp [translatedAngularTest,hs]

private theorem translated_envelope {m R:ℝ} (hm:1 < m) (hR:1≤R) (u:ℝ) {B:ℝ} (hB:0≤B)
    (hTheta:∀ z:ℝ, 0<z → |angularScaled m z|≤B) :
    ‖translatedAngularTest m R u‖ ≤
      (sqrt 2*B*exp ((m+1/2)^2/2))*exp (-(1/2:ℝ)*u^2) := by
  have hR' : 0<R := by linarith
  have hp : 0 ≤ m+1/2 := by linarith
  unfold translatedAngularTest
  split_ifs with hs
  · have hb : (R+u)/R ≤ exp |u| := by
      apply (div_le_iff₀ hR').mpr
      have hu := le_abs_self u
      have he := add_one_le_exp |u|
      nlinarith [mul_nonneg (sub_nonneg.mpr hR) (abs_nonneg u),
        mul_nonneg hR'.le (sub_nonneg.mpr he)]
    have hp1 := rpow_le_rpow (div_nonneg hs.le hR'.le) hb hp
    rw [← Real.exp_mul] at hp1
    have h2 : -u^2 + |u| *(m+1/2) ≤ (m+1/2)^2/2 - (1/2:ℝ)*u^2 := by
      nlinarith [sq_nonneg (|u|-(m+1/2)),sq_abs u]
    have hprod : exp (-u^2)*((R+u)/R)^(m+1/2) ≤
        exp ((m+1/2)^2/2)*exp (-(1/2:ℝ)*u^2) :=
      (mul_le_mul_of_nonneg_left hp1 (exp_pos _).le).trans
        (by rw [← exp_add,← exp_add];exact exp_le_exp.mpr (by linarith))
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_pos (exp_pos _),
      abs_of_nonneg (rpow_nonneg (div_nonneg hs.le hR'.le) _)]
    have H:=mul_le_mul (mul_le_mul_of_nonneg_left hprod (sqrt_nonneg 2))
      (hTheta (2*R*(R+u)) (mul_pos (by positivity) hs)) (abs_nonneg _) (by positivity)
    exact le_trans (le_of_eq (by ring)) (H.trans (le_of_eq (by ring)))
  · simp; positivity

theorem angularCoefficient_moment_limit {m:ℝ} (hm:1 < m) :
    Tendsto (fun R:ℝ=>normalizedMoment m R (angularCoefficient m)) atTop (𝓝 π) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨B,hB,hTheta⟩:=angularScaled_bound hm0
  let g:=fun u:ℝ=>sqrt 2*exp (-u^2)*(sqrt (2*π)/2)
  have hconst : (∫ u:ℝ,g u)=π := by
    simp only [g,integral_mul_const,integral_const_mul]
    have he : (∫ u:ℝ,exp (-u^2))=sqrt π := by simpa using integral_gaussian (1:ℝ)
    rw [he,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    calc _ = (sqrt 2)^2*(sqrt π)^2/2 := by ring
         _ = _ := by rw [sq_sqrt (by norm_num : (0:ℝ)≤2),sq_sqrt pi_pos.le];ring
  have hT : Tendsto (fun R:ℝ => ∫ u:ℝ,translatedAngularTest m R u) atTop (𝓝 (∫ u:ℝ,g u)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u:ℝ=>(sqrt 2*B*exp ((m+1/2)^2/2))*exp (-(1/2:ℝ)*u^2))
    · exact .of_forall (fun R=>(show Measurable (translatedAngularTest m R) by
        unfold translatedAngularTest
        apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
        exact (by fun_prop : Measurable (fun u:ℝ=>sqrt 2*exp (-u^2)*((R+u)/R)^(m+1/2))).mul
          ((angularScaled_measurable m).comp (by fun_prop))).aestronglyMeasurable)
    · filter_upwards [Ici_mem_atTop (1:ℝ)] with R hR
      exact ae_of_all _ (fun u=>translated_envelope hm hR u hB hTheta)
    · exact (integrable_exp_neg_mul_sq (b:=(1/2:ℝ)) (by norm_num)).const_mul _
    · refine ae_of_all _ (fun u=>?_ )
      have hR : Tendsto (fun R:ℝ=>R+u) atTop atTop := tendsto_atTop_add_const_right _ u tendsto_id
      have hz : Tendsto (fun R:ℝ=>2*R*(R+u)) atTop atTop :=
        (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_mul_atTop₀ hR
      have hrat : Tendsto (fun R:ℝ=>(R+u)/R) atTop (𝓝 1) := by
        have hu : Tendsto (fun R:ℝ=>u/R) atTop (𝓝 0) :=
          Tendsto.div_atTop (tendsto_const_nhds (x:=u)) tendsto_id
        have ht' : Tendsto (fun R:ℝ=>1+u/R) atTop (𝓝 1) := by
          simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add hu
        apply ht'.congr';filter_upwards [Ioi_mem_atTop (0:ℝ)] with R hR
        rw [add_div,div_self (ne_of_gt (mem_Ioi.mp hR))]
      have hp := ((Real.continuousAt_rpow_const _ _ (Or.inl (one_ne_zero : (1:ℝ)≠0))).tendsto.comp hrat :
        Tendsto (fun R:ℝ=>((R+u)/R)^(m+1/2)) atTop (𝓝 ((1:ℝ)^(m+1/2))))
      rw [one_rpow] at hp
      have h := (hp.const_mul (sqrt 2*exp (-u^2))).mul ((angularScaled_atTop hm0).comp hz)
      simp only [mul_one] at h
      apply h.congr'
      filter_upwards [hR.eventually (Ioi_mem_atTop 0)] with R hRu
      simp [translatedAngularTest,hRu]
  rw [hconst] at hT
  apply hT.congr';filter_upwards [Ioi_mem_atTop (0:ℝ)] with R hR
  exact (normalizedMoment_eq_translated m hR).symm

end HearingTetrahedra.GermFormula.BlockAmplitude
