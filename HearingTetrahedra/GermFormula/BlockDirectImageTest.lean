import HearingTetrahedra.GermFormula.BlockAngularFoldTest

/-! # Compact direct-image term in the angular sine test

Only the three cells that can meet the compact direct image support
are used. This proof therefore does not employ a distributional
periodization identity.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory

/-- Fold the three-cell direct image through the compact base function.
The base function is even, as required by the direct cosine image. -/
theorem threeCell_sine_test {th p : ℝ} (ht : π<2*th) (hp : 0≤p) (hp' : p≤th)
    {f : ℝ → ℝ} (he : ∀ v, f (-v)=f v)
    (hf : Integrable f) (hs : Function.support f ⊆ Ioc (-π) π)
    (k : ℕ)
    (h₁ : IntervalIntegrable (fun q => threeCell th f (p-q)*sin ((k*π/th)*q)) volume 0 th)
    (h₂ : IntervalIntegrable (fun q => threeCell th f (p+q)*sin ((k*π/th)*q)) volume 0 th) :
    (∫ q in 0..th, (threeCell th f (p-q)-threeCell th f (p+q))*sin ((k*π/th)*q)) =
      2*sin ((k*π/th)*p)*(∫ v in 0..π, f v*cos ((k*π/th)*v)) := by
  let m : ℝ := k*π/th
  let g := fun v : ℝ => sin (m*(p-v))
  let F := fun v : ℝ => threeCell th f v*g v
  have hth : 0<th := by linarith [pi_pos]
  have hg : Function.Periodic g (2*th) := translated_wedge_sine_periodic hth p k
  have hfg : Integrable (fun v => f v*g v) := by
    apply hf.norm.mono' (hf.aestronglyMeasurable.mul (by unfold g; fun_prop))
    filter_upwards with v
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (g v)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  have hs' : Function.support (fun v => f v*g v) ⊆ Ioc (-π) π := by
    intro v hv
    apply hs
    intro h
    apply hv
    simp [h]
  have e₁ := intervalIntegral.integral_comp_sub_left (a:=0) (b:=th) F p
  have e₂ := intervalIntegral.integral_comp_add_left (a:=0) (b:=th) F p
  have e₁' : (∫ q in 0..th, threeCell th f (p-q)*sin (m*q)) =
      ∫ v in p-th..p, F v := by simpa [F,g] using e₁
  have e₂' : (∫ q in 0..th, threeCell th f (p+q)*sin (m*q)) =
      -(∫ v in p..p+th, F v) := by
    have ex : (fun q => F (p+q)) = fun q => -(threeCell th f (p+q)*sin (m*q)) := by
      funext q
      dsimp [F,g]
      rw [show p-(p+q)=-q by ring,show m*(-q)=-(m*q) by ring,sin_neg]
      ring
    change (∫ q in 0..th, F (p+q)) = _ at e₂
    rw [ex,intervalIntegral.integral_neg] at e₂
    simpa [add_comm th p] using congrArg Neg.neg e₂
  have hL : IntervalIntegrable F volume (p-th) p := by
    have h := h₁.comp_sub_left p
    simpa [F,g,m,sub_sub_cancel] using h.symm
  have hR : IntervalIntegrable F volume p (p+th) := by
    have h := (h₂.comp_sub_right p).neg
    rw [zero_add,add_comm th p] at h
    have h' : IntervalIntegrable (fun v : ℝ => -(threeCell th f (p+(v-p))*sin (m*(v-p))))
        volume p (p+th) := h
    have eq : (fun v : ℝ => -(threeCell th f (p+(v-p))*sin (m*(v-p)))) = F := by
      funext v
      dsimp [F,g]
      rw [show p+(v-p)=v by ring,show m*(p-v)=-(m*(v-p)) by ring,sin_neg]
      ring
    rw [eq] at h'
    exact h'
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub h₁ h₂,e₁',e₂',sub_neg_eq_add,
    intervalIntegral.integral_add_adjacent_intervals hL hR]
  change (∫ v in p-th..p+th, threeCell th f v*g v)=_
  rw [threeCell_integral th p ht hp hp' hg hfg hs']
  have hC : Integrable (fun v => f v*cos (m*v)) := by
    apply hf.norm.mono' (hf.aestronglyMeasurable.mul (by fun_prop))
    filter_upwards with v
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (cos (m*v))]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  have hS : Integrable (fun v => f v*sin (m*v)) := by
    apply hf.norm.mono' (hf.aestronglyMeasurable.mul (by fun_prop))
    filter_upwards with v
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (sin (m*v))]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  have eq : (fun v => f v*g v) = fun v =>
      sin (m*p)*(f v*cos (m*v))-cos (m*p)*(f v*sin (m*v)) := by
    funext v
    unfold g
    rw [mul_sub,sin_sub]
    ring
  rw [eq,intervalIntegral.integral_sub (hC.intervalIntegrable.const_mul _)
      (hS.intervalIntegrable.const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,even_angular_sine_zero he m π
        (fun a b => hS.intervalIntegrable),mul_zero,sub_zero]
  have hEven : (∫ v in -π..0, f v*cos (m*v)) =
      ∫ v in 0..π, f v*cos (m*v) := by
    have H := intervalIntegral.integral_comp_neg (a:=0) (b:=π)
      (fun v => f v*cos (m*v))
    simpa [he,show ∀ x:ℝ, m*(-x)=-(m*x) by intro; ring] using H.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (a:= -π) (b:=0)) (hC.intervalIntegrable (a:=0) (b:=π)),hEven]
  ring

end HearingTetrahedra.GermFormula.BlockAmplitude
