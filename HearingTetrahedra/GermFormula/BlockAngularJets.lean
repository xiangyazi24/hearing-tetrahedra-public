import HearingTetrahedra.GermFormula.BlockAngularNormalize
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Derivatives of both angular integrals on the open radial ray

For order above one, the first derivatives extend continuously to
zero from the right, even when the second derivatives need not do so.
Differentiation twice at any positive argument uses the extra radial
exponential; no uniform second derivative bound at zero is used. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Set Filter Real MeasureTheory
open scoped Topology

def circTerm (m : ℝ) (j : ℕ) (z v : ℝ) :=
  cos v^j * exp (z*cos v) * cos (m*v)
def hypTerm (m : ℝ) (j : ℕ) (z u : ℝ) :=
  (-cosh u)^j * exp (-(z*cosh u+m*u))
def circCoef (m : ℝ) (j : ℕ) (z : ℝ) :=
  ∫ v in Ioc (0:ℝ) π, circTerm m j z v
def hypCoef (m : ℝ) (j : ℕ) (z : ℝ) :=
  ∫ u in Ioi (0:ℝ), hypTerm m j z u
def angularJet (m : ℝ) (j : ℕ) (z : ℝ) := circCoef m j z-sin (π*m)*hypCoef m j z

theorem angularJet_zero (m z : ℝ) : angularJet m 0 z=angularCoefficient m z := by
  simp [angularJet,angularCoefficient,circCoef,hypCoef,circTerm,hypTerm,
    intervalIntegral.integral_of_le pi_pos.le]

theorem circTerm_deriv (m : ℝ) (j : ℕ) (z v : ℝ) :
    HasDerivAt (fun x:ℝ => circTerm m j x v) (circTerm m (j+1) z v) z := by
  have h := ((((hasDerivAt_id z).mul_const (cos v)).exp.const_mul (cos v^j)).mul_const (cos (m*v)))
  refine HasDerivAt.congr_deriv (f := fun x:ℝ => circTerm m j x v) h ?_
  simp only [circTerm,pow_succ,id_eq]
  ring

theorem hypTerm_deriv (m : ℝ) (j : ℕ) (z u : ℝ) :
    HasDerivAt (fun x:ℝ => hypTerm m j x u) (hypTerm m (j+1) z u) z := by
  have h := (((((hasDerivAt_id z).mul_const (cosh u)).add_const (m*u)).neg).exp).const_mul ((-cosh u)^j)
  refine HasDerivAt.congr_deriv (f := fun x:ℝ => hypTerm m j x u) h ?_
  simp only [hypTerm,pow_succ,id_eq,Pi.neg_apply]
  ring

theorem circTerm_uniform (m : ℝ) (j : ℕ) {lo x : ℝ} (hx : |x| ≤ lo) (v:ℝ) :
    ‖circTerm m j x v‖ ≤ exp lo := by
  have hc (a:ℝ) : |cos a|≤1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
  have hpow : |cos v|^j ≤ 1 := pow_le_one₀ (abs_nonneg _) (hc _)
  have he : x*cos v ≤ lo := calc
    _ ≤ |x*cos v| := le_abs_self _
    _ = |x| * |cos v| := abs_mul _ _
    _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)
    _ ≤ _ := by simpa
  dsimp [circTerm]
  simp only [abs_mul,abs_pow,abs_of_pos (exp_pos _)]
  simpa using mul_le_mul (mul_le_mul hpow (exp_le_exp.mpr he) (exp_pos _).le zero_le_one)
    (hc _) (abs_nonneg _) (by positivity)

theorem hypTerm_uniform (m : ℝ) (j : ℕ) {a z : ℝ} (ha : 0<a) (haz : a≤z) (u:ℝ) :
    ‖hypTerm m j z u‖ ≤ (j.factorial:ℝ)/a^j * exp ((-m)*u) := by
  have hc := (cosh_pos u).le
  have hfac : 0<(j.factorial:ℝ) := by positivity
  have e := (div_le_iff₀ hfac).mp (pow_div_factorial_le_exp _ (mul_nonneg ha.le hc) j)
  rw [mul_pow] at e
  have ep : exp (a*cosh u)≤exp (z*cosh u) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right haz hc)
  have h1 : cosh u^j / exp (z*cosh u) ≤ (j.factorial:ℝ)/a^j := by
    apply (div_le_div_iff₀ (exp_pos _) (pow_pos ha j)).mpr
    calc _ = a^j*cosh u^j := by ring
         _ ≤ _ := e.trans (mul_le_mul_of_nonneg_right ep hfac.le)
         _ = _ := by ring
  dsimp [hypTerm]
  rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg hc,abs_of_pos (exp_pos _),
    show -(z*cosh u+m*u) = -(z*cosh u)+(-m)*u by ring,exp_add,exp_neg,← mul_assoc,
    ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le

theorem circTerm_int (m : ℝ) (j:ℕ) (z:ℝ) :
    IntegrableOn (circTerm m j z) (Ioc 0 π) :=
  ((show Continuous (circTerm m j z) by unfold circTerm; fun_prop).intervalIntegrable
    (μ:=volume) (a:=0) (b:=π)).1

theorem hypTerm_int {m z : ℝ} (hm : 0 < m) (hz : 0<z) (j:ℕ) :
    IntegrableOn (hypTerm m j z) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm) 0).const_mul
    ((j.factorial:ℝ)/z^j)).mono' (by unfold hypTerm; fun_prop)
  exact ae_of_all _ (hypTerm_uniform m j hz le_rfl)

theorem circCoef_deriv (m:ℝ) (j:ℕ) (z:ℝ) :
    HasDerivAt (circCoef m j) (circCoef m (j+1) z) z := by
  unfold circCoef
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioc 0 π))
    (bound:=fun _ => exp (|z|+1)) (s:=Metric.ball z 1) (Metric.ball_mem_nhds _ one_pos)
    _ (circTerm_int m j z) _ _ (by exact (intervalIntegrable_const (a:=0) (b:=π) (μ:=volume)).1) _).2
  · exact .of_forall (fun x => (show Continuous (circTerm m j x) by unfold circTerm; fun_prop).aestronglyMeasurable)
  · unfold circTerm; fun_prop
  · refine ae_of_all _ (fun v x hx => circTerm_uniform m (j+1) ?_ v)
    have h : |x-z|<1 := by simpa [Metric.mem_ball,Real.dist_eq] using hx
    have := abs_add_le (x-z) z
    rw [sub_add_cancel] at this
    linarith
  · exact ae_of_all _ (fun v x _ => circTerm_deriv m j x v)

theorem hypCoef_deriv {m z : ℝ} (hm : 0 < m) (hz : 0<z) (j:ℕ) :
    HasDerivAt (hypCoef m j) (hypCoef m (j+1) z) z := by
  let a:=z/2
  have ha : 0<a := by dsimp [a]; positivity
  unfold hypCoef
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioi 0))
    (s:=Ioi a) (Ioi_mem_nhds (by dsimp [a]; linarith : a<z))
    _ (hypTerm_int hm hz j) _ _
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm) 0).const_mul (((j+1).factorial:ℝ)/a^(j+1))) _).2
  · exact .of_forall (fun x => (show Continuous (hypTerm m j x) by unfold hypTerm; fun_prop).aestronglyMeasurable)
  · unfold hypTerm; fun_prop
  · exact ae_of_all _ (fun u x hx => hypTerm_uniform m (j+1) ha hx.le u)
  · exact ae_of_all _ (fun u x _ => hypTerm_deriv m j x u)

theorem angularJet_deriv {m z : ℝ} (hm : 0 < m) (hz : 0<z) (j:ℕ) :
    HasDerivAt (angularJet m j) (angularJet m (j+1) z) z :=
  (circCoef_deriv m j z).sub ((hypCoef_deriv hm hz j).const_mul _)

end HearingTetrahedra.GermFormula.BlockAmplitude
