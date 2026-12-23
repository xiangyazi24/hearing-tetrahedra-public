import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exact pole generating functions for the angular unfolding

All identities here concern positive hyperbolic argument. There is no
termwise interchange at the angular poles at hyperbolic argument zero.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real

/-- The complex geometric variable at radius r and angle a. -/
def angularGeom (r a : ℝ) : ℂ := ⟨r*cos a,r*sin a⟩

theorem angularGeom_pow (r a : ℝ) (k : ℕ) :
    angularGeom r a ^ k = angularGeom (r^k) ((k:ℝ)*a) := by
  induction k with
  | zero => apply Complex.ext <;> simp [angularGeom]
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,Nat.cast_succ,add_mul,one_mul]
    apply Complex.ext <;> simp [angularGeom,Complex.mul_re,Complex.mul_im,cos_add,sin_add] <;> ring

theorem angularGeom_norm {r a : ℝ} (hr : 0≤r) :
    ‖angularGeom r a‖ = r := by
  apply sq_eq_sq₀ (norm_nonneg _) hr |>.mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  change r*cos a*(r*cos a)+r*sin a*(r*sin a)=r^2
  nlinarith [congrArg (fun x : ℝ => r^2*x) (cos_sq_add_sin_sq a)]

/-- Exact positive denominator in the geometric sine sum. -/
theorem angularGeom_den_pos {r a : ℝ} (hr : 0≤r) (hr' : r<1) :
    0 < 1-2*r*cos a+r^2 := by
  have h := mul_le_mul_of_nonneg_left (cos_le_one a) hr
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr')]

/-- Sum the signed sine series before applying any hyperbolic integral. -/
theorem angularSineSeries {r : ℝ} (hr : 0≤r) (hr' : r<1) (a : ℝ) :
    HasSum (fun k : ℕ => r^(k+1)*sin (((k:ℝ)+1)*a))
      (r*sin a/(1-2*r*cos a+r^2)) := by
  let w := angularGeom r a
  let d := 1-2*r*cos a+r^2
  have hw : ‖w‖<1 := by rw [angularGeom_norm hr]; exact hr'
  have hd : 0<d := angularGeom_den_pos hr hr'
  let v : ℂ := ⟨(1-r*cos a)/d,r*sin a/d⟩
  have hv : (1-w)*v=1 := by
    apply Complex.ext
    · have hsum : (1-r*cos a)*((1-r*cos a)/d) + r*sin a*(r*sin a/d) = 1 := by
        rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_one_iff_eq hd.ne']
        dsimp [d]
        linear_combination r^2 * sin_sq_add_cos_sq a
      simp [w,v,angularGeom,Complex.mul_re,Complex.sub_re]
      linear_combination hsum
    · simp [w,v,angularGeom,Complex.mul_im,Complex.sub_im]
      ring
  have hiv : (1-w)⁻¹=v := by
    apply inv_eq_of_mul_eq_one_left
    simpa [mul_comm] using hv
  have H := (hasSum_geometric_of_norm_lt_one hw).mul_right w
  have HH : HasSum (fun k : ℕ => (w^(k+1)).im) (w*v).im := by
    rw [hiv] at H
    have H' := Complex.hasSum_im H
    rw [mul_comm v w] at H'
    simpa only [pow_succ] using H'
  have he : (w*v).im=r*sin a/d := by
    simp [w,v,angularGeom,Complex.mul_im]
    ring
  rw [he] at HH
  apply HH.congr_fun
  intro k
  rw [show w=angularGeom r a by rfl,angularGeom_pow,Nat.cast_succ]
  rfl

/-- The positive hyperbolic argument version. The factor one half belongs
to the half-line Schläfli formula, before even extension to the full line. -/
theorem angularHyperbolicSeries {nu u : ℝ} (hn : 0<nu) (hu : 0<u) (a : ℝ) :
    HasSum (fun k : ℕ => exp (-((k:ℝ)+1)*nu*u)*sin (((k:ℝ)+1)*a))
      (sin a/(2*(cosh (nu*u)-cos a))) := by
  let r := exp (-(nu*u))
  have hr : 0<r := exp_pos _
  have h1 : r<1 := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hn hu))
  have H := angularSineSeries hr.le h1 a
  have hd := angularGeom_den_pos (a:=a) hr.le h1
  have he : r*sin a/(1-2*r*cos a+r^2) =
      sin a/(2*(cosh (nu*u)-cos a)) := by
    dsimp [r] at *
    rw [cosh_eq,exp_neg]
    have hp := (exp_pos (nu*u)).ne'
    have hD : 0<cosh (nu*u)-cos a :=
      sub_pos.mpr ((cos_le_one a).trans_lt (Real.one_lt_cosh.mpr (mul_pos hn hu).ne'))
    field_simp [hp,hd.ne',hD.ne']; ring
  rw [he] at H
  apply H.congr_fun
  intro k
  congr 1
  dsimp [r]
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Fold two geometric sine series. This is exactly the integrand in the
pair of poles; the result is an ordinary pointwise series for u>0. -/
theorem angularPolePairSeries {nu u : ℝ} (hn : 0<nu) (hu : 0<u) (b : ℝ) :
    HasSum (fun k : ℕ => exp (-((k:ℝ)+1)*nu*u) *
        sin (((k:ℝ)+1)*nu*π)*cos (((k:ℝ)+1)*nu*b))
      ((sin (nu*(π+b))/(cosh (nu*u)-cos (nu*(π+b))) +
        sin (nu*(π-b))/(cosh (nu*u)-cos (nu*(π-b))))/4) := by
  have H := ((angularHyperbolicSeries hn hu (nu*(π+b))).add
    (angularHyperbolicSeries hn hu (nu*(π-b)))).mul_left (1/2:ℝ)
  have he : (1/2:ℝ)*(sin (nu*(π+b))/(2*(cosh (nu*u)-cos (nu*(π+b))))+
      sin (nu*(π-b))/(2*(cosh (nu*u)-cos (nu*(π-b))))) =
      (sin (nu*(π+b))/(cosh (nu*u)-cos (nu*(π+b)))+
      sin (nu*(π-b))/(cosh (nu*u)-cos (nu*(π-b))))/4 := by
    simp only [div_mul_eq_div_div_swap]
    ring
  rw [he] at H
  apply H.congr_fun
  intro k
  rw [show ((k:ℝ)+1)*(nu*(π+b))=((k:ℝ)+1)*nu*π+((k:ℝ)+1)*nu*b by ring,
    show ((k:ℝ)+1)*(nu*(π-b))=((k:ℝ)+1)*nu*π-((k:ℝ)+1)*nu*b by ring,
    sin_add,sin_sub]
  ring

end HearingTetrahedra.GermFormula.BlockAmplitude
