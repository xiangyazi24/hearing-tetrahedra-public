import HearingTetrahedra.CrossMoment.OUClockSegments

/-! # Telescoping endpoint factors on a finite Gaussian loop

Put the two-dimensional change-of-variable factor on each newly visited
point, including the final endpoint. The factor is a ratio of
endpoint potentials; at an OU return the endpoint change contributes the
same c² as the final density conversion. This proof does not require a
uniform grid.
-/
noncomputable section
namespace HearingTetrahedra.CrossMoment.OUClockProduct
open OUBridge OUGaussianKernel OUClockSegments

abbrev Point := ℝ × Plane

/-- Potential whose ratio incorporates the new point's full area Jacobian. -/
def potential (c : ℝ) (p : Point) : ℝ :=
  scale c p.1 * Real.exp (-(c-1)*scale c p.1*OUGaussianKernel.sq p.2/(4*brownTime c))

/-- Brownian step before division by the affine mean, including the new
point Jacobian. -/
def rawStep (c : ℝ) (p q : Point) : ℝ :=
  planarDensity (brownTime c*(q.1-p.1))
    (OUGaussianKernel.sq (fun i => scale c q.1*q.2 i-scale c p.1*p.2 i)) * (scale c q.1)^2

/-- Constant-mean heat step after the increasing clock change. -/
def loopStep (c : ℝ) (p q : Point) : ℝ :=
  planarDensity (loopTime c*(clock c q.1-clock c p.1))
    (OUGaussianKernel.sq (fun i => q.2 i-p.2 i))

/-- The gauge ratio is exact for each physical consecutive pair. -/
theorem step_ratio {c : ℝ} (hc : 1 < c) (p q : Point)
    (hp : p.1 ∈ Set.Icc (0:ℝ) 1) (hq : q.1 ∈ Set.Icc (0:ℝ) 1) (h : p.1 < q.1) :
    rawStep c p q = loopStep c p q * (potential c q/potential c p) := by
  have c0 : 0 < c := lt_trans zero_lt_one hc
  have su := scale_pos c0 hp
  have sv := scale_pos c0 hq
  unfold rawStep loopStep potential
  rw [segment_density hc hp hq h]
  have e : -(c-1)*(scale c q.1*OUGaussianKernel.sq q.2-scale c p.1*OUGaussianKernel.sq p.2)/(4*brownTime c)
      = -(c-1)*scale c q.1*OUGaussianKernel.sq q.2/(4*brownTime c) -
          (-(c-1)*scale c p.1*OUGaussianKernel.sq p.2/(4*brownTime c)) := by ring
  rw [e,Real.exp_sub]
  field_simp [su.ne',sv.ne',(Real.exp_pos _).ne']

/-- Matching endpoint potential ratio, including its sign and normalization.
This is the exact multiplier on every finite closed bridge density. -/
theorem closed_ratio {c : ℝ} (_hc : 1 < c) (x : Plane) :
    potential c (1,x)/potential c (0,x) =
      c*Real.exp (-(c-1)^2*OUGaussianKernel.sq x/(4*brownTime c)) := by
  unfold potential
  simp only [scale,sub_zero,mul_zero,add_zero,sub_self,mul_one,zero_add,one_mul]
  rw [mul_div_assoc,← Real.exp_sub]
  congr 1
  congr 1
  ring

end HearingTetrahedra.CrossMoment.OUClockProduct
