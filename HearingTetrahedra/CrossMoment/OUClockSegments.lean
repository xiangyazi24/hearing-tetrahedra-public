import HearingTetrahedra.CrossMoment.OUGaussianKernel
import Mathlib.Tactic

/-! # Exact rescaling of each segment of a collinear Gaussian bridge

The square-completion formula converts the entire conditioned loop by
a product of scalar Jacobians. The endpoint factors telescope.
-/
noncomputable section
namespace HearingTetrahedra.CrossMoment.OUClockSegments
open OUBridge OUGaussianKernel

/-- The clock increment, including the cross-product of both mean scales. -/
theorem clock_difference {c u v : ℝ} (hc : 0 < c)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    clock c v-clock c u = c*(v-u)/(scale c u*scale c v) := by
  unfold clock
  field_simp [(scale_pos hc hu).ne',(scale_pos hc hv).ne']; simp [scale]; ring

/-- One scalar square completion. Both endpoints vary, and the potential
term depends only on their values, so it telescopes along an arbitrary grid. -/
theorem segment_square (c u v a b : ℝ) :
    (scale c v*b-scale c u*a)^2 -
      scale c u*scale c v*(b-a)^2 =
    (c-1)*(v-u)*(scale c v*b^2-scale c u*a^2) := by
  unfold scale
  ring

/-- Exact two-dimensional heat step under positive affine scaling.
The two factors 1/scale correspond to the endpoints; the interior
two-dimensional Jacobian cancels them between adjacent steps. -/
theorem segment_density {c u v : ℝ} (hc : 1 < c)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) (huv : u < v)
    (x y : Plane) :
    planarDensity (brownTime c*(v-u))
      (OUGaussianKernel.sq (fun i => scale c v*y i-scale c u*x i)) =
    planarDensity (loopTime c*(clock c v-clock c u))
      (OUGaussianKernel.sq (fun i => y i-x i)) /
      (scale c u*scale c v) *
      Real.exp (-(c-1)*(scale c v*OUGaussianKernel.sq y-scale c u*OUGaussianKernel.sq x)/(4*brownTime c)) := by
  have c0 : 0 < c := lt_trans zero_lt_one hc
  have su := scale_pos c0 hu
  have sv := scale_pos c0 hv
  have hT := brownTime_pos hc
  have d := sub_pos.mpr huv
  have D : loopTime c*(clock c v-clock c u) =
      brownTime c*(v-u)/(scale c u*scale c v) := by
    rw [clock_difference c0 hu hv]
    unfold loopTime
    field_simp [c0.ne',su.ne',sv.ne']
  have hsq :
      OUGaussianKernel.sq (fun i => scale c v*y i-scale c u*x i) =
        scale c u*scale c v*OUGaussianKernel.sq (fun i => y i-x i) +
        (c-1)*(v-u)*(scale c v*OUGaussianKernel.sq y-scale c u*OUGaussianKernel.sq x) := by
    unfold OUGaussianKernel.sq
    simp only [Fin.sum_univ_two]
    linear_combination segment_square c u v (x 0) (y 0) +
      segment_square c u v (x 1) (y 1)
  have e : -(OUGaussianKernel.sq (fun i => scale c v*y i-scale c u*x i))/(4*(brownTime c*(v-u))) =
      -(OUGaussianKernel.sq (fun i => y i-x i))/(4*(loopTime c*(clock c v-clock c u))) +
      -(c-1)*(scale c v*OUGaussianKernel.sq y-scale c u*OUGaussianKernel.sq x)/(4*brownTime c) := by
    rw [D,hsq]
    field_simp [su.ne',sv.ne',hT.ne',d.ne']; ring
  have hnorm : 1/(4*Real.pi*(brownTime c*(v-u))) =
      (1/(4*Real.pi*(loopTime c*(clock c v-clock c u))))/(scale c u*scale c v) := by
    rw [D]
    field_simp [su.ne',sv.ne',hT.ne',d.ne',Real.pi_pos.ne']
  unfold planarDensity
  rw [e,Real.exp_add,hnorm]
  ring

end HearingTetrahedra.CrossMoment.OUClockSegments
