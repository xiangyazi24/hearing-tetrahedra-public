import HearingTetrahedra.StrictTie.HeatDefects
/-! Four-contact Gaussian sector sums and the thirteen exit rows. -/
noncomputable section
namespace HearingTetrahedra.AreaNormals.WeightedProducts
open StrictTie

/-- A zero numerator on the smaller-fraction side obstructs equality of
the measured weighted products, not necessarily of the plain products. -/
theorem unequal_fraction {P P' D r Z q q' : ℝ} (hD : 0<D) (hr : 0<r)
    (hq₀ : 0≤q') (hq : q'<q) (h : CrelleEquation P D r Z)
    (h' : CrelleEquation P' D r 0) : q*P^2 ≠ q'*P'^2 := by
  have hh := heatDefect_eq_zero_of_crelle_eq_zero h'
  unfold heatDefect at hh
  have blo : 0<4*D*r^2 := by positivity
  have hbase : 4*D*r^2≤P^2 := by
    unfold CrelleEquation at h
    linarith only [h,sq_nonneg Z]
  have lt' : q'*(4*D*r^2)<q*(4*D*r^2) := mul_lt_mul_of_pos_right hq blo
  have le' : q*(4*D*r^2)≤q*P^2 := mul_le_mul_of_nonneg_left hbase (hq₀.trans hq.le)
  have he : P'^2=4*D*r^2 := by linarith only [hh]
  rw [he]
  exact (lt_of_lt_of_le lt' le').ne'

/-- At equal positive fraction it is the signed numerator of the full row that distinguishes the two physical products. -/
theorem equal_fraction {P P' D r Z q : ℝ} (hq : 0<q) (hZ : Z≠0)
    (h : CrelleEquation P D r Z) (h' : CrelleEquation P' D r 0) :
    q*P^2 ≠ q*P'^2 := by
  have hh := heatDefect_eq_zero_of_crelle_eq_zero h'
  unfold heatDefect at hh
  unfold CrelleEquation at h
  apply ne_of_gt
  apply mul_lt_mul_of_pos_left _ hq
  linarith only [h,hh,sq_pos_of_ne_zero hZ]

end HearingTetrahedra.AreaNormals.WeightedProducts
