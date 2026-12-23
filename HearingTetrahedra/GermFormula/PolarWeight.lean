import HearingTetrahedra.GermFormula.PlanarPolar

/-!
# The weighted physical crossing on the radius-angle chart

The drift likelihood has positive sign in the terminal displacement because
the terminal threshold is the initial threshold minus the drifted
motion. This is an identity of the physical exponent, not an asymptotic
completion of a square.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Set MeasureTheory InnerProductGeometry
open scoped ENNReal InnerProductSpace

/-- Both longitudinal vectors point into the first half-plane. -/
theorem planar_drifts_inward (D : PlanarBlock) :
    0 < ⟪D.a,D.q⟫_ℝ ∧ 0 < ⟪D.a,D.h⟫_ℝ := by
  rw [real_inner_comm D.q D.a,real_inner_comm D.h D.a]
  exact ⟨lt_of_le_of_lt (mul_nonneg D.lam_pos.le (sq_nonneg _)) D.qa,
    lt_of_le_of_lt (mul_nonneg D.lam_pos.le (sq_nonneg _)) D.ha⟩

/-- The starting threshold tilt combined with the drift likelihood. -/
theorem block_crossing_exponent (D : PlanarBlock) (n : ℕ) (x y : BlockPlane) :
    D.lam * ⟪D.a+D.b,x⟫_ℝ + (⟪D.h,y-x⟫_ℝ)/2 - ‖D.h‖^2*n/4 =
      (⟪D.q,x⟫_ℝ+⟪D.h,y⟫_ℝ)/2 - ‖D.q‖^2*n/4 := by
  have h := congrArg (fun v : BlockPlane => ⟪v,x⟫_ℝ) D.balance
  simp only [inner_add_left,real_inner_smul_left] at h
  rw [inner_sub_right,inner_add_left,← D.equal_speed]
  linarith

/-- On the interior chart, the two coordinates of each endpoint are in the
two physical open half-planes. -/
theorem blockRadius_inside (D : PlanarBlock) (U : OpticalWindows D)
    {r p : ℝ} (hr : 0 < r) (hp : p ∈ Ioo 0 D.theta) :
    0 < ⟪D.a,blockRadiusChart D r p⟫_ℝ ∧
      0 < ⟪D.b,blockRadiusChart D r p⟫_ℝ := by
  obtain ⟨hθ,_,hπ,_,_⟩ := optical_opening U
  obtain ⟨h₀,h₁⟩ := blockRadiusChart_coords D hr.le p
  rw [block_wedge_iff D U]
  change 0 < wallCoords D (blockRadiusChart D r p) 0 ∧
    0 < sin D.theta * wallCoords D (blockRadiusChart D r p) 1 -
      cos D.theta * wallCoords D (blockRadiusChart D r p) 0
  rw [h₀,h₁]
  constructor
  · exact mul_pos hr (sin_pos_of_pos_of_lt_pi hp.1 (hp.2.trans hπ))
  · rw [show sin D.theta * (r*cos p) - cos D.theta * (r*sin p) =
        r*sin (D.theta-p) by rw [sin_sub]; ring]
    exact mul_pos hr (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hp.2) (by linarith [hp.1]))

/-- The endpoint cutoff in the interior physical radius chart
is precisely its scalar polar version. -/
theorem chart_crossingCut_iff (D : PlanarBlock) (U : OpticalWindows D) (n : ℕ)
    {r s p q : ℝ} (hr : 0<r) (hs : 0<s)
    (hp : p ∈ Ioo 0 D.theta) (hq : q ∈ Ioo 0 D.theta) :
    crossingCut D U n (blockRadiusChart D r p) (blockRadiusChart D s q) ↔
      polarCut D U n r s p q := by
  have hπ := (optical_opening U).2.2.1
  obtain ⟨hx₀,hx₁⟩ := blockRadius_inside D U hr hp
  obtain ⟨hy₀,hy₁⟩ := blockRadius_inside D U hs hq
  simp only [crossingCut,polarCut,mem_Ioo,blockRadiusChart_norm D hr.le,
    blockRadiusChart_norm D hs.le,blockRadiusChart_angle D hr hp.1.le (hp.2.trans hπ).le,
    blockRadiusChart_angle D hs hq.1.le (hq.2.trans hπ).le,hx₀,hx₁,hy₀,hy₁,true_and]
  tauto

/-- Without an interior restriction, the scalar cutoff itself forces
positive radii and interior wall arguments. -/
theorem polarCut_inside (D : PlanarBlock) (U : OpticalWindows D) {n : ℕ} (hn : 0<n)
    {r s p q : ℝ} (hc : polarCut D U n r s p q) :
    (r,p) ∈ HearingTetrahedra.CrossMoment.OUPhysicalTransport.strip D.theta ∧
    (s,q) ∈ HearingTetrahedra.CrossMoment.OUPhysicalTransport.strip D.theta := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨hr,hs,hp,hq⟩ := hc
  obtain ⟨hp₁,hp₂⟩ := abs_lt.mp hp
  obtain ⟨hq₁,hq₂⟩ := abs_lt.mp hq
  have hp' : p ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi) :=
    ⟨by linarith,by linarith⟩
  have hq' : q ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi) :=
    ⟨by linarith,by linarith⟩
  obtain ⟨a,b,c,d,_,_,_⟩ := U.strict p hp' q hq'
  have hpos : 0<‖D.q‖*n/4 := div_pos (mul_pos D.speed_pos hn') (by norm_num)
  exact ⟨⟨hpos.trans hr.1,a,b⟩,⟨hpos.trans hs.1,c,d⟩⟩

/-- The exact polar integrand including both Cartesian radius factors.
The zero-drift joint-hit kernel is a density with respect to planar
Lebesgue measure, not the angular spectral measure. -/
theorem block_polar_weight (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (n : ℕ)
    {r s p q : ℝ} (hr : 0<r) (hs : 0<s)
    (hp : p ∈ Ioo 0 D.theta) (hq : q ∈ Ioo 0 D.theta) :
    ENNReal.ofReal r * ENNReal.ofReal s *
      endpointWeight D U n (blockRadiusChart D r p,blockRadiusChart D s q) *
      ENNReal.ofReal (exp (⟪D.h,blockRadiusChart D s q-blockRadiusChart D r p⟫_ℝ/2 -
        ‖D.h‖^2*n/4)*K n r s p q) =
      ENNReal.ofReal (polarDensity D U K n r s p q) := by
  by_cases hc : polarCut D U n r s p q
  · have hcut := (chart_crossingCut_iff D U n hr hs hp hq).mpr hc
    rw [endpointWeight,if_pos hcut,polarDensity,if_pos hc]
    rw [← ENNReal.ofReal_mul hr.le,← ENNReal.ofReal_mul (mul_nonneg hr.le hs.le),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hr.le hs.le) (exp_pos _).le)]
    congr 1
    have he := block_crossing_exponent D n (blockRadiusChart D r p) (blockRadiusChart D s q)
    rw [dot_blockRadiusChart D D.q (planar_drifts_inward D).1 hr.le,
      dot_blockRadiusChart D D.h (planar_drifts_inward D).2 hs.le,← D.equal_speed] at he
    change _ = (r*s)*exp ((‖D.q‖*r*cos (p-D.phi)+‖D.q‖*s*cos (q-D.psi))/2-‖D.q‖^2*n/4)*K n r s p q
    have hE : D.lam*⟪D.a+D.b,blockRadiusChart D r p⟫_ℝ +
      (⟪D.h,blockRadiusChart D s q-blockRadiusChart D r p⟫_ℝ/2-‖D.h‖^2*n/4) =
      (‖D.q‖*r*cos (p-D.phi)+‖D.q‖*s*cos (q-D.psi))/2-‖D.q‖^2*n/4 := by
        rw [← D.equal_speed]
        change _ = (‖D.q‖*r*cos (p-angle D.wall D.q)+‖D.q‖*s*cos (q-angle D.wall D.h))/2-‖D.q‖^2*n/4
        linarith only [he]
    rw [← hE,exp_add]
    ring
  · have hcut := mt (chart_crossingCut_iff D U n hr hs hp hq).mp hc
    simp [endpointWeight,polarDensity,hcut,hc]

end HearingTetrahedra.GermFormula.BlockAmplitude
