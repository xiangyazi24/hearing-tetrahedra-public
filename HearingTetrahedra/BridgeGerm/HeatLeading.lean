import HearingTetrahedra.BridgeGerm.FourContactLeading

/-!
# Reading the radius and the four-contact coefficient from the heat trace

If a maximizing order has four contacts, the logarithmic growth rate of the moments read from the
heat trace is the squared cumulative radius, and the coefficient of the leading power is the
four-contact coefficient with the Gaussian multiplicity of the cones of admissible displacements.
-/

noncomputable section

open Filter
open HearingTetrahedra.TetraGram HearingTetrahedra.ContactTypes
open HearingTetrahedra.HeatReadings OpenProblems.QEDM009
open scoped Topology

namespace HearingTetrahedra.BridgeGerm

/-- A sequence with an exponential rate and a power has these as its readings. -/
theorem readings_of_leading {M : ℕ → ℝ} {r c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun N : ℕ => Real.exp (-(N * r)) * M N / (N * √N ^ 3)) atTop (𝓝 c)) :
    readRadiusSq M = r ∧ readFourCoeff M = c := by
  have hscale (N : ℕ) : (N : ℝ) * √N ^ 3 = (N : ℝ) ^ (5 / 2 : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN0]
    norm_num
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hidx (n : ℕ) : ((n + 1 : ℕ) : ℝ) = indexScale n := by
    rw [indexScale]
    push_cast
    rfl
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / N) atTop (𝓝 0) := by
    have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hcast
  have hrate : Tendsto (fun N : ℕ => Real.log (M N) / N) atTop (𝓝 r) := by
    have h1 : Tendsto (fun N : ℕ => Real.log (Real.exp (-(N * r)) * M N / (N * √N ^ 3)) / N +
        r + 5 / 2 * (Real.log (N : ℝ) / N)) atTop (𝓝 (0 + r + 5 / 2 * 0)) :=
      ((((Real.continuousAt_log hc.ne').tendsto.comp h).div_atTop
        tendsto_natCast_atTop_atTop).add_const r).add (hlog.const_mul _)
    rw [mul_zero, zero_add, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0, h.eventually (lt_mem_nhds hc)] with N hN hpos
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hp : 0 < (N : ℝ) * √N ^ 3 := by positivity
    have hM : 0 < M N := by
      have h2 := (div_pos_iff_of_pos_right hp).mp hpos
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h2
    rw [Real.log_div (mul_pos (Real.exp_pos _) hM).ne' hp.ne',
      Real.log_mul (Real.exp_pos _).ne' hM.ne', Real.log_exp, hscale, Real.log_rpow hN0]
    field_simp
    ring
  have hread : readRadiusSq M = r := by
    refine (Tendsto.congr (fun n => ?_) (hrate.comp hshift)).limUnder_eq
    rw [Function.comp_apply, hidx]
  refine ⟨hread, (Tendsto.congr (fun n => ?_) (h.comp hshift)).limUnder_eq⟩
  rw [hread, Function.comp_apply, hscale, hidx]
  congr 3
  ring

/-- **The leading coefficient read from the heat trace.** -/
theorem readFourCoeff_heat (v : Fin 4 → E3) (hv : AffineIndependent ℝ v) (h4 : FourOn v) :
    readRadiusSq (readMoment (heat v)) = Rigidity.cumulativeRadius v ^ 2 ∧
      readFourCoeff (readMoment (heat v)) =
        fourCoeff (TetraGram.volume v) (coneMultiplicity v hv).toReal
          (CumulativeOrders.faceAreaProduct v) := by
  have hV := volume_pos v hv
  have hq := ENNReal.toReal_pos (coneMultiplicity_pos v hv h4).ne' (coneMultiplicity_ne_top v hv)
  have hP : 0 < CumulativeOrders.faceAreaProduct v := Finset.prod_pos fun i _ => faceArea_pos v hv i
  have h := tendsto_bridge_moment v hv
  simp only [← (HeatTrace.heat_readings hv).2.2] at h
  exact readings_of_leading (by unfold fourCoeff; positivity) h

end HearingTetrahedra.BridgeGerm
