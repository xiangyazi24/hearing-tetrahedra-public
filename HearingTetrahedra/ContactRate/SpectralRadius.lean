import HearingTetrahedra.ContactRate.BridgeMoments
import HearingTetrahedra.HeatTrace.SpectralReadings
import HearingTetrahedra.Rigidity.Statements

/-!
# Radius and four-contact status from the Dirichlet spectrum

Equal laws of the bridge maximum give equal exponential moments.  The exponential
rate determines the cumulative radius.  The power determines the largest contact
number, which is four exactly in the four-contact case.  With the volume, the
surface area and the edge coefficient these are the common heat data.
-/

noncomputable section

open Filter MeasureTheory
open HearingTetrahedra.TetraGram HearingTetrahedra.BridgeLaw
open scoped Topology

namespace HearingTetrahedra.ContactRate

/-- A domination of exponential scales along the powers of two orders the rates, and it
orders the powers when the rates agree. -/
theorem scale_order {a b p q K : ℝ}
    (h : ∀ e : ℕ, Real.exp (((2 ^ e : ℕ) : ℝ) * a) * ((2 ^ e : ℕ) : ℝ) ^ p ≤
      K * (Real.exp (((2 ^ e : ℕ) : ℝ) * b) * ((2 ^ e : ℕ) : ℝ) ^ q)) :
    a ≤ b ∧ (a = b → p ≤ q) := by
  have hN : Tendsto (fun e : ℕ => ((2 ^ e : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hpos (e : ℕ) : (0 : ℝ) < ((2 ^ e : ℕ) : ℝ) := by positivity
  constructor
  · by_contra! hab
    have ht := (tendsto_exp_mul_div_rpow_atTop (q - p) (a - b) (sub_pos.mpr hab)).comp hN
    obtain ⟨e, he⟩ := (ht.eventually_gt_atTop K).exists
    refine he.not_ge ?_
    have h1 := h e
    simp only [Function.comp_apply]
    rw [Real.rpow_sub (hpos e), sub_mul, Real.exp_sub, div_le_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    have hp := Real.rpow_pos_of_pos (hpos e) p
    have h2 : K * (((2 ^ e : ℕ) : ℝ) ^ q / ((2 ^ e : ℕ) : ℝ) ^ p) *
        Real.exp (b * ((2 ^ e : ℕ) : ℝ)) =
          K * (Real.exp (((2 ^ e : ℕ) : ℝ) * b) * ((2 ^ e : ℕ) : ℝ) ^ q) /
            ((2 ^ e : ℕ) : ℝ) ^ p := by
      rw [mul_comm b]
      ring
    rw [h2, le_div_iff₀ hp, mul_comm a]
    exact h1
  · intro hab
    by_contra! hpq
    have ht := (tendsto_rpow_atTop (sub_pos.mpr hpq)).comp hN
    obtain ⟨e, he⟩ := (ht.eventually_gt_atTop K).exists
    refine he.not_ge ?_
    have h1 := h e
    rw [hab, mul_left_comm] at h1
    simp only [Function.comp_apply]
    rw [Real.rpow_sub (hpos e), div_le_iff₀ (Real.rpow_pos_of_pos (hpos e) q)]
    exact le_of_mul_le_mul_left h1 (Real.exp_pos _)

/-- The cumulative radius of a nondegenerate tetrahedron is nonnegative. -/
theorem cumulativeRadius_nonneg (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    0 ≤ Rigidity.cumulativeRadius v := by
  have h := (norm_nonneg _).trans ((HearingTetrahedra.ContactTypes.certificate v 0).encloses 0)
  exact div_nonneg (h.trans (le_max_left _ _)) (mul_nonneg (by norm_num) (volume_pos v hv).le)

/-- Equal dyadic moments of the bridge maxima give equal radii and contact numbers. -/
theorem radius_and_count_of_moments {v w : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w)
    (h : ∀ e : ℕ, bridgeMoment v (2 ^ e) = bridgeMoment w (2 ^ e)) :
    Rigidity.cumulativeRadius v = Rigidity.cumulativeRadius w ∧
      winningContactCount v = winningContactCount w := by
  have key {x y : Fin 4 → Point} (hx : AffineIndependent ℝ x) (hy : AffineIndependent ℝ y)
      (hxy : ∀ e : ℕ, bridgeMoment x (2 ^ e) = bridgeMoment y (2 ^ e)) :
      Rigidity.cumulativeRadius x ^ 2 ≤ Rigidity.cumulativeRadius y ^ 2 ∧
        (Rigidity.cumulativeRadius x ^ 2 = Rigidity.cumulativeRadius y ^ 2 →
          ((winningContactCount x : ℝ) + 1) / 2 ≤ ((winningContactCount y : ℝ) + 1) / 2) := by
    obtain ⟨c, _, hc, _, hl⟩ := bridgeMoment_rate x hx
    obtain ⟨_, C, _, _, hu⟩ := bridgeMoment_rate y hy
    refine scale_order (K := C / c) fun e => ?_
    have h1 := (hl e).1.trans ((hxy e).le.trans (hu e).2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    exact h1
  have h1 := key hv hw h
  have h2 := key hw hv fun e => (h e).symm
  have he := le_antisymm h1.1 h2.1
  refine ⟨(sq_eq_sq₀ (cumulativeRadius_nonneg v hv) (cumulativeRadius_nonneg w hw)).mp he, ?_⟩
  have h3 := h1.2 he
  have h4 := h2.2 he.symm
  have h5 : (winningContactCount v : ℝ) = winningContactCount w := by linarith
  exact_mod_cast h5

/-- Equal Dirichlet spectra give equal bridge moments. -/
theorem bridgeMoment_of_spectrum {v w : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hs : Rigidity.SpectrumEqual v w) (N : ℕ) :
    bridgeMoment v N = bridgeMoment w N := by
  have h := (HeatTrace.volume_and_law_of_spectrum hv hw hs).2
  have hm (x : Fin 4 → Point) (hx : AffineIndependent ℝ x) :
      bridgeMoment x N = ∫ y, Real.exp (√(N : ℝ) * y) ∂(bridgeProb Point).map (tetraMax x) := by
    have hf : Continuous fun y : ℝ => Real.exp (√(N : ℝ) * y) := by fun_prop
    exact (integral_map (f := fun y : ℝ => Real.exp (√(N : ℝ) * y))
      (measurable_tetraMax x hx).aemeasurable hf.aestronglyMeasurable).symm
  rw [hm v hv, hm w hw, h]

/-- Equal Dirichlet spectra give equal cumulative radii. -/
theorem radius_of_spectrum {v w : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hs : Rigidity.SpectrumEqual v w) :
    Rigidity.cumulativeRadius v = Rigidity.cumulativeRadius w :=
  (radius_and_count_of_moments hv hw fun _ => bridgeMoment_of_spectrum hv hw hs _).1

/-- Equal Dirichlet spectra give the same four-contact status. -/
theorem fourOn_of_spectrum {v w : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hs : Rigidity.SpectrumEqual v w) :
    HearingTetrahedra.ContactTypes.FourOn v ↔ HearingTetrahedra.ContactTypes.FourOn w := by
  rw [fourOn_iff_winningContactCount_eq_four v hv, fourOn_iff_winningContactCount_eq_four w hw,
    (radius_and_count_of_moments hv hw fun _ => bridgeMoment_of_spectrum hv hw hs _).2]

/-- The formula for the mean product of the maxima of the bridge in two directions implies
that two tetrahedra with the same Dirichlet eigenvalues have the same volume, surface area, edge
coefficient and cumulative radius, and that either both have four contacts or neither has. -/
theorem spectralHeatData_of_crossMoment (hB : BridgeCrossMoment) : Rigidity.SpectralHeatData :=
  fun _ _ hv hw hs =>
    { volume := (HeatTrace.volume_and_law_of_spectrum hv hw hs).1
      surfaceArea := HeatTrace.surfaceArea_of_spectrum hv hw hs
      heatEdge := HeatTrace.heatEdge_of_spectrum hB hv hw hs
      radius := radius_of_spectrum hv hw hs
      fourContact := fourOn_of_spectrum hv hw hs }

end HearingTetrahedra.ContactRate
