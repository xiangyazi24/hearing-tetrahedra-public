import HearingTetrahedra.BridgeReading.WalkLaw

/-!
# Change of drift on the finite motion law

A test may look at every increment, and hence at all the grid positions.
Translating all increments by the physical negative drift produces a
single terminal exponential. This is a finite Gaussian calculation, not
an invocation of a change-of-measure theorem for stopping times.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Filter Finset MeasureTheory BridgeLaw
open scoped ENNReal BigOperators

/-- The negative-drift Gaussian increment as a multiple of the central one. -/
theorem increment_tilt {h : ℝ} (hh : 0 < h) (x : ℝ) :
    gaussDensity h (x+h) = ENNReal.ofReal (exp (-x/2-h/4)) * gaussDensity h x := by
  rw [gaussDensity,gaussDensity,← ENNReal.ofReal_mul (exp_nonneg _)]
  congr 1
  unfold gaussKernel
  simp only [Real.norm_eq_abs,sq_abs]
  have he : -(x+h)^2/(4*h) = -x/2-h/4 + (-x^2/(4*h)) := by field_simp; ring
  rw [he,exp_add]
  ring

/-- The drift likelihood ratio depends on the endpoint sum, not on the
individual measurements. -/
theorem increment_tilt_finset {ι : Type*} {h : ℝ} (hh : 0 < h)
    (S : Finset ι) (d : ι → ℝ) :
    (∏ i ∈ S, gaussDensity h (d i+h)) =
      ENNReal.ofReal (exp (-(∑ i ∈ S, d i)/2-S.card*h/4)) *
        ∏ i ∈ S, gaussDensity h (d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,card_insert_of_notMem hi,
      increment_tilt hh,ih]
    have he : -(d i+∑ j ∈ S, d j)/2-((S.card+1:ℕ):ℝ)*h/4 =
        (-d i/2-h/4)+(-(∑ j ∈ S, d j)/2-(S.card:ℝ)*h/4) := by
      push_cast
      ring
    rw [he, exp_add, ENNReal.ofReal_mul (exp_nonneg _)]
    ac_rfl

/-- Exact likelihood ratio against the *ordinary*, unpinned Gaussian
motion on the uniform grid. The product on the right is with respect to
Lebesgue measure on all increments. -/
theorem drifted_motion_grid {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : n ≠ 0)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (fun i => gridIncrement t n ω i - t/n) ∂bridgeProb ℝ) =
      ∫⁻ d : Fin n → ℝ,
        (ENNReal.ofReal (exp (-(∑ i, d i)/2-t/4)) * ∏ i, gaussDensity (t/n) (d i)) *
          F d := by
  let q : Fin n → ℝ := fun _ => t/n
  let G : (Fin n → ℝ) → ℝ≥0∞ := fun d => F (d-q)
  have hG : Measurable G := hF.comp (measurable_id.sub measurable_const)
  have hh : 0 < t/(n:ℝ) := div_pos ht (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have := isProbabilityMeasure_gaussMeasure (V := ℝ) hh
  have : SigmaFinite ((volume : Measure ℝ).withDensity (gaussDensity (t/n))) := by
    change SigmaFinite (gaussMeasure ℝ (t/n))
    infer_instance
  change (∫⁻ ω, G (gridIncrement t n ω) ∂bridgeProb ℝ) = _
  rw [← lintegral_map hG (measurable_gridIncrement t n), map_gridIncrement ht hn]
  change (∫⁻ d, G d ∂Measure.pi (fun _ : Fin n =>
    (volume : Measure ℝ).withDensity (gaussDensity (t/n)))) = _
  rw [lintegral_pi_withDensity _ (measurable_gaussDensity _) (fun _ => ENNReal.ofReal_lt_top)
    n hG, ← volume_pi]
  let K := fun d : Fin n → ℝ => (∏ i, gaussDensity (t/n) (d i)) * G d
  calc
    _ = ∫⁻ d, K (d+q) := (lintegral_add_right_eq_self K q).symm
    _ = _ := by
      apply lintegral_congr; intro d
      have hratio := increment_tilt_finset hh (univ : Finset (Fin n)) d
      have hn' : ((n:ℝ)*(t/n)) = t := by field_simp
      simp only [Finset.card_univ,Fintype.card_fin,hn'] at hratio
      change (∏ i, gaussDensity (t/n) (d i+t/n)) * F (d+q-q) = _
      rw [add_sub_cancel_right,hratio]

end HearingTetrahedra.GermFormula.BlockAmplitude

