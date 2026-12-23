import HearingTetrahedra.GermFormula.BlockLogTailLaw
import HearingTetrahedra.GermFormula.BlockPlanarCrossing

/-!
# Fractional exponential moments of one compensated physical projection

The comparison maximum is taken over the nonnegative rational
times of the spatial path. The coefficient of its logarithm is retained:
its mean is finite only on the strict side of exponent one.
-/

noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory ProbabilityTheory BridgeLaw
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def fractionalRecord (x : E) (c : ℝ) (w : BridgeSpace E) : ℝ≥0∞ :=
  ⨆ r : Ici (0:ℚ), positiveExp (c*(⟪motion (r.val:ℝ) w,x⟫_ℝ - ‖x‖^2*(r.val:ℝ)))

@[fun_prop] theorem measurable_fractionalRecord (x : E) (c : ℝ) :
    Measurable (fractionalRecord x c) := by
  unfold fractionalRecord
  apply Measurable.iSup
  intro r
  unfold positiveExp
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem one_le_fractionalRecord (x : E) (c : ℝ) (w : BridgeSpace E) :
    1 ≤ fractionalRecord x c w := by
  apply le_iSup_of_le (⟨0,self_mem_Ici⟩ : Ici (0:ℚ)); simp

theorem fractionalRecord_law {x : E} (hx : x ≠ 0) {c : ℝ} (hc : 0 < c) :
    (bridgeProb E).map (fractionalRecord x c) =
      (expMeasure 1).map (fun y => positiveExp (c * max y 0)) := by
  have := isProbabilityMeasure_expMeasure (r:=1) one_pos
  apply law_from_positive_logtails (measurable_fractionalRecord _ _)
    (by unfold positiveExp; fun_prop) (one_le_fractionalRecord _ _)
    (fun y => by simpa using positiveExp_mono (mul_nonneg hc.le (le_max_right y 0)))
  intro b hb
  have h1 : {w : BridgeSpace E | positiveExp b < fractionalRecord x c w} = pastCross x (b/c) := by
    ext w
    simp only [Set.mem_ofPred_eq,fractionalRecord,lt_iSup_iff,positiveExp_lt,pastCross]
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨r.val,r.prop,(div_lt_iff₀ hc).mpr (by rwa [mul_comm] at hr)⟩
    · rintro ⟨r,hr,hh⟩
      exact ⟨⟨r,hr⟩,by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hh⟩
  have h2 : {y : ℝ | positiveExp b < positiveExp (c*max y 0)} =
      {y : ℝ | positiveExp (b/c) < positiveExp (max y 0)} := by
    ext y
    simp only [Set.mem_ofPred_eq,positiveExp_lt,div_lt_iff₀ hc,mul_comm c]
  rw [h1,h2,past_true_marginal hx (div_pos hb hc),exp_upper_real _ (div_pos hb hc)]

/-- Exact integrability margin: transport the true maximum to the
one-dimensional exponential reference, then identify the new rate. -/
theorem fractionalRecord_mean {x : E} (hx : x ≠ 0) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    (∫⁻ w, fractionalRecord x c w ∂bridgeProb E) = ENNReal.ofReal (1/(1-c)) := by
  have hm : Measurable (fun y : ℝ => positiveExp (c*max y 0)) := by unfold positiveExp; fun_prop
  have heq := congrArg (fun μ : Measure ℝ≥0∞ => ∫⁻ y, y ∂μ) (fractionalRecord_law hx hc)
  rw [lintegral_map (f := fun y => y) measurable_id (measurable_fractionalRecord x c),
    lintegral_map (f := fun y => y) measurable_id hm] at heq
  rw [heq]
  change (∫⁻ y, positiveExp (c*max y 0) ∂volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold exponentialPDF; fun_prop) hm]
  have rate : 0 < 1-c := sub_pos.mpr hc1
  have hcalc (y : ℝ) : exponentialPDF 1 y * positiveExp (c*max y 0) =
      ENNReal.ofReal (1/(1-c)) * exponentialPDF (1-c) y := by
    by_cases hy : 0 ≤ y
    · rw [exponentialPDF_of_nonneg hy,exponentialPDF_of_nonneg hy,max_eq_left hy]
      unfold positiveExp
      rw [one_mul,one_mul,← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (by positivity),← Real.exp_add]
      congr 1
      rw [show -y+c*y = -((1-c)*y) by ring]
      field_simp
    · simp [exponentialPDF_of_neg (lt_of_not_ge hy)]
  change (∫⁻ y, exponentialPDF 1 y * positiveExp (c*max y 0)) = _
  simp_rw [hcalc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_exponentialPDF_eq_one rate,mul_one]

end HearingTetrahedra.GermFormula.BlockAmplitude
