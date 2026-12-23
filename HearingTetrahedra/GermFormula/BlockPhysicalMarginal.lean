import HearingTetrahedra.GermFormula.BlockRationalGrid
import HearingTetrahedra.GermFormula.BlockExponentialPast

/-!
# One-sided projection barriers

The events here are stated on the spatial motion at its rational
times, with the true physical clock. Finite past windows exhaust all past
times. The limit uses monotone events on the original probability space,
rather than an artificial coupling of the normalized comparison paths.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory ProbabilityTheory BridgeLaw Set Filter
open scoped ENNReal Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A forward physical segment against its compensating drift. -/
def segmentCross (x : E) (m : ℕ) (b : ℝ) : Set (BridgeSpace E) :=
  {ω | ∃ r : ℚ, r ∈ Icc 0 (m:ℚ) ∧
    b < ⟪motion (r:ℝ) ω,x⟫_ℝ-‖x‖^2*(r:ℝ)}

/-- The reflected past, parametrized by a nonnegative rational elapsed time. -/
def pastCross (x : E) (b : ℝ) : Set (BridgeSpace E) :=
  {ω | ∃ r : ℚ, 0 ≤ r ∧ b < ⟪motion (r:ℝ) ω,x⟫_ℝ-‖x‖^2*(r:ℝ)}

/-- The exact distribution of the threshold event on any integer horizon.
The unit vector hypothesis is not required: spatial rescaling is charged
as the clock multiplier `‖x‖²`. -/
theorem segment_eq_rational (x : E) {m : ℕ} (hm : 0 < m) (b : ℝ) :
    bridgeProb E (segmentCross x m b) =
      bridgeProb ℝ (rationalCross ((m:ℝ)*‖x‖^2) b) := by
  let I := Icc (0:ℚ) 1
  let s : I → ℝ := fun r => (r.val:ℝ)
  let u := (m:ℝ)*‖x‖^2
  let ev : Set (I → ℝ) := {v | ∃ r, b < v r-u*s r}
  have hmeas : MeasurableSet ev := by
    unfold ev
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun r => measurableSet_lt measurable_const
      ((measurable_pi_apply _).sub_const _)
  have h1 := projected_sampling_law x s (fun r => show (0:ℝ) ≤ (r.val:ℝ) by exact_mod_cast r.prop.1)
    (show 0 ≤ (m:ℝ) by positivity)
  have hR : Real.sqrt u = sqrt m*‖x‖ := by
    dsimp [u]
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)]
  have ha : projectedObs x (fun i => (m:ℝ)*s i) ⁻¹' ev = segmentCross x m b := by
    ext ω
    constructor
    · rintro ⟨r,hr⟩
      refine ⟨(m:ℚ)*r.val,⟨mul_nonneg (by positivity) r.prop.1,
        by simpa using mul_le_mul_of_nonneg_left r.prop.2 (show 0 ≤ (m:ℚ) by positivity)⟩,?_⟩
      change b < _ - _ at hr ⊢
      push_cast
      dsimp [projectedObs,s,u] at hr
      convert hr using 1; ring
    · rintro ⟨r,hr,hh⟩
      have hmq : 0 < (m:ℚ) := by exact_mod_cast hm
      have hr' : r/(m:ℚ) ∈ I := ⟨div_nonneg hr.1 hmq.le,
        (div_le_iff₀ hmq).mpr (by simpa using hr.2)⟩
      refine ⟨⟨r/(m:ℚ),hr'⟩,?_⟩
      have he : (m:ℝ)*((r/(m:ℚ):ℚ):ℝ) = (r:ℝ) := by
        push_cast
        field_simp
      change b < ⟪motion ((m:ℝ)*((r/(m:ℚ):ℚ):ℝ)) ω,x⟫_ℝ -
        ((m:ℝ)*‖x‖^2)*((r/(m:ℚ):ℚ):ℝ)
      rw [he,mul_right_comm (m:ℝ) (‖x‖^2),he]
      rw [mul_comm (r:ℝ)]
      exact hh
  have hB : projectedObs (sqrt m*‖x‖) s ⁻¹' ev = rationalCross u b := by
    ext ω
    simp only [rationalCross,ev,mem_preimage,Set.mem_ofPred_eq,projectedObs,
      HearingTetrahedra.BridgeLaw.inner_real,← hR]
    have e : ∀ r : I, motion (s r) ω * sqrt u = sqrt u * motion (r.val:ℝ) ω :=
      fun r => mul_comm _ _
    constructor
    · rintro ⟨r,hr⟩
      rw [e] at hr
      exact ⟨r.val,r.prop,hr⟩
    · rintro ⟨r,hr,hh⟩
      refine ⟨⟨r,hr⟩,?_⟩
      rw [e]
      exact hh
  have hv := congrArg (fun μ => μ ev) h1
  simpa only [Measure.map_apply (measurable_projectedObs _ _) hmeas,ha,hB] using hv

/-- Physical rational thresholds versus the dyadic scalar maximum. -/
theorem segment_real_eq_motionMax {x : E} (hx : x ≠ 0) {m : ℕ} (hm : 0 < m)
    {b : ℝ} (hb : 0 < b) :
    (bridgeProb E).real (segmentCross x m b) =
      (bridgeProb ℝ).real {ω | b < motionMax ((m:ℝ)*‖x‖^2) ω} := by
  let u := (m:ℝ)*‖x‖^2
  have hu : 0 < u := mul_pos (Nat.cast_pos.mpr hm) (sq_pos_of_pos (norm_pos_iff.mpr hx))
  change (bridgeProb E (segmentCross x m b)).toReal = _
  rw [segment_eq_rational x hm b,measure_congr (rationalCross_eq u b)]
  change (bridgeProb ℝ).real (⋃ k:ℕ,crosses u b (2^k)) = _
  rw [all_dyadics_gaussian_tail hu hb.le]
  have hf := congrArg ENNReal.toReal (motionMax_tail hu hb)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)), ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_nonneg _)] at hf
  have hv : endVar u ≠ 0 := by unfold endVar; exact ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  rw [gaussianReal_apply_eq_integral _ hv,gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)] at hf
  exact hf.symm

/-- This limiting law is for the *same physical path* on each past
window, not a sequence of independent normalized copies. -/
theorem past_true_marginal {x : E} (hx : x ≠ 0) {b : ℝ} (hb : 0 < b) :
    (bridgeProb E).real (pastCross x b) = exp (-b) := by
  have hmon : Monotone fun n : ℕ => segmentCross x (n+1) b := by
    intro n m hnm ω hw
    obtain ⟨r,hr,h⟩ := hw
    exact ⟨r,⟨hr.1,hr.2.trans (by exact_mod_cast Nat.succ_le_succ hnm)⟩,h⟩
  have he : (⋃ n, segmentCross x (n+1) b) = pastCross x b := by
    ext ω
    constructor
    · rintro h
      obtain ⟨n,r,hr,hh⟩ := mem_iUnion.mp h
      exact ⟨r,hr.1,hh⟩
    · rintro ⟨r,hr,hh⟩
      obtain ⟨n,hn⟩ := exists_nat_gt r
      exact mem_iUnion.mpr ⟨n,r,⟨hr,hn.le.trans (by exact_mod_cast Nat.le_succ n)⟩,hh⟩
  have h1 := (ENNReal.tendsto_toReal (measure_ne_top (bridgeProb E) _)).comp
    (tendsto_measure_iUnion_atTop (μ := bridgeProb E) hmon)
  have hu : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*‖x‖^2) atTop atTop := by
    apply Tendsto.atTop_mul_const (sq_pos_of_pos (norm_pos_iff.mpr hx))
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  rw [← he]
  apply tendsto_nhds_unique h1
  refine ((infinite_horizon_tail hb).comp hu).congr fun n => ?_
  exact (segment_real_eq_motionMax hx (Nat.succ_pos _) hb).symm

end HearingTetrahedra.GermFormula.BlockAmplitude
