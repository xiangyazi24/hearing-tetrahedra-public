import HearingTetrahedra.BridgeLaw.Reading

/-!
# Exponential moments and equality of laws

The layer-cake formula turns the distribution function read from the heat function
into exponential moments.  A sub-Gaussian tail supplies the integrability.  Two
nonnegative random variables with the same heat function have the same scale and
the same law.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open HearingTetrahedra.HeatReadings
open scoped ENNReal Topology

namespace HearingTetrahedra.BridgeLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integral of the derivative of an exponential. -/
theorem integral_deriv_exp (r x : ℝ) :
    ∫ s in (0 : ℝ)..x, r * Real.exp (r * s) = Real.exp (r * x) - 1 := by
  have hd (s : ℝ) : HasDerivAt (fun s => Real.exp (r * s)) (r * Real.exp (r * s)) s := by
    have h := ((hasDerivAt_id s).const_mul r).exp
    simpa [mul_comm] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, Real.exp_zero]

omit [IsProbabilityMeasure P] in
/-- The layer-cake formula for an exponential moment, in extended form. -/
theorem lintegral_exp_sub_one {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) {r : ℝ}
    (hr : 0 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * X ω) - 1) ∂P =
      ∫⁻ s in Set.Ioi 0, P {ω | s < X ω} * ENNReal.ofReal (r * Real.exp (r * s)) := by
  rw [← lintegral_comp_eq_lintegral_meas_lt_mul P (Eventually.of_forall h0) hX.aemeasurable
    (fun s _ => Continuous.intervalIntegrable (by fun_prop) _ _)
    (Eventually.of_forall fun s => by positivity)]
  simp_rw [integral_deriv_exp]

/-- A sub-Gaussian tail gives finite exponential moments of nonnegative rate. -/
theorem integrable_exp_of_tail {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) {C c : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (htail : ∀ s : ℝ, 0 ≤ s → P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * s ^ 2))))
    {r : ℝ} (hr : 0 ≤ r) : Integrable (fun ω => Real.exp (r * X ω)) P := by
  have hg : Integrable fun s : ℝ =>
      C * r * Real.exp (r ^ 2 / (2 * c)) * Real.exp (-(c / 2) * s ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hb : ∫⁻ ω, ENNReal.ofReal (Real.exp (r * X ω) - 1) ∂P < ∞ := by
    rw [lintegral_exp_sub_one hX h0 hr]
    refine lt_of_le_of_lt ?_ hg.lintegral_lt_top
    refine le_trans ?_ (setLIntegral_le_lintegral (Set.Ioi 0) _)
    refine setLIntegral_mono (by fun_prop) fun s hs => ?_
    refine (mul_le_mul_left (htail s (Set.mem_Ioi.mp hs).le) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : -(c * s ^ 2) + r * s ≤ r ^ 2 / (2 * c) + -(c / 2) * s ^ 2 := by
      have : r ^ 2 / (2 * c) + -(c / 2) * s ^ 2 - (-(c * s ^ 2) + r * s) =
          (r - c * s) ^ 2 / (2 * c) := by
        field_simp
        ring
      have : 0 ≤ (r - c * s) ^ 2 / (2 * c) := by positivity
      linarith
    calc C * Real.exp (-(c * s ^ 2)) * (r * Real.exp (r * s))
        = C * r * Real.exp (-(c * s ^ 2) + r * s) := by
          rw [Real.exp_add]
          ring
      _ ≤ C * r * Real.exp (r ^ 2 / (2 * c) + -(c / 2) * s ^ 2) := by gcongr
      _ = _ := by
          rw [Real.exp_add]
          ring
  have hi : Integrable (fun ω => Real.exp (r * X ω) - 1) P := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => ?_)]
    · exact hb
    · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr (h0 ω)))
  have h1 := hi.add (integrable_const (1 : ℝ))
  exact h1.congr (Eventually.of_forall fun ω => sub_add_cancel _ _)

/-- The moment reading is the exponential moment at the square root of the index. -/
theorem readMoment_eq {h : ℝ → ℝ} {A : ℝ} (hA : A ≠ 0) {X : Ω → ℝ} (hX : Measurable X)
    (h0 : ∀ ω, 0 ≤ X ω) (hh : IsCubicHeat h A P X) (N : ℕ)
    (hint : Integrable (fun ω => Real.exp (√(N : ℝ) * X ω)) P) :
    readMoment h N = ∫ ω, Real.exp (√(N : ℝ) * X ω) ∂P := by
  have hr := Real.sqrt_nonneg (N : ℝ)
  have hsurv (s : ℝ) : 1 - readCdf h s = P.real {ω | s < X ω} := by
    rw [readCdf_eq hA hX h0 hh, ← probReal_compl_eq_one_sub (measurableSet_le hX measurable_const)]
    congr 1
    ext ω
    simp
  have hm : Measurable fun s : ℝ => P.real {ω | s < X ω} := by
    have ha : Antitone fun s : ℝ => P.real {ω | s < X ω} := fun a b hab =>
      measureReal_mono fun ω hω => lt_of_le_of_lt hab hω
    exact ha.measurable
  have hl : ∫ s in Set.Ici (0 : ℝ), √(N : ℝ) * Real.exp (√(N : ℝ) * s) * (1 - readCdf h s) =
      ∫ ω, (Real.exp (√(N : ℝ) * X ω) - 1) ∂P := by
    simp_rw [hsurv]
    rw [integral_Ici_eq_integral_Ioi,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s => by positivity)
        (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω =>
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr (h0 ω))))
        (Measurable.aestronglyMeasurable (by fun_prop)),
      lintegral_exp_sub_one hX h0 hr]
    congr 1
    refine lintegral_congr fun s => ?_
    rw [ENNReal.ofReal_mul (by positivity), mul_comm, ofReal_measureReal]
  rw [readMoment, hl, integral_sub hint (integrable_const 1), integral_const, probReal_univ,
    one_smul]
  ring

/-- Equal heat functions have equal scales and equal laws. -/
theorem scale_and_law_eq {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hX0 : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (h : ∀ t : ℝ, 0 < t → A * ∫ ω, max (1 - √t * X ω) 0 ^ 3 ∂P =
      B * ∫ ω, max (1 - √t * Y ω) 0 ^ 3 ∂Q) :
    A = B ∧ P.map X = Q.map Y := by
  let f (t : ℝ) : ℝ :=
    (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * (A * ∫ ω, max (1 - √t * X ω) 0 ^ 3 ∂P)
  have hfX : IsCubicHeat f A P X := fun t _ => rfl
  have hfY : IsCubicHeat f B Q Y := fun t ht => by
    simp only [f]
    rw [h t ht]
  refine ⟨(readVolume_eq hX hX0 hfX).symm.trans (readVolume_eq hY hY0 hfY), ?_⟩
  have := Measure.isProbabilityMeasure_map (μ := P) hX.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := Q) hY.aemeasurable
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun u => ?_)
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hX measurableSet_Iic,
    map_measureReal_apply hY measurableSet_Iic]
  exact (readCdf_eq hA.ne' hX hX0 hfX u).symm.trans (readCdf_eq hB.ne' hY hY0 hfY u)

end HearingTetrahedra.BridgeLaw
