import HearingTetrahedra.BridgeGerm.CompleteGerm
import HearingTetrahedra.HeatPairs.GermDataKernel
import HearingTetrahedra.InsertionGerm.GermOfDrift
import HearingTetrahedra.InsertionGerm.RelabelledSteps

/-!
# Germs of tetrahedra from drift sums

Suppose that the drift sums of the orders of maximal radius converge to an even analytic function
plus the drift times a second analytic function.  Then the coefficients of odd index of the bridge
moments are the even Taylor coefficients of the second function, with the normalization of the
explicit insertion germs.  The even part contains the pole at zero drift of a half-line of
insertions.
-/

noncomputable section

open Asymptotics Filter Finset MeasureTheory
open scoped Topology Nat

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw TetraGram

/-- Sums of expansions. -/
theorem DriftExpansion.add {G G' : ℝ → ℝ} {Q Q' : ℕ → ℝ} (h : DriftExpansion G Q)
    (h' : DriftExpansion G' Q') : DriftExpansion (fun l => G l + G' l) fun j => Q j + Q' j := by
  intro J
  obtain ⟨D, ε, hε, h1⟩ := h J
  obtain ⟨D', ε', hε', h2⟩ := h' J
  refine ⟨D + D', min ε ε', lt_min hε hε', fun l hl hle => ?_⟩
  have h3 := h1 l hl (hle.trans (min_le_left _ _))
  have h4 := h2 l hl (hle.trans (min_le_right _ _))
  have h5 : G l + G' l - ∑ j ∈ range (J + 1), (Q j + Q' j) * l ^ j =
      (G l - ∑ j ∈ range (J + 1), Q j * l ^ j) +
        (G' l - ∑ j ∈ range (J + 1), Q' j * l ^ j) := by
    simp only [add_mul, sum_add_distrib]
    ring
  rw [h5, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h3 h4)

/-- The Taylor expansion of an analytic function with its error. -/
theorem exists_taylor_error {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) (J : ℕ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ w : ℝ, |w| < δ →
      |h w - ∑ j ∈ range J, iteratedDeriv j h 0 / j ! * w ^ j| ≤ C * |w| ^ J := by
  obtain ⟨C, hC⟩ := (hh.hasFPowerSeriesAt.isBigO_sub_partialSum_pow J).bound
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨C, δ, hδ, fun w hw => ?_⟩
  have h4 := h2 (y := w) (by rwa [Real.dist_0_eq_abs])
  simpa only [zero_add, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Real.norm_eq_abs, abs_pow,
    abs_abs] using h4

/-- The expansion of an analytic function. -/
theorem driftExpansion_analytic {E : ℝ → ℝ} (hE : AnalyticAt ℝ E 0) :
    DriftExpansion E fun j => iteratedDeriv j E 0 / j ! := by
  intro J
  obtain ⟨C, δ, hδ, h1⟩ := exists_taylor_error hE (J + 1)
  refine ⟨C, δ / 2, by positivity, fun l hl hle => ?_⟩
  have h2 := h1 l (by rw [abs_of_pos hl]; linarith)
  rwa [abs_of_pos hl] at h2

/-- The coefficients of the drift times an analytic function of the scaled drift. -/
def driftCoeff (R : ℝ) (h : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => iteratedDeriv j h 0 / j ! / R ^ j

/-- The expansion of the drift times an analytic function. -/
theorem driftExpansion_mul {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) :
    DriftExpansion (fun l => l * h (l / R)) (driftCoeff R h) := by
  intro J
  obtain ⟨C, δ, hδ, h1⟩ := exists_taylor_error hh J
  refine ⟨C / R ^ J, δ / 2 * R, by positivity, fun l hl hle => ?_⟩
  have hw : 0 < l / R := by positivity
  have h4 := h1 (l / R) (by
    rw [abs_of_pos hw, div_lt_iff₀ hR]
    nlinarith [mul_pos hδ hR])
  have h5 : l * h (l / R) - ∑ j ∈ range (J + 1), driftCoeff R h j * l ^ j =
      l * (h (l / R) - ∑ j ∈ range J, iteratedDeriv j h 0 / j ! * (l / R) ^ j) := by
    rw [sum_range_succ', mul_sub, mul_sum]
    simp only [driftCoeff, zero_mul, add_zero]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [div_pow]
    field_simp
    ring
  rw [h5, abs_mul, abs_of_pos hl]
  refine (mul_le_mul_of_nonneg_left h4 hl.le).trans (le_of_eq ?_)
  rw [abs_of_pos hw, div_pow]
  field_simp
  ring

/-- The odd derivatives of an even function vanish at zero. -/
theorem iteratedDeriv_odd_eq_zero {E : ℝ → ℝ} (hE : ∀ w, E (-w) = E w) (i : ℕ) :
    iteratedDeriv (2 * i + 1) E 0 = 0 := by
  have h1 := iteratedDeriv_comp_neg (2 * i + 1) E (0 : ℝ)
  rw [funext hE, neg_zero, Odd.neg_one_pow ⟨i, rfl⟩, smul_eq_mul] at h1
  linarith

/-- **The explicit germ from the limit of the drift sums.** -/
theorem integerPowerGerm_of_driftLimit {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    {c : ℕ → ℝ} (hc : Rigidity.CompleteGermReading v c)
    (π : Equiv.Perm (Fin 4)) (B : ∀ σ : Equiv.Perm (Fin 3),
      EnclosingBall fun k : Fin (3 + 1) => orderPoint (labelledStep v π) σ k)
    (hR : 0 < Rigidity.cumulativeRadius v) (hB : ∀ σ, (B σ).radius ≤ Rigidity.cumulativeRadius v)
    {ι : Type*} [Fintype ι] {τ : ι → Equiv.Perm (Fin 3)}
    {B' : ∀ x, EnclosingBall fun k : Fin (3 + 1) => orderPoint (labelledStep v π) (τ x) k}
    (S : ∀ x, SingleGap (B' x)) (w : ι → ℝ) {ε : ι → ℝ}
    (hε : ∀ x, NormalFrame.IsSide (B' x) (S x).gap₀ (ε x))
    (hodd : ∀ i, ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀,
      OddApprox (2 * i + 1) m (Λ m) (fun j => ∑ x, w x * (S x).meshCoeff (i + 1) m j) fun N =>
        ∑ σ, mesh N ^ 3 * ∑ g ∈ gapSet σ N,
          gapTerm (labelledStep v π) σ (Rigidity.cumulativeRadius v) m N g)
    {E h F : ℝ → ℝ} (hE : AnalyticAt ℝ E 0) (hE' : ∀ w, E (-w) = E w) (hh : AnalyticAt ℝ h 0)
    (hF : h =ᶠ[𝓝[≠] 0] F)
    (hlim : DriftLimit (fun m l => ∑ x, w x * (S x).drift m (ε x * l))
      fun l => E l + l * h (l / Rigidity.cumulativeRadius v)) :
    HeatPairs.IntegerPowerGerm (Rigidity.cumulativeRadius v) c F := by
  refine ⟨h, hh, hF, fun i => ?_⟩
  have h3 (j) : Tendsto (BridgeCoefficient.residual (fun k =>
      normalizedMoment (labelledStep v π) (Rigidity.cumulativeRadius v) (k + 1)) c j) atTop
        (𝓝 (c j)) := by
    simp only [labelledStep, normalizedMoment_relabel]
    rw [funext (normalizedMoment_faceStep v hv), ← funext (HeatTrace.heat_readings hv).2.2]
    exact hc j
  rw [odd_coefficient_eq (sum_labelledStep hv π) (labelledStep_ne_zero hv π)
    B hB S w hε hodd h3
    ((driftExpansion_analytic hE).add (driftExpansion_mul hR hh)) hlim i,
    iteratedDeriv_odd_eq_zero hE', zero_div, zero_add, driftCoeff, heatFactor, mul_pow, pow_mul 2]
  field_simp
  norm_num
  ring

end HearingTetrahedra.InsertionGerm
