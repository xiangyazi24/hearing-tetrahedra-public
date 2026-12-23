import HearingTetrahedra.Wave.RowEvaluation.BaseFlux

/-!
# The marks at the base point give the first moment of the short time

The front that arrives at the base point is written in a chart of the directions in which its
phase is affine in the position. The integral over the two marks and the short time is the first
moment of the law of the time multiplied by the integral over the closed directions.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A chart of the directions at a section with frame `o` at `p₀`. In the chart the phase of the
front is affine in the position, the first coordinate `w` is the transverse frequency, and the
closed directions are given by `w = 0`. The density `q` of the front has no critical direction
except the centre. -/
structure SectionData (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) (ν : Dir → Point)
    (M : Point × Dir → ℝ) (q : Dir → ℂ) (χ : Plane × ℝ → Dir) (J : Plane × ℝ → ℂ)
    (Ψ ζ : Plane × ℝ → ℝ) (ε : ℝ) : Prop where
  /-- The directions are smooth. -/
  dir : ContDiff ℝ ∞ ν
  /-- The rest of the phase is smooth. -/
  shift : ContDiff ℝ ∞ M
  /-- The density is smooth. -/
  density : ContDiff ℝ ∞ q
  /-- The density has compact support. -/
  compact : HasCompactSupport q
  /-- The directions are unit vectors where the density does not vanish. -/
  unit : ∀ d, q d ≠ 0 → ‖ν d‖ = 1
  /-- The chart is smooth. -/
  chart : ContDiff ℝ ∞ χ
  /-- The density of the chart is smooth. -/
  jacobian : ContDiff ℝ ∞ J
  /-- The density in the chart has compact support. -/
  chart_compact : HasCompactSupport fun x => J x * q (χ x)
  /-- Change of variables. -/
  change : ∀ F : Dir → ℂ, Continuous F → tsupport F ⊆ tsupport q →
    ∫ d, F d = ∫ x, J x * F (χ x)
  /-- The length of the closed path is smooth. -/
  length : ContDiff ℝ ∞ Ψ
  /-- The longitudinal difference is smooth. -/
  slope : ContDiff ℝ ∞ ζ
  /-- The phase is affine in the position. -/
  phase : ∀ x, q (χ x) ≠ 0 → ∀ y t, dirPhase ν M (framePoint o p₀ (y, t))
    (framePoint o p₀ (y, t)) (χ x) = ⟪y, x.1⟫ + t * ζ x + Ψ x
  /-- The radius near the centre is positive. -/
  radius : 0 < ε
  /-- The directions are unit vectors near the centre. -/
  unit_near : ∀ x, ‖x‖ < ε → ‖ν (χ x)‖ = 1
  /-- The length is stationary in the transverse frequency at the centre. -/
  length_zero : ∀ e : Plane, fderiv ℝ Ψ 0 (e, 0) = 0
  /-- The longitudinal difference is stationary in the transverse frequency at the centre. -/
  slope_zero : ∀ e : Plane, fderiv ℝ ζ 0 (e, 0) = 0
  /-- The longitudinal difference vanishes at the closed directions near the centre. -/
  slope_closed : ∀ u, |u| < ε → ζ (0, u) = 0
  /-- The centre is the only critical closed direction. -/
  length_crit : ∀ u, u ≠ 0 → (0, u) ∈ tsupport (fun x => J x * q (χ x)) →
    fderiv ℝ Ψ (0, u) (0, 1) ≠ 0
  /-- The longitudinal difference is stationary along the closed directions. -/
  slope_crit : ∀ u, (0, u) ∈ tsupport (fun x => J x * q (χ x)) → fderiv ℝ ζ (0, u) (0, 1) = 0

/-- A real bump function with values between zero and one, as a complex function. -/
theorem exists_unit_bump {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {r R : ℝ} (hr : 0 < r) (hR : r < R) : ∃ b : V → ℝ, ContDiff ℝ ∞ b ∧
      HasCompactSupport b ∧ tsupport b ⊆ Metric.closedBall 0 R ∧ (∀ w, ‖w‖ ≤ r → b w = 1) ∧
        ∀ w, ‖1 - (b w : ℂ)‖ ≤ 1 := by
  let β : ContDiffBump (0 : V) := ⟨r, R, hr, hR⟩
  refine ⟨β, β.contDiff, β.hasCompactSupport, β.tsupport_eq.subset, fun w hw =>
    β.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hw), fun w => ?_⟩
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [β.nonneg (x := w), β.le_one (x := w)]

variable {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} {ν : Dir → Point}
  {M : Point × Dir → ℝ} {q : Dir → ℂ} {χ : Plane × ℝ → Dir} {J : Plane × ℝ → ℂ}
  {Ψ ζ : Plane × ℝ → ℝ} {ε : ℝ}

/-- The integral over the time of the flux, from the bound for every time. -/
theorem moment_bound {A : ℝ → ℂ} (hA : Continuous A) {G : ℂ} {η D k : ℝ} (hk : 0 < k)
    {N : ℕ} (h : ∀ s, |s| ≤ η → ‖A s - ((2 * Real.pi / k : ℝ) : ℂ) ^ 5 *
      ((s : ℂ) * wave k (-s) * G)‖ ≤ D / k ^ (N + 3)) {κ : ℝ → ℂ} (hκ : Continuous κ)
    (hκs : tsupport κ ⊆ Icc (-η) η) :
    ‖((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3 * (∫ s, κ s * (wave k s * A s)) -
      ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * ((∫ s : ℝ, (s : ℂ) * κ s) * G)‖ ≤
        D / k ^ N * ∫ s, ‖κ s‖ := by
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  let a : ℂ := ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3
  let c : ℂ := ((2 * Real.pi / k : ℝ) : ℂ)
  have hac : a * c ^ 5 = c ^ 2 := by
    simp only [a, c]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    have := Real.pi_pos
    field_simp
  have hi : Integrable fun s => a * (κ s * (wave k s * A s)) :=
    ((hκ.mul (hw.mul hA)).integrable_of_hasCompactSupport hκc.mul_right).const_mul a
  have hi' : Integrable fun s : ℝ => c ^ 2 * (((s : ℂ) * κ s) * G) :=
    (((Complex.continuous_ofReal.mul hκ).mul continuous_const).integrable_of_hasCompactSupport
      hκc.mul_left.mul_right).const_mul _
  have ha : ‖a‖ ≤ k ^ 3 := by
    simp only [a, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    rw [abs_of_pos (by positivity)]
    exact div_le_self hk.le (by linarith [Real.pi_gt_three])
  rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul, ← integral_sub hi hi']
  refine (norm_integral_le_of_norm_le ((hκ.integrable_of_hasCompactSupport
    hκc).norm.const_mul (D / k ^ N)) (ae_of_all _ fun s => ?_)).trans_eq (integral_const_mul _ _)
  by_cases hs : s ∈ tsupport κ
  · have h1 : a * (κ s * (wave k s * A s)) - c ^ 2 * (((s : ℂ) * κ s) * G) =
        κ s * wave k s * (a * (A s - c ^ 5 * ((s : ℂ) * wave k (-s) * G))) := by
      have h2 : wave k s * wave k (-s) = 1 := by
        rw [← wave_add, add_neg_cancel]
        simp [wave]
      calc _ = a * (κ s * (wave k s * A s)) -
            (wave k s * wave k (-s)) * (a * c ^ 5) * (((s : ℂ) * κ s) * G) := by
              rw [h2, hac, one_mul]
        _ = _ := by ring
    rw [h1, norm_mul, norm_mul, norm_wave, mul_one, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc _ ≤ k ^ 3 * (D / k ^ (N + 3)) := by
          gcongr
          exact h s (abs_le.mpr (hκs hs))
      _ = _ := by
          rw [pow_add]
          field_simp
  · simp [image_eq_zero_of_notMem_tsupport hs]

end HearingTetrahedra.Wave.RowEvaluation
