import HearingTetrahedra.LowContactFormula.BlockBox
import HearingTetrahedra.LowContactFormula.PairValue
import HearingTetrahedra.LowContactGerm.WallReading

/-!
# The sum over the signed distance inside one pair

The windowed sum over the relative place of two labels, at a small drift orthogonal to
their resultant, converges at an exponential rate to the explicit density of the pair.
-/

noncomputable section

open Finset MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.LowContactFormula

open HearingTetrahedra.HeatPairs (wedgeDenominator wedgeKernel)
open GermFormula.BlockAmplitude LowContact LowContactGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Gram minor of two vectors. -/
def gramMinor (u v : V) : ℝ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2

/-- The drift of a pair at a transverse displacement. -/
def pairDrift (u v ξ : V) : V := -((1 / 2 : ℝ) • (u + v)) + ξ

/-- The value of the block of a pair at a transverse displacement. -/
def pairLimit (u v ξ : V) : ℝ :=
  2 * √(gramMinor u v) * pairDensity u v (2 * ⟪ξ, u⟫ / √(gramMinor u v))

omit [FiniteDimensional ℝ V] in
theorem subsetExponent_pair (u v w : V) (J : Finset (Fin 2)) :
    subsetExponent ![u, v] w J = 2 * ⟪w, ∑ i ∈ J, ![u, v] i⟫ + ‖∑ i ∈ J, ![u, v] i‖ ^ 2 := rfl

omit [FiniteDimensional ℝ V] in
theorem pairDrift_critical (u v : V) {ξ : V} (hξ : ⟪ξ, u + v⟫ = 0) :
    subsetExponent ![u, v] (pairDrift u v ξ) univ = 0 := by
  rw [subsetExponent_pair, Fin.sum_univ_two]
  change 2 * ⟪pairDrift u v ξ, u + v⟫ + ‖u + v‖ ^ 2 = 0
  rw [pairDrift, inner_add_left, hξ, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

omit [FiniteDimensional ℝ V] in
theorem pairDrift_strict (u v : V) {ξ : V} (hξ : ⟪ξ, u + v⟫ = 0) {μ : ℝ}
    (hμ : 2 * |⟪ξ, u⟫| + μ ≤ ⟪u, v⟫) {J : Finset (Fin 2)} (h0 : J.Nonempty) (h1 : J ≠ univ) :
    subsetExponent ![u, v] (pairDrift u v ξ) J ≤ -μ := by
  have h2 : ∀ J : Finset (Fin 2), J.Nonempty → J ≠ univ → J = {0} ∨ J = {1} := by decide
  have h3 := le_abs_self ⟪ξ, u⟫
  have h4 := neg_abs_le ⟪ξ, u⟫
  rcases h2 J h0 h1 with rfl | rfl
  · rw [subsetExponent_pair, sum_singleton]
    change 2 * ⟪pairDrift u v ξ, u⟫ + ‖u‖ ^ 2 ≤ -μ
    rw [pairDrift, inner_add_left, inner_neg_left, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_comm u v]
    linarith
  · rw [subsetExponent_pair, sum_singleton]
    change 2 * ⟪pairDrift u v ξ, v⟫ + ‖v‖ ^ 2 ≤ -μ
    rw [inner_add_right] at hξ
    rw [pairDrift, inner_add_left, inner_neg_left, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq]
    linarith

/-- The relative place of the second label as a pinned place. -/
private def pinnedPlace (x : ℤ) : {g : Fin 2 → ℤ // g 0 = 0} := ⟨![0, x], rfl⟩

/-- **The pair sum converges at an exponential rate.** -/
theorem exists_pair_error (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) {u v ξ₀ : V}
    (hm : 0 < gramMinor u v) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hs₀ : 2 * |⟪ξ₀, u⟫| + μ₀ ≤ ⟪u, v⟫) {δ : ℝ}
    (hδ : 4 * δ * ‖u‖ ≤ μ₀) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ξ : V, ‖ξ - ξ₀‖ ≤ δ → ⟪ξ, u + v⟫ = 0 → ∀ K : ℕ,
      |∑ x ∈ Icc (-(K : ℤ)) K, blockTerm K ![u, v] (pairDrift u v ξ) ![0, x] -
        pairLimit u v ξ| ≤ C * Real.exp (-(c * K)) := by
  classical
  have huv : 0 < ⟪u, v⟫ := by linarith [abs_nonneg ⟪ξ₀, u⟫]
  have hu : u ≠ 0 := by
    rintro rfl
    simp at huv
  have hv : v ≠ 0 := by
    rintro rfl
    simp at huv
  have hb (i : Fin 2) : (![u, v] : Fin 2 → V) i ≠ 0 := by
    fin_cases i
    · exact hu
    · exact hv
  let μ := min 1 (μ₀ / 2)
  have hμ : 0 < μ := lt_min one_pos (half_pos hμ₀)
  obtain ⟨C, c, hC, hc, h⟩ := exists_blockBox_error 0 hb (‖(1 / 2 : ℝ) • (u + v)‖ + (‖ξ₀‖ + δ)) hμ
    (min_le_left _ _)
  refine ⟨C, c, hC, hc, fun ξ hξ hperp K => ?_⟩
  have h1 : |⟪ξ, u⟫| ≤ |⟪ξ₀, u⟫| + δ * ‖u‖ := by
    have e1 : ⟪ξ, u⟫ = ⟪ξ₀, u⟫ + ⟪ξ - ξ₀, u⟫ := by rw [← inner_add_left, add_sub_cancel]
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      ((abs_real_inner_le_norm _ _).trans (by gcongr)))
  have hn : ‖ξ‖ ≤ ‖ξ₀‖ + δ := by
    have e1 : ξ = ξ₀ + (ξ - ξ₀) := by abel
    rw [e1]
    exact (norm_add_le _ _).trans (by gcongr)
  have hstrict : 2 * |⟪ξ, u⟫| + μ ≤ ⟪u, v⟫ := by
    have := min_le_right 1 (μ₀ / 2)
    simp only [μ]
    linarith
  have h2 := h (pairDrift u v ξ) ((norm_add_le _ _).trans (by rw [norm_neg]; gcongr))
    (pairDrift_critical u v hperp) (fun J h0 h1 => pairDrift_strict u v hperp hstrict h0 h1) K
    ((Icc (-(K : ℤ)) K).image pinnedPlace) (fun g hg => by
      refine mem_image.mpr ⟨g.1 1, mem_Icc.mpr (abs_le.mp (hg 1)), Subtype.ext ?_⟩
      funext i
      fin_cases i
      · exact g.2.symm
      · rfl)
  rw [sum_image fun x _ y _ hxy => congrFun (congrArg Subtype.val hxy) 1] at h2
  have h3 := pair_blockMoment_eq hr hk (b := ![u, v]) (ξ := ξ) hm hperp (by
    change 2 * |⟪ξ, u⟫| < ⟪u, v⟫
    linarith)
  have h4 : (2 : ℝ) • (pairDrift u v ξ + ∑ i, ![u, v] i) = u + v + (2 : ℝ) • ξ := by
    rw [Fin.sum_univ_two, pairDrift]
    change (2 : ℝ) • (-((1 / 2 : ℝ) • (u + v)) + ξ + (u + v)) = _
    module
  have h5 : (2 : ℝ) • pairDrift u v ξ = -(u + v) + (2 : ℝ) • ξ := by
    rw [pairDrift]
    module
  rw [h4, h5] at h2
  have h6 : (blockMoment univ 0 ![u, v] 1 (u + v + (2 : ℝ) • ξ) (-(u + v) + (2 : ℝ) • ξ)).toReal =
      pairLimit u v ξ := h3
  rw [h6] at h2
  exact h2

/-! ### The density of a pair -/

theorem measurable_wedgeKernel (ν : ℝ) : Measurable (wedgeKernel ν) := by
  unfold wedgeKernel wedgeDenominator
  fun_prop

omit [FiniteDimensional ℝ V] in
theorem measurable_pairDensity (u v : V) : Measurable (pairDensity u v) :=
  measurable_const.sub (measurable_wedgeKernel _)

omit [FiniteDimensional ℝ V] in
/-- The density of a pair is bounded near every point between its poles. -/
theorem exists_pairDensity_le {u v : V} (h1 : 1 < reciprocalOpening u v)
    (h2 : reciprocalOpening u v < 2) {y₀ : ℝ} (hy₀ : |y₀| < wedgePole (reciprocalOpening u v)) :
    ∃ E η : ℝ, 0 < η ∧ ∀ y, |y - y₀| ≤ η → |pairDensity u v y| ≤ E := by
  have h3 : 0 < wedgeDenominator (reciprocalOpening u v) y₀ := denominator_pos_of_abs_lt h1 h2 hy₀
  have h4 : ContinuousAt (pairDensity u v) y₀ := by
    refine continuousAt_const.sub (ContinuousAt.div continuousAt_const ?_ h3.ne')
    unfold wedgeDenominator
    fun_prop
  obtain ⟨η, hη, h5⟩ := Metric.eventually_nhds_iff.mp
    (h4.abs.eventually_lt_const (lt_add_one |pairDensity u v y₀|))
  refine ⟨|pairDensity u v y₀| + 1, η / 2, by positivity, fun y hy => (h5 ?_).le⟩
  rw [Real.dist_eq]
  linarith

omit [FiniteDimensional ℝ V] in
theorem pairDensity_neg (u v : V) (y : ℝ) : pairDensity u v (-y) = pairDensity u v y := by
  rw [pairDensity, HeatPairs.wedgeKernel_neg, pairDensity]

omit [FiniteDimensional ℝ V] in
/-- The density is invariant under a common positive scaling. -/
theorem pairDensity_smul (u v : V) {s : ℝ} (hs : 0 < s) :
    pairDensity (s • u) (s • v) = pairDensity u v := by
  funext y
  simp only [pairDensity, bisectorConstant, reciprocalOpening]
  rw [← smul_add, InnerProductGeometry.angle_smul_smul hs.ne',
    InnerProductGeometry.angle_smul_smul hs.ne']

/-- **The limit of a pair near a strict displacement**: bounds and exponential convergence. -/
theorem exists_pair_limit (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) {u v ξ₀ : V}
    (hm : 0 < gramMinor u v) (hs₀ : 2 * |⟪ξ₀, u⟫| < ⟪u, v⟫) (h1 : 1 < reciprocalOpening u v)
    (h2 : reciprocalOpening u v < 2)
    (hw : wedgePole (reciprocalOpening u v) = ⟪u, v⟫ / √(gramMinor u v)) :
    ∃ δ E C c : ℝ, 0 < δ ∧ 0 ≤ E ∧ 0 ≤ C ∧ 0 < c ∧ ∀ ξ : V, ‖ξ - ξ₀‖ ≤ δ → ⟪ξ, u + v⟫ = 0 →
      |pairLimit u v ξ| ≤ E ∧ ∀ K : ℕ,
        |∑ x ∈ Icc (-(K : ℤ)) K, blockTerm K ![u, v] (pairDrift u v ξ) ![0, x] -
          pairLimit u v ξ| ≤ C * Real.exp (-(c * K)) := by
  have hs : 0 < √(gramMinor u v) := Real.sqrt_pos.mpr hm
  have hy₀ : |2 * ⟪ξ₀, u⟫ / √(gramMinor u v)| < wedgePole (reciprocalOpening u v) := by
    rw [hw, abs_div, abs_of_pos hs, abs_mul, abs_two]
    exact div_lt_div_of_pos_right hs₀ hs
  obtain ⟨E, η, hη, hE⟩ := exists_pairDensity_le h1 h2 hy₀
  have hE0 : 0 ≤ E := (abs_nonneg _).trans
    (hE (2 * ⟪ξ₀, u⟫ / √(gramMinor u v)) (by rw [sub_self, abs_zero]; exact hη.le))
  have huv : 0 < ⟪u, v⟫ := by linarith [abs_nonneg ⟪ξ₀, u⟫]
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr fun h => by simp [h] at huv
  set μ₀ := ⟪u, v⟫ - 2 * |⟪ξ₀, u⟫| with hμ₀
  have hμ₀0 : 0 < μ₀ := sub_pos.mpr hs₀
  let δ := min (μ₀ / (4 * ‖u‖)) (η * √(gramMinor u v) / (2 * ‖u‖))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ * (4 * ‖u‖) ≤ μ₀ := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hδ2 : δ * (2 * ‖u‖) ≤ η * √(gramMinor u v) :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨C, c, hC, hc, h⟩ := exists_pair_error hr hk hm hμ₀0 (by linarith) (δ := δ) (by linarith)
  refine ⟨δ, 2 * √(gramMinor u v) * E, C, c, hδ, by positivity, hC, hc,
    fun ξ hξ hperp => ⟨?_, h ξ hξ hperp⟩⟩
  rw [pairLimit, abs_mul, abs_of_pos (by positivity : 0 < 2 * √(gramMinor u v))]
  refine mul_le_mul_of_nonneg_left (hE _ ?_) (by positivity)
  rw [← sub_div, ← mul_sub, ← inner_sub_left, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_mul,
    abs_two]
  have h3 : |⟪ξ - ξ₀, u⟫| ≤ δ * ‖u‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
  linarith

end HearingTetrahedra.LowContactFormula
