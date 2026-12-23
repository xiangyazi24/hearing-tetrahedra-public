import HearingTetrahedra.BridgeGerm.CellBound

/-!
# Increments of the bridge on separated windows

Inner products of increments of the long bridge around separated anchors are those of independent
motion increments, up to a correction of order the inverse length.  A fixed family of vectors with
exactly the same inner products replaces the anchors, which move with the length, by fixed ones.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The signed overlap of the increments from `s` to `s + u` and from `r` to `r + v`. -/
def overlap (s u r v : ℝ) : ℝ := min (s + u) (r + v) - min (s + u) r - (min s (r + v) - min s r)

/-- The overlap of two increments with the same base does not depend on the base. -/
theorem overlap_self (s u v : ℝ) : overlap s u s v = min u v - min u 0 - min 0 v := by
  have h1 : min (s + u) s = s + min u 0 := by
    conv_lhs => rw [← add_zero s, add_assoc, zero_add, min_add_add_left]
  have h2 : min s (s + v) = s + min 0 v := by
    conv_lhs => rw [← add_zero s, add_assoc, zero_add, min_add_add_left]
  rw [overlap, min_add_add_left, h1, h2, min_self]
  ring

/-- Increments over separated intervals do not overlap. -/
theorem overlap_eq_zero {s u r v : ℝ} (h : s ≤ r) (hv : s ≤ r + v) (hu : s + u ≤ r)
    (huv : s + u ≤ r + v) : overlap s u r v = 0 := by
  rw [overlap, min_eq_left h, min_eq_left hv, min_eq_left hu, min_eq_left huv]
  ring

/-- The overlap is symmetric. -/
theorem overlap_comm (s u r v : ℝ) : overlap s u r v = overlap r v s u := by
  simp only [overlap, min_comm r, min_comm (r + v)]
  ring

/-- Increments around anchors at distance at least the window length do not overlap. -/
theorem overlap_eq_zero_of_separated {K s u r v : ℝ} (hu : -K ≤ u) (hu1 : u ≤ 1) (hv : -K ≤ v)
    (hv1 : v ≤ 1) (hK : 0 ≤ K) (h : K + 1 ≤ |s - r|) : overlap s u r v = 0 := by
  rcases le_total s r with hsr | hsr
  · rw [abs_of_nonpos (by linarith)] at h
    exact overlap_eq_zero hsr (by linarith) (by linarith) (by linarith)
  · rw [abs_of_nonneg (by linarith)] at h
    rw [overlap_comm]
    exact overlap_eq_zero hsr (by linarith) (by linarith) (by linarith)

/-- Inner products of increments of the long bridge. -/
theorem inner_pathVector_increments {N s u r v : ℝ} (hN : 0 < N) (hs : s ∈ Set.Icc 0 N)
    (hsu : s + u ∈ Set.Icc 0 N) (hr : r ∈ Set.Icc 0 N) (hrv : r + v ∈ Set.Icc 0 N) (x y : V) :
    ⟪pathVector N (s + u) x - pathVector N s x, pathVector N (r + v) y - pathVector N r y⟫ =
      2 * (overlap s u r v - u * v / N) * ⟪x, y⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_pathVector hN hsu hrv,
    inner_pathVector hN hsu hr, inner_pathVector hN hs hrv, inner_pathVector hN hs hr, overlap]
  field_simp
  ring

/-- Inner products of increments of the motion. -/
theorem inner_increment_increment {s u r v : ℝ} (hs : 0 ≤ s) (hsu : 0 ≤ s + u) (hr : 0 ≤ r)
    (hrv : 0 ≤ r + v) (x y : V) :
    ⟪increment (s + u) s x, increment (r + v) r y⟫ = 2 * overlap s u r v * ⟪x, y⟫ := by
  rw [inner_increment hsu hs hrv hr, overlap]

/-- The representing vector with a fixed anchor `s`, for an increment of length `u`. -/
def modelVector (N P s u : ℝ) (x : V) : TimeSpace V :=
  increment (s + u) s x -
    u • ((1 / N) • increment P 0 x + (√(N - P) / N) • increment (P + 1) P x)

/-- The vectors with fixed anchors have the inner products of increments of the long bridge. -/
theorem inner_modelVector {N P s u r v : ℝ} (hN : 0 < N) (hPN : P ≤ N) (hs : s ∈ Set.Icc 0 P)
    (hsu : s + u ∈ Set.Icc 0 P) (hr : r ∈ Set.Icc 0 P) (hrv : r + v ∈ Set.Icc 0 P) (x y : V) :
    ⟪modelVector N P s u x, modelVector N P r v y⟫ =
      2 * (overlap s u r v - u * v / N) * ⟪x, y⟫ := by
  have hP : 0 ≤ P := hs.1.trans hs.2
  have hsq : √(N - P) * √(N - P) = N - P := Real.mul_self_sqrt (by linarith)
  simp only [modelVector, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [inner_increment_increment hs.1 hsu.1 hr.1 hrv.1,
    inner_increment hsu.1 hs.1 hP le_rfl, inner_increment hsu.1 hs.1 (by linarith) hP,
    inner_increment hP le_rfl hrv.1 hr.1, inner_increment (by linarith) hP hrv.1 hr.1,
    inner_increment hP le_rfl hP le_rfl, inner_increment hP le_rfl (by linarith) hP,
    inner_increment (by linarith) hP hP le_rfl,
    inner_increment (by linarith) hP (by linarith) hP]
  simp only [min_eq_left hsu.2, min_eq_left hs.2, min_eq_right hrv.2, min_eq_right hr.2,
    min_eq_right hsu.1, min_eq_right hs.1, min_eq_left hrv.1, min_eq_left hr.1, min_self,
    min_eq_left (hsu.2.trans (by linarith : P ≤ P + 1)),
    min_eq_left (hs.2.trans (by linarith : P ≤ P + 1)),
    min_eq_right (hrv.2.trans (by linarith : P ≤ P + 1)),
    min_eq_right (hr.2.trans (by linarith : P ≤ P + 1)), min_eq_right hP, min_eq_left hP,
    min_eq_left (by linarith : P ≤ P + 1), min_eq_right (by linarith : P ≤ P + 1),
    min_eq_right (by linarith : 0 ≤ P + 1), min_eq_left (by linarith : 0 ≤ P + 1)]
  field_simp
  linear_combination (u * v * ⟪x, y⟫) * hsq

end HearingTetrahedra.BridgeGerm
