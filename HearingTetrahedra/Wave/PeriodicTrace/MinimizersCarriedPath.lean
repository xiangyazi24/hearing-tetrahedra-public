import HearingTetrahedra.Wave.ForbiddenArc.GridToRay
import Mathlib.Analysis.Calculus.MeanValue
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedGeometry

/-!
# Polygonal traversals of minimizing contact triangles

A periodic polygonal path is installed as a compressed ray by checking affine axial and
adjusted radial readings on small intervals. The lemmas in this file construct those charts for
one or two affine legs, including reflection and retracing at a contact.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity HearingTetrahedra.CompressedRays HearingTetrahedra.FourFacePaths
open HearingTetrahedra.Wave.ForbiddenArc
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Two affine formulas with the same value and slope at their common endpoint
give one affine reading on the union of their intervals. -/
theorem limitReading_of_affine_pair {f : ℝ → ℝ} {lo mid hi m : ℝ}
    (hlo : lo < mid) (hhi : mid < hi)
    (hleft : ∀ t ∈ Icc lo mid, f t = f mid + (t - mid) * m)
    (hright : ∀ t ∈ Icc mid hi, f t = f mid + (t - mid) * m) :
    LimitReading f lo hi := by
  intro k hk
  let t := lo + k * (hi - lo)
  have ht : t ∈ Icc lo hi := by
    refine ⟨?_, ?_⟩
    · dsimp [t]
      nlinarith [mul_nonneg hk.1 (sub_nonneg.mpr (hlo.trans hhi).le)]
    · have hk1 : k * (hi - lo) ≤ 1 * (hi - lo) :=
        mul_le_mul_of_nonneg_right hk.2 (sub_nonneg.mpr (hlo.trans hhi).le)
      dsimp [t]
      linarith
  have hfc : f hi = f mid + (hi - mid) * m := hright hi ⟨hhi.le, le_rfl⟩
  have hfl : f lo = f mid + (lo - mid) * m := hleft lo ⟨le_rfl, hlo.le⟩
  rw [hfc, hfl]
  by_cases htm : t ≤ mid
  · rw [hleft t ⟨ht.1, htm⟩]
    dsimp [t]
    field_simp [sub_ne_zero.mpr hlo.ne', sub_ne_zero.mpr hhi.ne']
    ring
  · have hmt : mid ≤ t := le_of_not_ge htm
    rw [hright t ⟨hmt, ht.2⟩]
    dsimp [t]
    field_simp [sub_ne_zero.mpr hlo.ne', sub_ne_zero.mpr hhi.ne']
    ring

/-- Local broken-line data at time `t`: on both sides of `t` the path is affine
with a unit velocity, and the two velocities have the same component along every
direction tangent to the faces through `x t`. -/
def ReflectsAt (v : Tet) (x : ℝ → Point) (t : ℝ) : Prop :=
  ∃ a b : Point, ∃ δ : ℝ, 0 < δ ∧ (∀ s ∈ Icc (t - δ) t, x s = x t + (s - t) • a) ∧
    (∀ s ∈ Icc t (t + δ), x s = x t + (s - t) • b) ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
    ∀ w ∈ tangent v (x t), ⟪w, a⟫ = ⟪w, b⟫

/-- A broken line with reflection data at every time is continuous. -/
theorem continuous_of_reflectsAt {v : Tet} {x : ℝ → Point} (h : ∀ t, ReflectsAt v x t) :
    Continuous x := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨a, b, δ, hδ, hl, hr, _⟩ := h t
  have line : ∀ c : Point, ContinuousAt (fun s : ℝ => x t + (s - t) • c) t := fun c => by
    fun_prop
  refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
  · refine (line a).continuousWithinAt.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [Icc_mem_nhdsLE (show t - δ < t by linarith)] with s hs
    exact hl s hs
  · refine (line b).continuousWithinAt.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [Icc_mem_nhdsGE (show t < t + δ by linarith)] with s hs
    exact hr s hs

/-- A broken line with unit velocities is 1-Lipschitz. -/
theorem norm_sub_le_of_reflectsAt {v : Tet} {x : ℝ → Point} (h : ∀ t, ReflectsAt v x t)
    (z u : ℝ) : ‖x z - x u‖ ≤ |z - u| := by
  have key : ∀ r s : ℝ, r ≤ s → ‖x s - x r‖ ≤ s - r := by
    intro r s hrs
    have hd : ∀ t : ℝ, ∃ b : Point, ‖b‖ = 1 ∧ HasDerivWithinAt x b (Ici t) t := by
      intro t
      obtain ⟨_, b, δ, hδ, _, hr, _, hb, _⟩ := h t
      refine ⟨b, hb, ?_⟩
      have line : HasDerivAt (fun s : ℝ => x t + (s - t) • b) b t := by
        simpa using (((hasDerivAt_id t).sub_const t).smul_const b).const_add (x t)
      refine line.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [Icc_mem_nhdsGE (show t < t + δ by linarith)] with s hs
      exact hr s hs
    choose d hd1 hd2 using hd
    have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := x) (f' := d) (a := r) (b := s)
      (C := 1) (continuous_of_reflectsAt h).continuousOn (fun t _ => hd2 t)
      (fun t _ => (hd1 t).le) s ⟨hrs, le_rfl⟩
    simpa using this
  rcases le_total u z with huz | hzu
  · rw [abs_of_nonneg (sub_nonneg.mpr huz)]
    exact key u z huz
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hzu)]
    exact key z u hzu

/-- The chart of a broken line about a time with reflection data. -/
theorem nonempty_observedContact_of_reflectsAt {v : Tet} {x : ℝ → Point}
    (h : ∀ t, ReflectsAt v x t) (t : ℝ) : Nonempty (ObservedContact v univ x t) := by
  obtain ⟨a, b, δ, hδ, hl, hr, ha, hb, htan⟩ := h t
  have hlo : t - δ < t := by linarith
  have hhi : t < t + δ := by linarith
  refine ⟨{
    lo := t - δ
    hi := t + δ
    nontrivial := by linarith
    anchor := ⟨hlo.le, hhi.le⟩
    within := subset_univ _
    radius := δ
    positive := hδ
    covers := fun u _ hu => ⟨by linarith [(abs_lt.mp hu).1], by linarith [(abs_lt.mp hu).2]⟩
    origin := x t
    offset := by simp
    axial := fun w hw => ?_
    radial := ?_
    short := fun z _ u _ => ?_ }⟩
  · refine limitReading_of_affine_pair (mid := t) (m := ⟪w, a⟫) hlo hhi (fun s hs => ?_)
      (fun s hs => ?_)
    · rw [hl s hs, inner_add_right, real_inner_smul_right]
    · rw [hr s hs, inner_add_right, real_inner_smul_right, htan w hw]
  · have side : ∀ c : Point, ‖c‖ = 1 → ∀ s : ℝ, x s = x t + (s - t) • c →
        ‖x s - x t‖ ^ 2 - s ^ 2 = ‖x t - x t‖ ^ 2 - t ^ 2 + (s - t) * (-2 * t) := by
      intro c hc s hs
      rw [hs, add_sub_cancel_left, norm_smul, hc, mul_one, Real.norm_eq_abs, sq_abs, sub_self,
        norm_zero]
      ring
    exact limitReading_of_affine_pair (mid := t) (m := -2 * t) hlo hhi
      (fun s hs => side a ha s (hl s hs)) (fun s hs => side b hb s (hr s hs))
  · have hn := norm_sub_le_of_reflectsAt h z u
    calc ‖x z - x u‖ ^ 2 ≤ |z - u| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = (z - u) ^ 2 := sq_abs _

/-- A periodic broken line in the tetrahedron, with unit velocities obeying the
reflection law at every time, is a normalized periodic ray. -/
theorem exists_periodicRay_of_reflectsAt {v : Tet} {x : ℝ → Point} {L : ℝ}
    (inside : ∀ t, Inside v (x t)) (period : Function.Periodic x L)
    (h : ∀ t, ReflectsAt v x t) : ∃ y : Path, ⇑y = x ∧ PeriodicRay v L y := by
  have charts : ∀ t : ℝ, ObservedContact v univ x t := fun t =>
    Classical.choice (nonempty_observedContact_of_reflectsAt h t)
  have hn := normalized_covariant_of_grid_readings inside charts period
  exact ⟨⟨x, continuous_of_reflectsAt h⟩, rfl, limitRay v univ x inside, hn.1, hn.2, fun _ => rfl⟩

end HearingTetrahedra.Wave.PeriodicTrace
