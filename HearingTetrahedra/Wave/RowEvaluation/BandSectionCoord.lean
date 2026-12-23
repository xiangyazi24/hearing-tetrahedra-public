import HearingTetrahedra.Wave.RowEvaluation.BandDevelopment
import HearingTetrahedra.Wave.RowEvaluation.BandSectionGerm

/-!
# The coordinates of an end section along a member

In the window of an end section the members near the end are translates of the end member. So the
coordinates of the section are, up to the time of the section and whole periods, the time and the
distance from the end. An end section gives the data of an end of the strip.
-/

noncomputable section

open Filter Function Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology ContDiff

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {κ : Type*} {L width : ℝ} {z : κ → ℝ → Path}
  {i : κ} {top : Bool} {T τ r₀ c η₀ : ℝ} {X : RaySection v L} {P : SectionProfile}
  {inner outer : ℝ}

/-- The direction of the transverse coordinate at an end of the band. -/
def endSign (top : Bool) : ℝ := if top then -1 else 1

/-- The distance from an end is affine. -/
theorem endDistance_add (width : ℝ) (top : Bool) (Y a : ℝ) :
    endDistance width top (Y + a) = endDistance width top Y + endSign top * a := by
  cases top
  · simp [endDistance, endSign]
  · simp only [endDistance, endSign, if_true]
    ring

/-- The position of a member in the window of a section. -/
theorem EndPlace.position (hz : DirectedBand v L width z)
    (h : EndPlace v L width z i top T τ r₀ c η₀ X P inner outer) {Y : ℝ} (hY : Y ∈ Icc 0 width)
    (hYe : |Y - bandEnd width top| ≤ τ) {t : ℝ} {k : ℤ} (hk : |t - T - k * L| ≤ τ) :
    z i Y t = P.origin + (t - T - k * L) • P.frame 0 + endDistance width top Y • P.frame 1 ∧
      ∀ l, 0 < bary v l (z i Y t) := by
  have h1 := h.window Y hY hYe (t - T - k * L) (abs_le.mp hk)
  have h2 : z i Y (T + (t - T - k * L)) = z i Y t := by
    rw [show T + (t - T - k * L) = t - k * L by ring]
    exact (PeriodicRay.periodic (hz.rays_mem i Y hY)).sub_int_mul_eq k
  rwa [h2, ← endDistance_eq_abs hY] at h1

/-- The velocity of a member in the window of a section. -/
theorem EndPlace.leaves (hz : DirectedBand v L width z)
    (h : EndPlace v L width z i top T τ r₀ c η₀ X P inner outer) {Y S : ℝ} (hY : Y ∈ Icc 0 width)
    (hYe : |Y - bandEnd width top| ≤ τ) {t : ℝ} {k : ℤ} (hk : |S + t - T - k * L| < τ) :
    Leaves (timeShift (z i Y) S) t (P.frame 0) := by
  refine ⟨P.frame.orthonormal.1 0, τ - |S + t - T - k * L|, sub_pos.mpr hk, fun s hs => ?_⟩
  have h1 := (h.position hz hY hYe hk.le).1
  have h2 := (h.position hz hY hYe (t := S + t + s) (k := k) (by
    rw [show S + t + s - T - k * L = (S + t - T - k * L) + s by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hs.1]
    linarith [hs.2])).1
  rw [timeShift_apply, timeShift_apply, show t + s + S = S + t + s by ring, add_comm t S, h1, h2]
  module

/-- The transverse vector of a member in the window of a section. -/
theorem EndPlace.transverse (hz : DirectedBand v L width z)
    (h : EndPlace v L width z i top T τ r₀ c η₀ X P inner outer) {Y S : ℝ} (hY : Y ∈ Ioo 0 width)
    (hYe : |Y - bandEnd width top| < τ) {t : ℝ} {k : ℤ} (hk : |S + t - T - k * L| ≤ τ) {n : Point}
    (hn : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      timeShift (z i (Y + β)) S t = timeShift (z i Y) S t + β • n) :
    n = endSign top • P.frame 1 := by
  have hsmall : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      β ∈ Ioo 0 (min (width - Y) (τ - |Y - bandEnd width top|)) :=
    Ioo_mem_nhdsGT (lt_min (by linarith [hY.2]) (sub_pos.mpr hYe))
  obtain ⟨β, h1, hβ⟩ := (hn.and hsmall).exists
  have hβ1 := hβ.2.trans_le (min_le_left _ _)
  have hβ2 := hβ.2.trans_le (min_le_right _ _)
  have h2 := (h.position hz ⟨hY.1.le, hY.2.le⟩ hYe.le hk).1
  have h3 := (h.position hz (Y := Y + β) ⟨by linarith [hY.1, hβ.1], by linarith⟩ (by
    rw [show Y + β - bandEnd width top = (Y - bandEnd width top) + β by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hβ.1]
    linarith) hk).1
  rw [timeShift_apply, timeShift_apply, add_comm t S, h2, h3, endDistance_add] at h1
  have h4 : β • n = β • (endSign top • P.frame 1) := by
    rw [add_smul, ← add_assoc, add_right_inj] at h1
    rw [← h1, smul_smul, mul_comm]
  exact smul_right_injective Point hβ.1.ne' h4

/-- The first coordinate of a section at a point near a member in the window. -/
theorem EndPlace.along_eq (hz : DirectedBand v L width z)
    (h : EndPlace v L width z i top T τ r₀ c η₀ X P inner outer) {Y : ℝ} (hY : Y ∈ Icc 0 width)
    (hYe : |Y - bandEnd width top| ≤ τ) {t : ℝ} {k : ℤ} (hk : |t - T - k * L| ≤ τ) (x : Point) :
    P.along x = t + ⟪x - z i Y t, P.frame 0⟫ - T - k * L := by
  have h1 := (h.position hz hY hYe hk).1
  have h2 : x - P.origin = (x - z i Y t) + (t - T - k * L) • P.frame 0 +
      endDistance width top Y • P.frame 1 := by
    rw [h1]
    module
  have h00 : ⟪P.frame 0, P.frame 0⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, P.frame.orthonormal.1 0]
    norm_num
  have h10 : ⟪P.frame 1, P.frame 0⟫ = (0 : ℝ) := P.frame.orthonormal.2 (by decide)
  rw [SectionProfile.along, h2, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, h00, h10]
  ring

/-- The second coordinate of a section at a point near a member in the window. -/
theorem EndPlace.across_eq (hz : DirectedBand v L width z)
    (h : EndPlace v L width z i top T τ r₀ c η₀ X P inner outer) {Y : ℝ} (hY : Y ∈ Icc 0 width)
    (hYe : |Y - bandEnd width top| ≤ τ) {t : ℝ} {k : ℤ} (hk : |t - T - k * L| ≤ τ) (x : Point) :
    P.across x = endDistance width top Y + ⟪x - z i Y t, P.frame 1⟫ := by
  have h1 := (h.position hz hY hYe hk).1
  have h2 : x - P.origin = (x - z i Y t) + (t - T - k * L) • P.frame 0 +
      endDistance width top Y • P.frame 1 := by
    rw [h1]
    module
  have h11 : ⟪P.frame 1, P.frame 1⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, P.frame.orthonormal.1 1]
    norm_num
  have h01 : ⟪P.frame 0, P.frame 1⟫ = (0 : ℝ) := P.frame.orthonormal.2 (by decide)
  rw [SectionProfile.across, h2, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, h11, h01]
  ring

/-- The transverse support of an end section is positive. -/
theorem EndPlace.inner_lt_size (h : EndPlace v L width z i top T τ r₀ c η₀ X P inner outer) :
    inner < c := h.profile.inner_lt.trans h.small

/-- **The end of the strip given by an end section.** -/
def EndPlace.stripEnd (h : EndPlace v L width z i top T τ r₀ c η₀ X P inner outer)
    (hc : 2 * c ≤ width) : StripEnd width where
  step := P.stepAt h.flat.smooth_step h.step.choose_spec.2.1 h.step.choose_spec.2.2 T
  profile := P.profile
  top := top
  inner := inner
  outer := outer
  continuous := h.flat.smooth_profile.continuous
  inner_pos := h.profile.inner_pos
  outer_le := by linarith [h.small, h.inner_lt_size]
  one := h.profile.one
  zero := h.profile.zero

/-- The step of the end of the strip. -/
theorem EndPlace.stripEnd_step (h : EndPlace v L width z i top T τ r₀ c η₀ X P inner outer)
    (hc : 2 * c ≤ width) : (∀ x, (h.stripEnd hc).step.value x = P.step (x - T)) ∧
      T - c ≤ (h.stripEnd hc).step.left ∧ (h.stripEnd hc).step.right ≤ T + c := by
  have h1 := h.step.choose_spec.1
  refine ⟨fun x => rfl, ?_, ?_⟩
  · change T - c ≤ T - h.step.choose
    linarith
  · change T + h.step.choose ≤ T + c
    linarith

/-- **Near the ends of the strip the two sections fill the period.** If all transverse coordinates
are in the plateau of one end and outside the support of the other, then the weights of the two
ends add up to one. -/
theorem sum_stripEnds_eq_one {m : ℕ} (hL : 0 < L) (F : Bool → StripEnd width)
    (a V : Fin (m + 1) → ℝ) (b : Bool) (hb : ∀ j, (F b).profile ((F b).across (V j)) = 1)
    (hb' : ∀ j, (F (!b)).profile ((F (!b)).across (V j)) = 0) :
    ∑ d, ∑ j : Fin (m + 1), periodizedIncrement (F d).step L (a j)
      (if j = Fin.last m then a 0 + L else a (j + 1)) 0 *
        (F d).profile ((F d).across (V j)) = 1 := by
  have h1 : ∑ d, ∑ j : Fin (m + 1), periodizedIncrement (F d).step L (a j)
      (if j = Fin.last m then a 0 + L else a (j + 1)) 0 *
        (F d).profile ((F d).across (V j)) =
      ∑ j : Fin (m + 1), periodizedIncrement (F b).step L (a j)
        (if j = Fin.last m then a 0 + L else a (j + 1)) 0 := by
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun d _ hd => ?_]
    · exact Finset.sum_congr rfl fun j _ => by rw [hb j, mul_one]
    · have h2 : d = !b := by cases d <;> cases b <;> simp_all
      subst h2
      exact Finset.sum_eq_zero fun j _ => by rw [hb' j, mul_zero]
  rw [h1, sum_periodizedIncrement_cycle _ hL]

end HearingTetrahedra.Wave.RowEvaluation
