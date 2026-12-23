import HearingTetrahedra.Wave.RowEvaluation.BandFamily
import HearingTetrahedra.Wave.RowEvaluation.BandSectionStep
import HearingTetrahedra.Wave.RowEvaluation.SectionRemainderGerm

/-!
# End sections of a band and their weights near the tuples of the members

An end section lies on a straight piece of the member at one end of a directed family. Its
realized weight at a mark is, near a tuple of a member, the law of the delays times the flat
weight of the section if the member stays close to the end member from this mark on, and zero
otherwise. In real coordinates the flat weight is the increment of the step, summed over the
periods, times the transverse profile.
-/

noncomputable section

open Filter Function Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology ContDiff

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {κ : Type*} {L width : ℝ} {z : κ → ℝ → Path}

/-- The parameter of an end of the band. -/
def bandEnd (width : ℝ) (top : Bool) : ℝ := if top then width else 0

/-- The distance from an end of the band. -/
def endDistance (width : ℝ) (top : Bool) (Y : ℝ) : ℝ := if top then width - Y else Y

/-- Inside the band the distance is the absolute value of the difference. -/
theorem endDistance_eq_abs {top : Bool} {Y : ℝ} (hY : Y ∈ Icc 0 width) :
    endDistance width top Y = |Y - bandEnd width top| := by
  cases top
  · simp [endDistance, bandEnd, abs_of_nonneg hY.1]
  · simp only [endDistance, bandEnd, if_true]
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hY.2])]

/-- The distance from an end is Lipschitz. -/
theorem abs_endDistance_sub (top : Bool) (Y V : ℝ) :
    |endDistance width top V - endDistance width top Y| = |V - Y| := by
  cases top
  · simp [endDistance]
  · simp only [endDistance, if_true]
    rw [abs_sub_comm V Y]
    congr 1
    ring

/-- **The place of an end section.** The section is flat, small and tight about the member of the
family `i` at one end, started at the time `T`, and near this time the members near the end are
translates of the end member along the second vector of the section. -/
structure EndPlace (v : Fin 4 → Point) (L width : ℝ) (z : κ → ℝ → Path) (i : κ) (top : Bool)
    (T τ r₀ c η₀ : ℝ) (X : RaySection v L) (P : SectionProfile) (inner outer : ℝ) : Prop where
  /-- The section is flat. -/
  flat : FlatSection v L η₀ X P
  /-- The transverse profile is an end profile. -/
  profile : EndProfile P inner outer
  /-- The transverse support is small. -/
  small : outer < c
  /-- The step goes from zero to one close to the origin. -/
  step : ∃ ℓ : ℝ, ℓ ≤ c ∧ (∀ s ≤ -ℓ, P.step s = 0) ∧ ∀ s, ℓ ≤ s → P.step s = 1
  /-- The section is tight about the end member. -/
  tight : TightSection X P (timeShift (z i (bandEnd width top)) T) η₀ r₀ r₀
  /-- The straight window. -/
  window : ∀ s ∈ Icc 0 width, |s - bandEnd width top| ≤ τ → ∀ t ∈ Icc (-τ) τ,
    z i s (T + t) = P.origin + t • P.frame 0 + |s - bandEnd width top| • P.frame 1 ∧
      ∀ k, 0 < bary v k (z i s (T + t))

/-- **The scales of the end sections.** Members that stay within `r₀` of an end member have
parameters and phases within `ρ` of it, and members with parameter and phase within `4 c` of it
stay within `r₀`. -/
structure SectionScale (L width : ℝ) (z : κ → ℝ → Path) (T : κ × Bool → ℝ) (τ r₀ c ρ : ℝ) :
    Prop where
  /-- The size of the sections is positive. -/
  size_pos : 0 < c
  /-- The bound for the parameters is positive. -/
  bound_pos : 0 < ρ
  /-- The bounds are small against the window. -/
  fine : ρ + 4 * c ≤ τ
  /-- The window is short against the period. -/
  short : 4 * τ ≤ L
  /-- The window is short against the width. -/
  thin : 4 * τ ≤ width
  /-- Close members have close parameters. -/
  close : ∀ i j, ∀ s ∈ Icc 0 width, ∀ s' ∈ Icc 0 width, ∀ φ φ' : ℝ,
    (∀ t ∈ Icc 0 L, dist (z i s (φ + t)) (z j s' (φ' + t)) ≤ r₀) →
      i = j ∧ |s - s'| ≤ ρ ∧ ∃ k : ℤ, |φ - φ' - k * L| ≤ ρ
  /-- Members with close parameters are close. -/
  reach : ∀ (i : κ) (top : Bool), ∀ s ∈ Icc 0 width, |s - bandEnd width top| ≤ 4 * c →
    ∀ φ : ℝ, |φ| ≤ 4 * c → ∀ t, dist (z i s (T (i, top) + φ + t))
      (z i (bandEnd width top) (T (i, top) + t)) ≤ r₀

/-- The member with parameter `Y` of the family `i`, started at the time `A₀`, stays close to the
end member of a section for one period. -/
def StaysClose (L width : ℝ) (z : κ → ℝ → Path) (T : κ × Bool → ℝ) (r₀ : ℝ) (α : κ × Bool)
    (i : κ) (Y A₀ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, dist (z i Y (A₀ + t)) (z α.1 (bandEnd width α.2) (T α + t)) ≤ r₀

theorem bandEnd_mem (h : 0 ≤ width) (top : Bool) : bandEnd width top ∈ Icc 0 width := by
  cases top
  · simpa [bandEnd] using h
  · simpa [bandEnd] using h

variable {T : κ × Bool → ℝ} {τ r₀ c η₀ ρ : ℝ} {X : RaySection v L} {P : SectionProfile}
  {inner outer : ℝ}

open Classical in
/-- **The flat weight in real coordinates.** -/
theorem EndPlace.weight_eq_increment (hz : DirectedBand v L width z)
    (hS : SectionScale L width z T τ r₀ c ρ) {α : κ × Bool}
    (h : EndPlace v L width z α.1 α.2 (T α) τ r₀ c η₀ X P inner outer) {H : StepProfile}
    (hH : ∀ x, H.value x = P.step (x - T α)) (hl : T α - c ≤ H.left) (hr : H.right ≤ T α + c)
    {i : κ} {Y A₀ B₀ : ℝ} (hY : Y ∈ Icc 0 width) (h0 : 0 ≤ B₀ - A₀) (h1 : B₀ - A₀ ≤ c)
    {A B V : ℝ} (hA : |A - A₀| ≤ c) (hB : |B - B₀| ≤ c) (hV : |V - Y| ≤ c) {x x' : Point}
    (hcoord : i = α.1 → |Y - bandEnd width α.2| ≤ ρ → ∀ k : ℤ, |A₀ - T α - k * L| ≤ ρ →
      P.along x = A - T α - k * L ∧ P.along x' = B - T α - k * L ∧
        P.across x = endDistance width α.2 V) :
    (if StaysClose L width z T r₀ α i Y A₀ then P.weight (x, x') else 0) =
      if i = α.1 then
        periodizedIncrement H L A B 0 * P.profile (endDistance width α.2 V) else 0 := by
  have hc := hS.size_pos
  have hL : 0 < L := by linarith [hS.short, hS.fine, hS.bound_pos]
  have hE := bandEnd_mem hz.width_pos.le α.2
  by_cases hcl : StaysClose L width z T r₀ α i Y A₀
  · obtain ⟨hi, hYe, k, hk⟩ := hS.close i α.1 Y hY _ hE A₀ (T α) hcl
    obtain ⟨h2, h3, h4⟩ := hcoord hi hYe k hk
    rw [if_pos hcl, if_pos hi, SectionProfile.weight, h2, h3, h4,
      periodizedIncrement_eq_of_near hL hl hr hA hB h0 h1
        (by linarith [hS.fine, hS.short, hS.bound_pos]) hk, hH, hH, mul_comm]
    congr 3 <;> ring
  · rw [if_neg hcl]
    by_cases hi : i = α.1
    swap
    · rw [if_neg hi]
    rw [if_pos hi]
    by_cases hYe : |Y - bandEnd width α.2| ≤ 4 * c
    · rw [periodizedIncrement_eq_zero_of_far hl hr hA hB h0 h1 fun r => ?_, zero_mul]
      by_contra hr'
      refine hcl fun t _ => ?_
      have h2 := hS.reach α.1 α.2 Y hY hYe (A₀ + r * L - T α) (not_le.mp hr').le t
      rw [show T (α.1, α.2) + (A₀ + r * L - T α) + t = A₀ + t + r * L by ring] at h2
      have h3 : z α.1 Y (A₀ + t + r * L) = z α.1 Y (A₀ + t) :=
        (PeriodicRay.periodic (hz.rays_mem α.1 Y hY)).int_mul r _
      rw [h3] at h2
      rw [hi]
      exact h2
    · rw [h.profile.zero _ ?_, mul_zero]
      have h2 := abs_endDistance_sub (width := width) α.2 Y V
      have h3 := endDistance_eq_abs (top := α.2) hY
      have h4 := abs_sub_abs_le_abs_sub (endDistance width α.2 Y) (endDistance width α.2 V)
      rw [abs_sub_comm, h2] at h4
      rw [h3, abs_abs] at h4
      linarith [h.small, not_le.mp hYe]

open Classical in
/-- **The realized weight of an end section near a tuple of a member.** -/
theorem EndPlace.realized_germ {m : ℕ} (hz : DirectedBand v L width z) {α : κ × Bool}
    (h : EndPlace v L width z α.1 α.2 (T α) τ r₀ c η₀ X P inner outer)
    {θ : (Fin (m + 2) → ℝ) → ℝ} {ε : ℝ} {j : Fin (m + 2)} {w : MarkedPoint (m + 1) → ℝ}
    (hw : X.Realizes ε (rotatedLaw θ j) w) {i : κ} {Y : ℝ} (hY : Y ∈ Icc 0 width) (S : ℝ)
    {t : Fin (m + 2) → ℝ} (hL : ∑ j, t j = L) (ht : t j ∈ Icc 0 η₀) :
    ∀ᶠ u in 𝓝 ((fun l => timeShift (z i Y) S (markTime t l), t) : MarkedPoint (m + 1)),
      w (rotate j u) = if StaysClose L width z T r₀ α i Y (S + markTime t j) then
        θ u.2 * P.weight (u.1 j, u.1 (j + 1)) else 0 := by
  set y := timeShift (z i Y) S with hy
  set ζ : MarkedPoint (m + 1) := (fun l => y (markTime t l), t) with hζ
  have hyr : y ∈ rays v L := periodicRay_shiftPath (hz.rays_mem i Y hY) S
  have hvis : PeriodicTrace.Visits y ζ := fun _ => rfl
  have hper : Function.Periodic y (∑ l, ζ.2 l) := by
    change Function.Periodic y (∑ l, t l)
    rw [hL]
    exact PeriodicRay.periodic hyr
  have hvr := visits_rotate hper hvis j
  set y' := timeShift y (markTime t j) with hy'
  have hray : y' ∈ rays v L := periodicRay_shiftPath hyr _
  have htot : ∑ l, (rotate j ζ).2 l = L := by
    rw [← hL]
    exact Equiv.sum_comp (Equiv.addRight j) t
  have hcont : Continuous (rotate (m := m + 1) j) := by
    unfold rotate
    fun_prop
  have hyval (s : ℝ) : y' s = z i Y (S + markTime t j + s) := by
    rw [hy', hy, timeShift_apply, timeShift_apply]
    congr 1
    ring
  -- the first two marks after the rotation
  have hm0 : ζ.1 j = y' 0 := by
    rw [hy', timeShift_apply, zero_add]
  have hm1 : ζ.1 (j + 1) = y' (t j) := by
    have h2 := hvr 1
    have h3 : markTime (rotate j ζ).2 1 = t j := by
      have h4 := markTime_succ (rotate j ζ).2 (0 : Fin (m + 1))
      have h5 : markTime (rotate j ζ).2 (0 : Fin (m + 1)).castSucc = 0 := by
        have h6 : Finset.Iio ((0 : Fin (m + 1)).castSucc) = ∅ := by
          ext i
          simp
        unfold markTime
        rw [h6, Finset.sum_empty]
      rw [h5, zero_add, Fin.succ_zero_eq_one] at h4
      rw [h4]
      change t (0 + j) = t j
      rw [zero_add]
    rw [h3] at h2
    rw [← h2, add_comm j]
    rfl
  have hpair : Continuous fun u : MarkedPoint (m + 1) => (u.1 j, u.1 (j + 1)) := by fun_prop
  have hvanish (hno : (y' 0, y' (t j)) ∉ tsupport P.weight) :
      ∀ᶠ u in 𝓝 ζ, P.weight (u.1 j, u.1 (j + 1)) = 0 := by
    refine hpair.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp ?_)
    change (ζ.1 j, ζ.1 (j + 1)) ∉ tsupport P.weight
    rw [hm0, hm1]
    exact hno
  have hlaw (u : MarkedPoint (m + 1)) : rotatedLaw θ j (rotate j u).2 = θ u.2 := by
    change θ (fun i => u.2 (i - j + j)) = θ u.2
    simp only [sub_add_cancel]
  have hfirst (u : MarkedPoint (m + 1)) : firstTwo (rotate j u) = (u.1 j, u.1 (j + 1)) := by
    change (u.1 (0 + j), u.1 (1 + j)) = _
    rw [zero_add, add_comm 1 j]
  -- closeness to the end member
  have hclose_iff : StaysClose L width z T r₀ α i Y (S + markTime t j) ↔
      ∀ s ∈ Icc 0 L, dist (y' s) (timeShift (z α.1 (bandEnd width α.2)) (T α) s) ≤ r₀ := by
    refine forall₂_congr fun s _ => ?_
    rw [hyval, timeShift_apply, add_comm s]
  by_cases hp : y' ∈ X.passing
  · have h2 := hcont.continuousAt.eventually (hw.passing _ _ hp hvr htot)
    have h3 : ∀ᶠ u in 𝓝 ζ, X.base (u.1 j, u.1 (j + 1)) = P.weight (u.1 j, u.1 (j + 1)) := by
      have h4 := h.flat.germ y' hp (t j) ht
      rw [← hm0, ← hm1] at h4
      exact hpair.continuousAt.eventually h4
    by_cases hcl : StaysClose L width z T r₀ α i Y (S + markTime t j)
    · filter_upwards [h2, h3] with u h5 h6
      rw [if_pos hcl, h5, hlaw, hfirst, h6]
    · have h4 : (y' 0, y' (t j)) ∉ tsupport P.weight := fun hmem =>
        hcl (hclose_iff.mpr (h.tight.near y' hp (t j) ht hmem))
      filter_upwards [h2, h3, hvanish h4] with u h5 h6 h7
      rw [if_neg hcl, h5, hlaw, hfirst, h6, h7, mul_zero]
  · have ho := (X.cover hray).resolve_left hp
    have h2 := hcont.continuousAt.eventually (hw.other _ _ ho hvr htot)
    by_cases hcl : StaysClose L width z T r₀ α i Y (S + markTime t j)
    · have h4 := h.tight.full y' ho (hclose_iff.mp hcl) (t j) ht
      filter_upwards [h2, hvanish h4] with u h5 h7
      rw [if_pos hcl, h5, h7, mul_zero, Pi.zero_apply]
    · filter_upwards [h2] with u h5
      rw [if_neg hcl, h5, Pi.zero_apply]

end HearingTetrahedra.Wave.RowEvaluation
