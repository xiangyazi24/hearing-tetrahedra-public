import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedPath
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedFermat
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The unit-speed traversal of a contact triangle

The closed triangle run at unit speed is a periodic broken line. When its corners obey the
reflection law it is a normalized periodic ray. The middle leg may be collapsed, which gives the
retraced traversals.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.CompressedRays
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- The time spent on a leg of length `a` by time `s` after entering it. -/
def ramp (a s : ℝ) : ℝ := max 0 (min s a)

/-- No time is spent before a leg is entered. -/
theorem ramp_before {a s : ℝ} (h : s ≤ 0) : ramp a s = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

/-- Inside a leg the elapsed time is the whole time. -/
theorem ramp_within {a s : ℝ} (h0 : 0 ≤ s) (h : s ≤ a) : ramp a s = s := by
  rw [ramp, min_eq_left h, max_eq_right h0]

/-- After a leg is left the elapsed time is its length. -/
theorem ramp_after {a s : ℝ} (ha : 0 ≤ a) (h : a ≤ s) : ramp a s = a := by
  rw [ramp, min_eq_right h, max_eq_right ha]

/-- The closed triangle `P₀ P₁ P₂` at unit speed, on one period. -/
def loop (P₀ P₁ P₂ : Point) (s : ℝ) : Point :=
  P₀ + ramp (dist P₀ P₁) s • legDir P₀ P₁ +
    ramp (dist P₁ P₂) (s - dist P₀ P₁) • legDir P₁ P₂ +
    ramp (dist P₂ P₀) (s - dist P₀ P₁ - dist P₁ P₂) • legDir P₂ P₀

/-- The first leg of the traversal. -/
theorem loop_first {P₀ P₁ P₂ : Point} {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ dist P₀ P₁) :
    loop P₀ P₁ P₂ s = P₀ + s • legDir P₀ P₁ := by
  have h1 : s - dist P₀ P₁ ≤ 0 := by linarith
  have h2 : s - dist P₀ P₁ - dist P₁ P₂ ≤ 0 := by
    linarith [dist_nonneg (x := P₁) (y := P₂)]
  rw [loop, ramp_within h0 h, ramp_before h1, ramp_before h2, zero_smul, zero_smul, add_zero,
    add_zero]

/-- The second leg of the traversal. -/
theorem loop_second {P₀ P₁ P₂ : Point} {s : ℝ} (h0 : dist P₀ P₁ ≤ s)
    (h : s ≤ dist P₀ P₁ + dist P₁ P₂) :
    loop P₀ P₁ P₂ s = P₁ + (s - dist P₀ P₁) • legDir P₁ P₂ := by
  have h1 : 0 ≤ s - dist P₀ P₁ := by linarith
  have h2 : s - dist P₀ P₁ ≤ dist P₁ P₂ := by linarith
  have h3 : s - dist P₀ P₁ - dist P₁ P₂ ≤ 0 := by linarith
  rw [loop, ramp_after dist_nonneg h0, ramp_within h1 h2, ramp_before h3, zero_smul, add_zero,
    dist_smul_legDir, add_sub_cancel]

/-- The third leg of the traversal. -/
theorem loop_third {P₀ P₁ P₂ : Point} {s : ℝ} (h0 : dist P₀ P₁ + dist P₁ P₂ ≤ s)
    (h : s ≤ dist P₀ P₁ + dist P₁ P₂ + dist P₂ P₀) :
    loop P₀ P₁ P₂ s = P₂ + (s - dist P₀ P₁ - dist P₁ P₂) • legDir P₂ P₀ := by
  have h1 : dist P₀ P₁ ≤ s := by linarith [dist_nonneg (x := P₁) (y := P₂)]
  have h2 : dist P₁ P₂ ≤ s - dist P₀ P₁ := by linarith
  have h3 : 0 ≤ s - dist P₀ P₁ - dist P₁ P₂ := by linarith
  have h4 : s - dist P₀ P₁ - dist P₁ P₂ ≤ dist P₂ P₀ := by linarith
  rw [loop, ramp_after dist_nonneg h1, ramp_after dist_nonneg h2, ramp_within h3 h4,
    dist_smul_legDir, dist_smul_legDir, add_sub_cancel, add_sub_cancel]

/-- A point reached along a leg between two points of the tetrahedron is in it. -/
theorem inside_leg {v : Face → Point} {p q : Point} (hp : Inside v p) (hq : Inside v q) {s : ℝ}
    (h0 : 0 ≤ s) (h : s ≤ dist p q) : Inside v (p + s • legDir p q) := by
  by_cases hpq : p = q
  · simpa [hpq, legDir] using hq
  have hd : 0 < dist p q := dist_pos.mpr hpq
  have hk0 : 0 ≤ s / dist p q := div_nonneg h0 hd.le
  have hk1 : s / dist p q ≤ 1 := (div_le_one hd).mpr h
  have he : p + s • legDir p q = (1 - s / dist p q) • p + (s / dist p q) • q := by
    have hs : s • legDir p q = (s / dist p q) • (q - p) := by
      rw [← dist_smul_legDir p q, smul_smul, div_mul_cancel₀ s hd.ne']
    rw [hs]
    module
  intro i
  rw [he, OrbitCover.bary_combination i p q (sub_add_cancel 1 _)]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hk1) (hp i)) (mul_nonneg hk0 (hq i))

/-- Two points of one straight piece differ by the elapsed time times its direction. -/
private theorem piece {x : ℝ → Point} {P d : Point} {τ s t : ℝ} (hs : x s = P + (s - τ) • d)
    (ht : x t = P + (t - τ) • d) : x s = x t + (s - t) • d := by
  rw [hs, ht]
  module

/-- The periodic traversal of a triangle whose first and third legs are not
collapsed, and whose corners obey the reflection law, is a periodic ray which
visits the corners in order. -/
theorem exists_ray_of_reflection {v : Face → Point} {P₀ P₁ P₂ : Point} {L : ℝ}
    (hL : dist P₀ P₁ + dist P₁ P₂ + dist P₂ P₀ = L)
    (in₀ : Inside v P₀) (in₁ : Inside v P₁) (in₂ : Inside v P₂)
    (h01 : P₀ ≠ P₁) (h20 : P₂ ≠ P₀)
    (r₀ : ∀ w ∈ tangent v P₀, ⟪w, legDir P₂ P₀⟫ = ⟪w, legDir P₀ P₁⟫)
    (r₁ : P₁ ≠ P₂ → ∀ w ∈ tangent v P₁, ⟪w, legDir P₀ P₁⟫ = ⟪w, legDir P₁ P₂⟫)
    (r₂ : P₁ ≠ P₂ → ∀ w ∈ tangent v P₂, ⟪w, legDir P₁ P₂⟫ = ⟪w, legDir P₂ P₀⟫)
    (r : P₁ = P₂ → ∀ w ∈ tangent v P₁, ⟪w, legDir P₀ P₁⟫ = ⟪w, legDir P₂ P₀⟫) :
    ∃ y : Path, PeriodicRay v L y ∧ OrderedVisits y L (P₀, P₁, P₂) := by
  have ha : 0 < dist P₀ P₁ := dist_pos.mpr h01
  have hc : 0 < dist P₂ P₀ := dist_pos.mpr h20
  have hb : 0 ≤ dist P₁ P₂ := dist_nonneg
  have hL0 : 0 < L := by linarith
  let x : ℝ → Point := fun s => loop P₀ P₁ P₂ (toIcoMod hL0 0 s)
  have period : Function.Periodic x L := fun s =>
    congrArg (loop P₀ P₁ P₂) (toIcoMod_periodic hL0 0 s)
  have base : ∀ s, 0 ≤ s → s < L → x s = loop P₀ P₁ P₂ s := fun s h0 h1 =>
    congrArg (loop P₀ P₁ P₂) ((toIcoMod_eq_self hL0).mpr ⟨h0, by rwa [zero_add]⟩)
  have on : ∀ s, 0 ≤ s → s ≤ L → x s = loop P₀ P₁ P₂ s := by
    intro s h0 h1
    rcases h1.lt_or_eq with h1 | rfl
    · exact base s h0 h1
    have e0 : loop P₀ P₁ P₂ 0 = P₀ := by
      rw [loop_first le_rfl ha.le, zero_smul, add_zero]
    have e1 : loop P₀ P₁ P₂ s = P₀ := by
      rw [loop_third (by linarith) hL.ge,
        show s - dist P₀ P₁ - dist P₁ P₂ = dist P₂ P₀ by linarith, dist_smul_legDir,
        add_sub_cancel]
    have hp := period 0
    rw [zero_add] at hp
    rw [hp, base 0 le_rfl hL0, e0, e1]
  have first : ∀ s, 0 ≤ s → s ≤ dist P₀ P₁ → x s = P₀ + (s - 0) • legDir P₀ P₁ := by
    intro s h0 h1
    rw [on s h0 (by linarith), loop_first h0 h1, sub_zero]
  have second : ∀ s, dist P₀ P₁ ≤ s → s ≤ dist P₀ P₁ + dist P₁ P₂ →
      x s = P₁ + (s - dist P₀ P₁) • legDir P₁ P₂ := by
    intro s h0 h1
    rw [on s (by linarith) (by linarith), loop_second h0 h1]
  have third : ∀ s, dist P₀ P₁ + dist P₁ P₂ ≤ s → s ≤ L →
      x s = P₂ + (s - (dist P₀ P₁ + dist P₁ P₂)) • legDir P₂ P₀ := by
    intro s h0 h1
    rw [on s (by linarith) h1, loop_third h0 (by linarith), sub_sub]
  have left : ∀ t, 0 < t → t ≤ L → ∃ d : Point, ∃ δ > 0,
      (∀ s ∈ Icc (t - δ) t, x s = x t + (s - t) • d) ∧ ‖d‖ = 1 ∧
      (t ≤ dist P₀ P₁ → d = legDir P₀ P₁) ∧
      (dist P₀ P₁ < t → t ≤ dist P₀ P₁ + dist P₁ P₂ → d = legDir P₁ P₂) ∧
      (dist P₀ P₁ + dist P₁ P₂ < t → d = legDir P₂ P₀) := by
    intro t t0 tL
    by_cases h1 : t ≤ dist P₀ P₁
    · refine ⟨_, t, t0, fun s hs => ?_, norm_legDir h01, fun _ => rfl,
        fun h => absurd h1 (not_le.mpr h), fun h => absurd h1 (not_le.mpr (by linarith))⟩
      exact piece (first s (by linarith [hs.1]) (hs.2.trans h1)) (first t t0.le h1)
    push Not at h1
    by_cases h2 : t ≤ dist P₀ P₁ + dist P₁ P₂
    · have h12 : P₁ ≠ P₂ := dist_pos.mp (by linarith)
      refine ⟨_, t - dist P₀ P₁, by linarith, fun s hs => ?_, norm_legDir h12,
        fun h => absurd h (not_le.mpr h1), fun _ _ => rfl, fun h => absurd h2 (not_le.mpr h)⟩
      exact piece (second s (by linarith [hs.1]) (hs.2.trans h2)) (second t h1.le h2)
    push Not at h2
    refine ⟨_, t - (dist P₀ P₁ + dist P₁ P₂), by linarith, fun s hs => ?_, norm_legDir h20,
      fun h => absurd h (not_le.mpr h1), fun _ h => absurd h (not_le.mpr h2), fun _ => rfl⟩
    exact piece (third s (by linarith [hs.1]) (hs.2.trans tL)) (third t h2.le tL)
  have right : ∀ t, 0 ≤ t → t < L → ∃ d : Point, ∃ δ > 0,
      (∀ s ∈ Icc t (t + δ), x s = x t + (s - t) • d) ∧ ‖d‖ = 1 ∧
      (t < dist P₀ P₁ → d = legDir P₀ P₁) ∧
      (dist P₀ P₁ ≤ t → t < dist P₀ P₁ + dist P₁ P₂ → d = legDir P₁ P₂) ∧
      (dist P₀ P₁ + dist P₁ P₂ ≤ t → d = legDir P₂ P₀) := by
    intro t t0 tL
    by_cases h1 : t < dist P₀ P₁
    · refine ⟨_, dist P₀ P₁ - t, by linarith, fun s hs => ?_, norm_legDir h01, fun _ => rfl,
        fun h => absurd h1 (not_lt.mpr h), fun h => absurd h1 (not_lt.mpr (by linarith))⟩
      exact piece (first s (t0.trans hs.1) (by linarith [hs.2])) (first t t0 h1.le)
    push Not at h1
    by_cases h2 : t < dist P₀ P₁ + dist P₁ P₂
    · have h12 : P₁ ≠ P₂ := dist_pos.mp (by linarith)
      refine ⟨_, dist P₀ P₁ + dist P₁ P₂ - t, by linarith, fun s hs => ?_, norm_legDir h12,
        fun h => absurd h (not_lt.mpr h1), fun _ _ => rfl, fun h => absurd h2 (not_lt.mpr h)⟩
      exact piece (second s (h1.trans hs.1) (by linarith [hs.2])) (second t h1 h2.le)
    push Not at h2
    refine ⟨_, L - t, by linarith, fun s hs => ?_, norm_legDir h20,
      fun h => absurd h (not_lt.mpr h1), fun _ h => absurd h (not_lt.mpr h2), fun _ => rfl⟩
    exact piece (third s (h2.trans hs.1) (by linarith [hs.2])) (third t h2 tL.le)
  have at1 : x (dist P₀ P₁) = P₁ := by
    rw [second _ le_rfl (by linarith), sub_self, zero_smul, add_zero]
  have at2 : x (dist P₀ P₁ + dist P₁ P₂) = P₂ := by
    rw [third _ le_rfl (by linarith), sub_self, zero_smul, add_zero]
  have at0 : x 0 = P₀ := by
    rw [first 0 le_rfl ha.le, sub_self, zero_smul, add_zero]
  have atL : x L = P₀ := by
    have hp := period 0
    rw [zero_add] at hp
    rw [hp, at0]
  have one : ∀ t, 0 < t → t ≤ L → ReflectsAt v x t := by
    intro t t0 tL
    obtain ⟨d, δ, hδ, hd, hdn, d1, d2, d3⟩ := left t t0 tL
    rcases tL.lt_or_eq with tl | rfl
    swap
    · obtain ⟨e, ε, hε, he, hen, e1, _, _⟩ := right 0 le_rfl hL0
      refine ⟨d, e, min δ ε, lt_min hδ hε, fun s hs => hd s
        ⟨by linarith [hs.1, min_le_left δ ε], hs.2⟩, fun s hs => ?_, hdn, hen, fun w hw => ?_⟩
      · have h := he (s - t) ⟨by linarith [hs.1], by linarith [hs.2, min_le_right δ ε]⟩
        rw [period.sub_eq, at0, sub_zero] at h
        rw [h, atL]
      · rw [atL] at hw
        rw [d3 (by linarith), e1 ha]
        exact r₀ w hw
    obtain ⟨e, ε, hε, he, hen, e1, e2, e3⟩ := right t t0.le tl
    refine ⟨d, e, min δ ε, lt_min hδ hε,
      fun s hs => hd s ⟨by linarith [hs.1, min_le_left δ ε], hs.2⟩,
      fun s hs => he s ⟨hs.1, by linarith [hs.2, min_le_right δ ε]⟩, hdn, hen, fun w hw => ?_⟩
    rcases lt_trichotomy t (dist P₀ P₁) with h1 | h1 | h1
    · rw [d1 h1.le, e1 h1]
    · rw [h1, at1] at hw
      rw [d1 h1.le]
      by_cases h12 : P₁ = P₂
      · have hz : dist P₁ P₂ = 0 := by rw [h12, dist_self]
        rw [e3 (by linarith)]
        exact r h12 w hw
      · have : 0 < dist P₁ P₂ := dist_pos.mpr h12
        rw [e2 h1.ge (by linarith)]
        exact r₁ h12 w hw
    rcases lt_trichotomy t (dist P₀ P₁ + dist P₁ P₂) with h2 | h2 | h2
    · rw [d2 h1 h2.le, e2 h1.le h2]
    · have h12 : P₁ ≠ P₂ := dist_pos.mp (by linarith)
      rw [h2, at2] at hw
      rw [d2 h1 h2.le, e3 h2.ge]
      exact r₂ h12 w hw
    · rw [d3 h2, e3 h2.le]
  have all : ∀ t, ReflectsAt v x t := by
    intro t
    have hm := toIocMod_mem_Ioc hL0 0 t
    rw [zero_add] at hm
    obtain ⟨d, e, δ, hδ, hd, he, hdn, hen, htan⟩ := one _ hm.1 hm.2
    have shift : ∀ s, x (s - toIocDiv hL0 0 t • L) = x s := fun s => period.sub_zsmul_eq _
    have ht : toIocMod hL0 0 t = t - toIocDiv hL0 0 t • L := rfl
    rw [ht] at hd he htan
    have move : ∀ (s : ℝ) (c : Point),
        x (s - toIocDiv hL0 0 t • L) = x (t - toIocDiv hL0 0 t • L) +
          (s - toIocDiv hL0 0 t • L - (t - toIocDiv hL0 0 t • L)) • c →
        x s = x t + (s - t) • c := by
      intro s c h
      rwa [shift, shift, sub_sub_sub_cancel_right] at h
    refine ⟨d, e, δ, hδ, fun s hs => move s d (hd _ ?_), fun s hs => move s e (he _ ?_), hdn, hen,
      fun w hw => htan w (by rwa [shift])⟩
    · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have inside : ∀ t, Inside v (x t) := by
    intro t
    have hm := toIcoMod_mem_Ico hL0 0 t
    rw [zero_add] at hm
    have hx : x t = x (toIcoMod hL0 0 t) :=
      congrArg (loop P₀ P₁ P₂) ((toIcoMod_eq_self hL0).mpr
        (by rw [zero_add]; exact hm)).symm
    rw [hx]
    set u := toIcoMod hL0 0 t
    rcases le_total u (dist P₀ P₁) with h1 | h1
    · rw [first u hm.1 h1, sub_zero]
      exact inside_leg in₀ in₁ hm.1 h1
    rcases le_total u (dist P₀ P₁ + dist P₁ P₂) with h2 | h2
    · rw [second u h1 h2]
      exact inside_leg in₁ in₂ (by linarith) (by linarith)
    · rw [third u h2 hm.2.le]
      exact inside_leg in₂ in₀ (by linarith) (by linarith [hm.2])
  obtain ⟨y, hy, hray⟩ := exists_periodicRay_of_reflectsAt inside period all
  refine ⟨y, hray, 0, dist P₀ P₁, dist P₀ P₁ + dist P₁ P₂, ha.le, by linarith, by linarith,
    ?_, ?_, ?_⟩
  · rw [hy]; exact at0
  · rw [hy]; exact at1
  · rw [hy]; exact at2

end HearingTetrahedra.Wave.PeriodicTrace
