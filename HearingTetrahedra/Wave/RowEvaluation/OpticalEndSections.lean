import HearingTetrahedra.Wave.RowEvaluation.OpticalSectionStatements
import HearingTetrahedra.Wave.OrbitCover.AltitudeBandSeparation
import HearingTetrahedra.Wave.ImageEvaluation.ContactPassage
import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover

/-!
# The end sections of a straight band

One end of a band of rays, described by the straight flat family near that end only. The section
passes the phases of a short arc of the members near the end. Its longitudinal step is constant at
both buffer ends and its transverse profile vanishes before the last member, so the passing and the
other rays meet only where the base weight vanishes near the first two marks.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- The data of one end of a band `z` of width `width`: near the member `0` the rays run straight
during a time window, displaced by their parameter along a unit normal. -/
structure BandEnd (v : Fin 4 → Point) (z : ℝ → Path) (width d₀ T τ : ℝ) (e n : Point) :
    Prop where
  /-- The strip has positive width. -/
  strip_pos : 0 < d₀
  /-- The strip lies in the band. -/
  strip_le : d₀ ≤ width
  /-- The time window has positive length. -/
  window_pos : 0 < τ
  /-- The direction of the rays is a unit vector. -/
  unit_along : ‖e‖ = 1
  /-- The normal is a unit vector. -/
  unit_across : ‖n‖ = 1
  /-- The normal is orthogonal to the rays. -/
  orthogonal : ⟪n, e⟫ = 0
  /-- The flight is straight with speed one. -/
  straight : ∀ s ∈ Icc 0 d₀, ∀ t ∈ Icc T (T + τ), z s t = z 0 T + (t - T) • e + s • n
  /-- The strip is in the interior. -/
  inside : ∀ s ∈ Icc 0 d₀, ∀ t ∈ Icc T (T + τ), z s t ∈ tetrahedronInterior v

/-- A ray that stays in the interior during a time window is straight there, with speed one. -/
theorem exists_straight_window {y : Path} (hv : AffineIndependent ℝ v) (hy : PeriodicRay v L y)
    {t₀ τ : ℝ} (hτ : 0 < τ) (hin : ∀ t ∈ Icc t₀ (t₀ + τ), y t ∈ tetrahedronInterior v) :
    ∃ d : Point, ‖d‖ = 1 ∧ ∀ t ∈ Icc t₀ (t₀ + τ), y t = y t₀ + (t - t₀) • d := by
  have loc : ∀ t ∈ Icc t₀ (t₀ + τ), ∃ d : Point, ‖d‖ = 1 ∧
      ∀ᶠ u in 𝓝 t, HasDerivAt (fun r => y r) d u := by
    intro t ht
    obtain ⟨ρ, d, _, hd, h⟩ := exists_straight hy
      ((ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).1 (hin t ht))
    refine ⟨d, hd, ?_⟩
    have hmem : ∀ᶠ u in 𝓝 t, |u - t| < ρ := by
      have hc : Continuous fun u : ℝ => |u - t| := (continuous_id.sub continuous_const).abs
      refine hc.continuousAt.eventually_lt_const ?_
      simpa using ‹0 < ρ›
    filter_upwards [hmem.eventually_nhds] with u hu
    have haff : HasDerivAt (fun r => y t + (r - t) • d) d u := by
      simpa only [one_smul, id_eq] using
        (((hasDerivAt_id u).sub_const t).smul_const d).const_add (y t)
    refine haff.congr_of_eventuallyEq ?_
    filter_upwards [hu] with r hr
    have := h (r - t) hr
    rwa [add_sub_cancel] at this
  choose d hd hder using loc
  have hleft : t₀ ∈ Icc t₀ (t₀ + τ) := left_mem_Icc.2 (by linarith)
  let f : Icc t₀ (t₀ + τ) → Point := fun t => d t t.2
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have h := continuous_subtype_val.continuousAt.eventually (hder t t.2)
    filter_upwards [h] with u hu
    exact (hder u u.2).self_of_nhds.unique hu
  have : PreconnectedSpace (Icc t₀ (t₀ + τ)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hconst (t : ℝ) (ht : t ∈ Icc t₀ (t₀ + τ)) : d t ht = d t₀ hleft :=
    hf.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t₀, hleft⟩
  refine ⟨d t₀ hleft, hd _ _, fun t ht => ?_⟩
  have hzero : ∀ u ∈ Icc t₀ (t₀ + τ),
      HasDerivAt (fun r => y r - (r - t₀) • d t₀ hleft) 0 u := by
    intro u hu
    have h1 := (hder u hu).self_of_nhds
    rw [hconst u hu] at h1
    have h2 : HasDerivAt (fun r : ℝ => (r - t₀) • d t₀ hleft) (d t₀ hleft) u := by
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id u).sub_const t₀).smul_const (d t₀ hleft)
    have h3 := h1.sub h2
    rwa [sub_self] at h3
  have h := constant_of_has_deriv_right_zero
    (f := fun r => y r - (r - t₀) • d t₀ hleft)
    (fun u hu => (hzero u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hzero u (Ico_subset_Icc_self hu)).hasDerivWithinAt) t ht
  rw [sub_self, zero_smul, sub_zero] at h
  exact sub_eq_iff_eq_add.1 h

end HearingTetrahedra.Wave.RowEvaluation
