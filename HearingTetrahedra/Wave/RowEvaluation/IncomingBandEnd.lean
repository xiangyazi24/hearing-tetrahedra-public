import HearingTetrahedra.Wave.RowEvaluation.OpticalEndSections
import HearingTetrahedra.Wave.RowEvaluation.OpticalRowStatements

/-!
# The band end given by a straight window before an edge

A straight window just before an edge, measured from either end of the band, is the data
`BandEnd` from which the tight end sections are built.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {x : ℝ → Path} {width tA ξ₀ : ℝ} {b : Bool} {d : Fin 2} {n : Point}

/-- **The band end before an edge.** For every small `ξ` the band, parametrized from the end `b`,
has a straight window which starts `ξ` before the edge. -/
theorem IncomingWindow.exists_bandEnd (W : IncomingWindow v x width b d n tA ξ₀)
    (hw : 0 < width) {ξ : ℝ} (hξ : ξ ∈ Ioc 0 ξ₀) :
    ∃ (τ d₀ : ℝ) (e : Point),
      BandEnd v (fun s => directedFamily x d (if b then width - s else s)) width d₀
        (tA - ξ) τ e n := by
  obtain ⟨e, he, hne, line⟩ := W.line
  obtain ⟨τ, δ, hτ, hδ, win⟩ := W.window ξ hξ
  have h0 : (if b then width - 0 else 0) = endParam width b := by
    cases b
    exacts [rfl, sub_zero width]
  have key (s : ℝ) (hs : s ∈ Icc 0 (min δ width)) (t : ℝ)
      (ht : t ∈ Icc (tA - ξ) (tA - ξ + min τ ξ)) :
      directedFamily x d (if b then width - s else s) t =
          directedFamily x d (endParam width b) t + s • n ∧
        directedFamily x d (if b then width - s else s) t ∈ tetrahedronInterior v := by
    have hsw : s ≤ width := hs.2.trans (min_le_right _ _)
    have hmem : (if b then width - s else s) ∈ Icc 0 width := by
      cases b
      exacts [⟨hs.1, hsw⟩, ⟨sub_nonneg.mpr hsw, sub_le_self _ hs.1⟩]
    have hdist : |(if b then width - s else s) - endParam width b| = s := by
      cases b
      · change |s - 0| = s
        rw [sub_zero, abs_of_nonneg hs.1]
      · change |width - s - width| = s
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hs.1]
    have h := win _ hmem (hdist.le.trans (hs.2.trans (min_le_left _ _))) t
      ⟨ht.1, ht.2.trans (by linarith [min_le_left τ ξ])⟩
    rwa [hdist] at h
  refine ⟨min τ ξ, min δ width, e,
    { strip_pos := lt_min hδ hw
      strip_le := min_le_right _ _
      window_pos := lt_min hτ hξ.1
      unit_along := he
      unit_across := W.unit
      orthogonal := hne
      straight := fun s hs t ht => ?_
      inside := fun s hs t ht => (key s hs t ht).2 }⟩
  have hsub (u : ℝ) (hu : u ∈ Icc (tA - ξ) (tA - ξ + min τ ξ)) : u ∈ Icc (tA - ξ₀) tA :=
    ⟨by linarith [hu.1, hξ.2], by linarith [hu.2, min_le_right τ ξ]⟩
  have hT : tA - ξ ∈ Icc (tA - ξ) (tA - ξ + min τ ξ) :=
    left_mem_Icc.2 (le_add_of_nonneg_right (lt_min hτ hξ.1).le)
  change directedFamily x d _ t = directedFamily x d _ (tA - ξ) + _ + _
  rw [(key s hs t ht).1, h0, line t (hsub t ht), line _ (hsub _ hT)]
  module

end HearingTetrahedra.Wave.RowEvaluation
