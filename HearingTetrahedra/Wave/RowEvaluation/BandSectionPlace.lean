import HearingTetrahedra.Wave.OrbitCover.BandCompactness
import HearingTetrahedra.Wave.RowEvaluation.BandSectionGerm

/-!
# The scales of the end sections

Close members of a band have close parameters, and members with parameter and phase close to those
of an end member stay close to it at all times.
-/

noncomputable section

open Filter Function Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {κ : Type*} {L width τ : ℝ} {z : κ → ℝ → Path}

/-- **The scales of the end sections exist.** -/
theorem DirectedBand.exists_sectionScale [Finite κ] (hL : 0 < L) (hz : DirectedBand v L width z)
    (T : κ × Bool → ℝ) (hτ : 0 < τ) (h4 : 4 * τ ≤ L) (h4' : 4 * τ ≤ width) :
    ∃ R : ℝ, 0 < R ∧ ∀ r₀ ∈ Ioc 0 R, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioc 0 c₀,
      SectionScale L width z T τ r₀ c (τ / 2) := by
  obtain ⟨R, hR, hsep⟩ := separatedParameters_of_directedBand hL hz (τ / 2) (by positivity)
  refine ⟨R, hR, fun r₀ hr₀ => ?_⟩
  have one (α : κ × Bool) : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc 0 width,
      |s - bandEnd width α.2| ≤ 4 * c → ∀ φ : ℝ, |φ| ≤ 4 * c → ∀ t,
        dist (z α.1 s (T α + φ + t)) (z α.1 (bandEnd width α.2) (T α + t)) ≤ r₀ := by
    set box : Set (ℝ × ℝ × ℝ) := Icc 0 width ×ˢ Icc (-L) L ×ˢ Icc 0 L with hbox
    set F : ℝ × ℝ × ℝ → Point := fun p => z α.1 p.1 (T α + p.2.1 + p.2.2) with hF
    have cont : ContinuousOn F box :=
      continuous_eval.comp_continuousOn
        (((hz.continuousOn α.1).comp continuousOn_fst fun p hp => hp.1).prodMk (by fun_prop))
    have compact : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff_le.mp
      (compact.uniformContinuousOn_of_continuous cont) r₀ hr₀.1
    filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos hδ (by norm_num : (0 : ℝ) < 4))
      (div_pos hL (by norm_num : (0 : ℝ) < 4)))] with c hc s hs hse φ hφ t
    have hc1 : 4 * c ≤ δ := by linarith [hc.2.trans_le (min_le_left _ _)]
    have hc2 : 4 * c ≤ L := by linarith [hc.2.trans_le (min_le_right _ _)]
    have hE := bandEnd_mem hz.width_pos.le α.2
    obtain ⟨u, hu', e⟩ : ∃ u ∈ Ico 0 L, ∃ k : ℤ, t = u + k * L := by
      refine ⟨toIcoMod hL 0 t, ?_, toIcoDiv hL 0 t, ?_⟩
      · simpa only [zero_add] using toIcoMod_mem_Ico hL 0 t
      · rw [← zsmul_eq_mul]
        exact (toIcoMod_add_toIcoDiv_zsmul hL 0 t).symm
    obtain ⟨k, rfl⟩ := e
    have per (s : ℝ) (hs : s ∈ Icc 0 width) (a : ℝ) : z α.1 s (a + (u + k * L)) =
        z α.1 s (a + u) := by
      rw [← add_assoc]
      exact (PeriodicRay.periodic (hz.rays_mem α.1 s hs)).int_mul k _
    rw [per s hs, per _ hE]
    have hφ' := abs_le.mp (hφ.trans hc2)
    have h1 : (s, φ, u) ∈ box := ⟨hs, ⟨hφ'.1, hφ'.2⟩, Ico_subset_Icc_self hu'⟩
    have h2 : (bandEnd width α.2, (0 : ℝ), u) ∈ box :=
      ⟨hE, ⟨by linarith, hL.le⟩, Ico_subset_Icc_self hu'⟩
    have h3 := hu _ h1 _ h2 (by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_le (hse.trans hc1) (max_le (hφ.trans hc1) hδ.le))
    simpa only [hF, add_zero] using h3
  obtain ⟨c₁, hc₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_all.mpr one)
  refine ⟨min c₁ (τ / 8), lt_min hc₁ (by positivity), fun c hc => ?_⟩
  have hc8 : c ≤ τ / 8 := hc.2.trans (min_le_right _ _)
  have hreach := hsub ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  exact
    { size_pos := hc.1
      bound_pos := by positivity
      fine := by linarith
      short := h4
      thin := h4'
      close := fun i j s hs s' hs' φ φ' h =>
        hsep i j s hs s' hs' φ φ' fun t ht => (h t ht).trans hr₀.2
      reach := fun i top s hs hse φ hφ t => hreach (i, top) s hs hse φ hφ t }

end HearingTetrahedra.Wave.RowEvaluation
