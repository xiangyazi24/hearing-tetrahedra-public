import HearingTetrahedra.Wave.OrbitCover.CarrierComplement
import HearingTetrahedra.Wave.RowEvaluation.BandSectionAssembly
import HearingTetrahedra.Wave.RowEvaluation.OpticalBandFacts
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndTriangle

/-!
# The remainder of an optical band

The two directed families of an optical band make a directed band, so the rest of the carrier
beside the tight end sections is a remainder.
-/

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The remainder of an optical band.** -/
theorem opticalBandRemainder : OpticalBandRemainder := by
  intro v hv hs B L hL clock n rows census proper K hK carried x width endRow data
  refine ⟨1, one_pos, fun nv tA ξ₀ ξ hin hξ => ?_⟩
  have hξm (α : Fin 2 × Bool) : ξ α ∈ Ioc 0 (ξ₀ α) := ⟨(hξ α).1, (hξ α).2.1⟩
  have hz := data.directedBand hs clock census proper
  have hreg : ∀ d : Fin 2, ∀ s ∈ Ioo 0 width, ∀ t,
      (∃ (R : ℝ) (J : Finset (Fin 4)) (H : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
        0 < R ∧ GroupBall v (directedFamily x d s t) R J H e) ∧
        HasChart v (directedFamily x d s t) := by
    intro d s hsw t
    have facts := data.memberFacts hs clock census proper d hsw
    have hin' : ∀ k, 0 ≤ bary v k (directedFamily x d s t) :=
      PeriodicRay.inside (hz.rays_mem d s (Ioo_subset_Icc_self hsw)) t
    exact ⟨exists_groupBall hv hin' (facts.card t) (facts.inactive t), facts.chart t⟩
  have h0 (s : ℝ) : directedFamily x 0 s = x s := if_pos rfl
  have h1 (s : ℝ) : directedFamily x 1 s = reversePath (x s) := if_neg one_ne_zero
  have hcover : ∀ y ∈ K, ∃ d : Fin 2, ∃ s ∈ Icc 0 width, ∃ φ : ℝ,
      y = timeShift (directedFamily x d s) φ := by
    intro y hy
    rw [data.union] at hy
    obtain ⟨s, hsI, hy'⟩ := mem_iUnion₂.mp hy
    rcases hy' with ⟨φ, rfl⟩ | ⟨φ, rfl⟩
    · exact ⟨0, s, hsI, φ, by rw [h0]⟩
    · exact ⟨1, s, hsI, φ, by rw [h1]⟩
  have hmem : ∀ d : Fin 2, ∀ s ∈ Icc 0 width, ∀ φ : ℝ,
      timeShift (directedFamily x d s) φ ∈ K := by
    intro d s hsI φ
    rw [data.union]
    refine mem_iUnion₂.mpr ⟨s, hsI, ?_⟩
    rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
    · exact Or.inl ⟨φ, by rw [h0]⟩
    · exact Or.inr ⟨φ, by rw [h1]⟩
  obtain ⟨R, hR, h⟩ := hz.bandRemainder hv hL hreg hcover hmem
    (isCompact_rays_diff_carrier hv hs hL clock.ge hK)
    (isolatedPeriod_and_isCompact_rays hv hs hL clock).1 B (fun α => tA α - ξ α) nv
    (fun α => by
      obtain ⟨τ, δ, hτ, hδ, hw⟩ := (hin α).window (ξ α) (hξm α)
      have h2 := hw (endParam width α.2) (by
        unfold endParam
        split
        exacts [⟨data.band.width_pos.le, le_rfl⟩, ⟨le_rfl, data.band.width_pos.le⟩])
        (by rw [sub_self, abs_zero]; exact hδ.le) _ ⟨le_rfl, le_add_of_nonneg_right hτ.le⟩
      exact h2.2)
    (fun α => by
      obtain ⟨τ, δ, hτ, hδ, hw⟩ := (hin α).window (ξ α) (hξm α)
      exact ⟨τ, δ, hτ, hδ, fun s hsI hsd t ht => (hw s hsI hsd t ht).1⟩)
  refine ⟨R, hR, fun r₀ hr₀ => ?_⟩
  obtain ⟨size, hsize, h'⟩ := h r₀ hr₀
  exact ⟨r₀, size, hr₀.1, hsize, fun X P inner outer η₀ hη₀ hX =>
    h' X P inner outer η₀ (fun _ => r₀) (fun _ => r₀) hη₀ (fun _ => ⟨le_rfl, le_rfl⟩) hX⟩

end HearingTetrahedra.Wave.RowEvaluation
