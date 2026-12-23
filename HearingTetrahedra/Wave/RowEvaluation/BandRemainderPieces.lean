import HearingTetrahedra.Wave.RowEvaluation.BandFamily
import HearingTetrahedra.Wave.RowEvaluation.RayDeterminism
import HearingTetrahedra.Wave.RowEvaluation.RemainderPieces

/-!
# The remainder pieces of a band away from its ends

The members of a band whose parameter keeps a positive distance from the ends form a compact
family with all shifts. If they visit no vertex and no active edge and have charts, they satisfy
the hypotheses of the partition: a local image group at every point, a visit of the interior,
and determinacy by two nearby positions in the interior.
-/

noncomputable section

open Filter Set Function
open scoped ContDiff Topology BigOperators
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {ι : Type*} {v : Fin 4 → Point} {L width σ : ℝ} {z : ι → ℝ → Path}

/-- The shifts of the members whose parameter is at distance at least `σ` from the ends. -/
def innerMembers (z : ι → ℝ → Path) (L width σ : ℝ) : Set Path :=
  ⋃ i, (fun q : ℝ × ℝ => shiftPath (z i q.1) q.2) '' (Icc σ (width - σ) ×ˢ Icc 0 L)

/-- The members away from the ends form a compact family. -/
theorem DirectedBand.isCompact_innerMembers [Finite ι] (h : DirectedBand v L width z)
    (hσ : 0 < σ) : IsCompact (innerMembers z L width σ) := by
  refine isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
  have hsub : Icc σ (width - σ) ⊆ Icc 0 width := fun s hs =>
    ⟨hσ.le.trans hs.1, hs.2.trans (by linarith)⟩
  have hz : ContinuousOn (fun q : ℝ × ℝ => z i q.1) (Icc σ (width - σ) ×ˢ Icc 0 L) :=
    ((h.continuousOn i).mono hsub).comp continuousOn_fst fun q hq => hq.1
  have hc : Continuous fun q : Path × ℝ => shiftPath q.1 q.2 := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : (Path × ℝ) × ℝ => q.1.1 (q.2 + q.1.2)
    fun_prop
  exact hc.comp_continuousOn (hz.prodMk continuousOn_snd)

/-- A member away from the ends, shifted, is a ray with the image law. -/
private theorem DirectedBand.of_mem (h : DirectedBand v L width z) (hσ : 0 < σ) {y : Path}
    (hy : y ∈ innerMembers z L width σ) :
    ∃ i, ∃ s ∈ Icc σ (width - σ), ∃ φ : ℝ, y = shiftPath (z i s) φ ∧ PeriodicRay v L y ∧
      BandRay v (z i s) := by
  obtain ⟨i, ⟨s, φ⟩, ⟨hs, -⟩, rfl⟩ := mem_iUnion.mp hy
  have h0 : s ∈ Ioo 0 width := ⟨hσ.trans_le hs.1, hs.2.trans_lt (by linarith)⟩
  exact ⟨i, s, hs, φ, rfl,
    periodicRay_shiftPath (h.rays_mem i s (Ioo_subset_Icc_self h0)) φ, h.member i s h0⟩

/-- The image law is kept by a time shift. -/
private theorem followsImageLaw_shiftPath {y : Path} (h : FollowsImageLaw v y) (c : ℝ) :
    FollowsImageLaw v (shiftPath y c) := by
  intro t
  obtain ⟨M, hM, δ, hδ, h1⟩ := h (t + c)
  refine ⟨M, hM, δ, hδ, fun s hs u hu => ?_⟩
  have h2 := h1 (s + c) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (u + c)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rwa [add_sub_add_right_eq_sub] at h2

/-- The members away from the ends are rays, visit the interior, have charts, and are determined
by two nearby positions in the interior. -/
theorem DirectedBand.innerMembers_premises (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (h : DirectedBand v L width z) (hσ : 0 < σ)
    (hchartz : ∀ i, ∀ s ∈ Icc σ (width - σ), ∀ t, HasChart v (z i s t)) :
    innerMembers z L width σ ⊆ rays v L ∧
      (∀ y ∈ innerMembers z L width σ, ∃ s, y s ∈ tetrahedronInterior v) ∧
      (∀ y ∈ innerMembers z L width σ, ∀ t, HasChart v (y t)) ∧
      ∀ d : ℝ, 0 < d → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ y ∈ innerMembers z L width σ,
        ∀ y' ∈ innerMembers z L width σ, ∀ s τ : ℝ, 0 < τ → τ < η₀ → Deep v d (y s) →
          Deep v d (y (s + τ)) → y s = y' s → y (s + τ) = y' (s + τ) → y = y' := by
  have hchart : ∀ y ∈ innerMembers z L width σ, ∀ t, HasChart v (y t) := by
    intro y hy t
    obtain ⟨i, s, hs, φ, rfl, -, -⟩ := h.of_mem hσ hy
    exact hchartz i s hs (t + φ)
  refine ⟨fun y hy => ?_, fun y hy => ?_, hchart, fun d hd => ?_⟩
  · obtain ⟨-, -, -, -, -, hr, -⟩ := h.of_mem hσ hy
    exact hr
  · obtain ⟨i, s, hs, φ, rfl, -, hb⟩ := h.of_mem hσ hy
    obtain ⟨u, hu⟩ := (hb.enters φ).exists
    exact ⟨u, (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mpr fun k => by
      change 0 < bary v k (z i s (u + φ))
      rw [add_comm]
      exact hu k⟩
  set G : ℝ := 1 + ∑ k, ‖grad v k‖ with hG
  have hG0 : 0 < G := by positivity
  refine ⟨d / G, div_pos hd hG0, fun y hy y' hy' s τ hτ hτs hds hds' h1 h2 => ?_⟩
  obtain ⟨i, a, ha, φ, rfl, hr, hb⟩ := h.of_mem hσ hy
  obtain ⟨i', a', ha', φ', rfl, hr', hb'⟩ := h.of_mem hσ hy'
  have hint (i : ι) (a φ : ℝ) (hb : BandRay v (z i a)) (hds : Deep v d (shiftPath (z i a) φ s)) :
      ∀ u ∈ Icc s (s + τ), ∀ k, 0 < bary v k (shiftPath (z i a) φ u) := by
    intro u hu k
    have h3 : ‖grad v k‖ ≤ G := by
      have h4 := Finset.single_le_sum (f := fun k => ‖grad v k‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ k)
      linarith
    have h5 : ‖shiftPath (z i a) φ u - shiftPath (z i a) φ s‖ ≤ τ := by
      have h6 := hb.lipschitz.dist_le_mul (u + φ) (s + φ)
      rw [dist_eq_norm, Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub,
        abs_of_nonneg (by linarith [hu.1])] at h6
      exact h6.trans (by linarith [hu.2])
    have h7 : |bary v k (shiftPath (z i a) φ u) - bary v k (shiftPath (z i a) φ s)| < d := by
      rw [bary_sub]
      calc |inner ℝ (grad v k) (shiftPath (z i a) φ u - shiftPath (z i a) φ s)|
          ≤ ‖grad v k‖ * ‖shiftPath (z i a) φ u - shiftPath (z i a) φ s‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ G * τ := mul_le_mul h3 h5 (norm_nonneg _) hG0.le
        _ < G * (d / G) := mul_lt_mul_of_pos_left hτs hG0
        _ = d := mul_div_cancel₀ d hG0.ne'
    have h8 := (abs_lt.mp h7).1
    linarith [hds k]
  exact eq_of_two_positions hv hL hr hr' (followsImageLaw_shiftPath hb.law φ)
    (followsImageLaw_shiftPath hb'.law φ') (hchart _ hy) hτ (hint i a φ hb hds)
    (hint i' a' φ' hb' (h1 ▸ hds)) h1 h2

/-- **The pieces of the remainder of a band.** Let the members whose parameter is at distance at
least `σ` from the ends have a local image group and a chart at every time. Then a function of the
marked positions that does not depend on a position near a face is, near the closed tuples of
these members, a finite sum of weights with image models. -/
theorem DirectedBand.exists_pieces [Finite ι] (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (h : DirectedBand v L width z) (hσ : 0 < σ)
    (hreg : ∀ i, ∀ s ∈ Icc σ (width - σ), ∀ t,
      (∃ (R : ℝ) (J : Finset (Fin 4)) (H : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
        0 < R ∧ GroupBall v (z i s t) R J H e) ∧ HasChart v (z i s t))
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (Φ : MarkedPoint m → ℝ),
      ContDiff ℝ ∞ Φ →
      (∀ (j : Fin (m + 1)) (x : Fin (m + 1) → Point) (t : Fin (m + 1) → ℝ) (a : Point),
        (∃ k, |bary v k a| < d₀) → (∃ k, |bary v k (x j)| < d₀) →
          Φ (update x j a, t) = Φ (x, t)) →
      ∀ T : Set (Fin (m + 1) → ℝ), IsCompact T →
        (∀ s ∈ T, (∀ j, 0 < s j ∧ s j < η) ∧ ∑ j, s j = L) →
          ∃ (N : ℕ) (P : Fin N → RemainderPiece v m (innerMembers z L width σ) Φ η δ d)
            (χ : MarkedPoint m → ℝ),
            (∀ x, ∑ i, (P i).u x = χ x * Φ x) ∧
              ∀ y ∈ innerMembers z L width σ, ∀ s ∈ T,
                χ =ᶠ[𝓝 (fun j => y (markTime s j), s)] 1 := by
  obtain ⟨hr, hin, hchart, hdet⟩ := h.innerMembers_premises hv hL hσ
    fun i s hs t => (hreg i s hs t).2
  refine exists_remainder_pieces hv hL (h.isCompact_innerMembers hσ) hr (fun y hy t => ?_) hin
    hchart hdet hd₀
  obtain ⟨i, ⟨s, φ⟩, ⟨hs, -⟩, rfl⟩ := mem_iUnion.mp hy
  exact (hreg i s hs (t + φ)).1

end HearingTetrahedra.Wave.RowEvaluation
