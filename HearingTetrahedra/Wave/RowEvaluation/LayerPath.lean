import HearingTetrahedra.Wave.RowEvaluation.LayerGap
import HearingTetrahedra.Wave.RowEvaluation.LinkAperture
import HearingTetrahedra.Wave.RowEvaluation.PathInduction

/-!
# Transport of a family of fronts along a path of gaps

If a path is clear at every parameter of a compact set, then there are apertures of any small
size such that the whole family of fronts passes the path, up to every power of the frequency
and uniformly in the parameter.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The conclusion of the transport of a family along a path with the apertures `c`. -/
def LayerPath {r : ℕ} (W : Fin r → WaveModel) (e : Fin r → Point ≃ᵃⁱ[ℝ] Point)
    (g : (j : Fin r) → (W j).images.Element) (a : Fin r → ℝ) (x₁ : Point) (ν : Dir → Point)
    (M : P × Dir → ℝ) (S : Set P) (K : Set Dir) (c : Fin r → Point → ℝ) (δ : ℝ) : Prop :=
  ∀ q : P × Dir → ℂ, ContDiff ℝ ∞ q → HasCompactSupport q → (∀ x ∈ tsupport q, x.2 ∈ K) →
    ∀ κ : Fin r → ℝ → ℂ, (∀ j, ContDiff ℝ ∞ (κ j)) →
      (∀ j, tsupport (κ j) ⊆ Metric.closedBall (a j) δ) → (∀ j, ∫ s, κ j s = 1) →
        ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : Point) (p : P), ‖x - x₁‖ ≤ δ →
          (∃ p₁ ∈ S, ‖p - p₁‖ ≤ δ) → ∀ k : ℝ, 1 ≤ k →
            ‖pathOp r (fun j => (W j).modes (e j)) (fun j => timeTest (κ j) k)
              (fun j y => (c j y : ℂ)) (layerWave ν M q k p) x -
                pathSign W g * layerWave ν M q k p (pathMotion r W e g x)‖ ≤ D / k ^ N

/-- The superposition at a parameter is continuous and bounded. -/
theorem layerWave_facts {ν : Dir → Point} {M : P × Dir → ℝ} {q : P × Dir → ℂ}
    (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    (∀ k p, Continuous (layerWave ν M q k p)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k p y, ‖layerWave ν M q k p y‖ ≤ C := by
  obtain ⟨hsl, C, hC, hint⟩ := slice_density hq hqc fun x _ => mem_univ x.2
  exact ⟨fun k p => continuous_dirWave_left hν (contDiff_sliceShift hM p) (hsl p).1.continuous
    (hsl p).2.1 k 0, C, hC, fun k p y => (norm_dirWave_le _ _ _ _ _ _).trans (hint p)⟩

/-- One more gap in front of a path. -/
private theorem layerPath_cons {K : Set Dir} {S : Set P} {r : ℕ} {W : Fin (r + 1) → WaveModel}
    {e : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point} {g : (j : Fin (r + 1)) → (W j).images.Element}
    {a : Fin (r + 1) → ℝ} {x : Fin (r + 2) → Point} {ν : Dir → Point} {M : P × Dir → ℝ}
    (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) (hW : ∀ j, (W j).ByImages) {c₀ : Point → ℝ}
    (hc : ContDiff ℝ ∞ c₀) (hcc : HasCompactSupport c₀) {c : Fin r → Point → ℝ}
    (hc' : ∀ j, ContDiff ℝ ∞ (c j)) (hcc' : ∀ j, HasCompactSupport (c j)) {δ₀ ρ δ' : ℝ}
    (hρ : ρ ≤ δ₀) (hs : ∀ j y, c j y ≠ 0 → ‖y - x j.castSucc.succ‖ ≤ ρ)
    (hch : ∀ y, ‖y - x 1‖ ≤ ρ → e 0 y ∈ (W 0).images.chamber)
    (hstep : LayerGap (W 0) (e 0) (fun y => (c₀ y : ℂ)) (a 0) ν M (x 1) (g 0) S K δ₀)
    (htail : LayerPath (fun j => W j.succ) (fun j => e j.succ) (fun j => g j.succ)
      (fun j => a j.succ) (x (Fin.last (r + 1)))
        (pullDir (imageMotion (W 0).images (e 0) (g 0)) ν)
          (layerPull (imageMotion (W 0).images (e 0) (g 0)) ν M) S K c δ') :
    LayerPath W e g a (x (Fin.last (r + 1))) ν M S K (Fin.cons c₀ c) (min δ' ρ) := by
  intro q hq hqc hqs κ hκ hκs hκ1 N
  let G := imageMotion (W 0).images (e 0) (g 0)
  let s₀ := imageSign (W 0).images (g 0)
  have hκc (j) : HasCompactSupport (κ j) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hκs j)
  have hcC := ofReal_aperture hc hcc
  have hcC' (j) := ofReal_aperture (hc' j) (hcc' j)
  obtain ⟨C, hC, herr⟩ := pathOp_error (W := fun j => W j.succ) (fun j => hW _) (fun j => e j.succ)
    (κ := fun j => κ j.succ) (fun j => hκ _) (fun j => hκc _) (c := fun j y => (c j y : ℂ))
    (fun j => (hcC' j).1.continuous) (fun j => (hcC' j).2.1) (fun j => x j.succ) (ρ := ρ)
    fun j y hy => hs j y fun h => hy (by simp [h])
  obtain ⟨D₁, hD₁, h1⟩ := hstep q hq hqc hqs (κ 0) (hκ 0) ((hκs 0).trans
    (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans hρ))) (hκ1 0) (N + 6 * r)
  obtain ⟨D₂, hD₂, h2⟩ := htail q hq hqc hqs (fun j => κ j.succ) (fun j => hκ _)
    (fun j => (hκs _).trans (Metric.closedBall_subset_closedBall (min_le_left _ _)))
    (fun j => hκ1 _) N
  obtain ⟨hu, _⟩ := layerWave_facts hν hM hq hqc
  obtain ⟨hu', H, _, hH⟩ := layerWave_facts (contDiff_pullDir G hν) (contDiff_layerPull G hν hM)
    hq hqc
  refine ⟨C * D₁ + D₂, by positivity, fun y p hy ⟨p₁, hp₁, hp⟩ k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hp0 : ∃ p₁ ∈ S, ‖p - p₁‖ ≤ δ₀ := ⟨p₁, hp₁, hp.trans ((min_le_right _ _).trans hρ)⟩
  let u : Point → ℂ := layerWave ν M q k p
  let u' : Point → ℂ := layerWave (pullDir G ν) (layerPull G ν M) q k p
  let h : Point → ℂ := gapOp ((W 0).modes (e 0)) (timeTest (κ 0) k) fun y => (c₀ y : ℂ) * u y
  let T : (Point → ℂ) → Point → ℂ := pathOp r (fun j => (W j.succ).modes (e j.succ))
    (fun j => timeTest (κ j.succ) k) fun j y => (c j y : ℂ)
  have hh : Measurable h := measurable_gapOp _
    (measurable_timeTest (hκ 0).continuous (hκc 0) k) hcC.1.continuous.measurable
      (hu k p).measurable
  have hfirst : ‖T h y - T (fun y => u' y * s₀) y‖ ≤ C * D₁ / k ^ N := by
    have h3 := herr k hk h (fun y => u' y * s₀) hh ((hu' k p).measurable.mul_const _) H
      (fun y => by
        rw [norm_mul, norm_imageSign, mul_one]
        exact hH k p y) (D₁ / k ^ (N + 6 * r)) (by positivity)
      (fun y hy => by
        have h4 := h1 y p (hy.trans hρ) hp0 (hch y hy) k hk
        rw [layerWave_pull, mul_comm (imageSign _ _)] at h4
        exact h4) y (hy.trans (min_le_right _ _))
    refine h3.trans_eq ?_
    rw [pow_add]
    field_simp
  have hsecond : ‖T (fun y => u' y * s₀) y - pathSign W g * u (pathMotion (r + 1) W e g y)‖ ≤
      D₂ / k ^ N := by
    have h3 := h2 y p (hy.trans (min_le_left _ _)) ⟨p₁, hp₁, hp.trans (min_le_left _ _)⟩ k hk
    have h4 : pathSign W g * u (pathMotion (r + 1) W e g y) =
        pathSign (fun j => W j.succ) (fun j => g j.succ) *
          u' (pathMotion r (fun j => W j.succ) (fun j => e j.succ) (fun j => g j.succ) y) *
            s₀ := by
      rw [pathSign, Fin.prod_univ_succ]
      simp only [pathMotion, u, layerWave_pull]
      change s₀ * pathSign (fun j => W j.succ) (fun j => g j.succ) * u' _ = _
      ring
    rw [h4]
    simp only [T]
    rw [pathOp_mul_const, ← sub_mul, norm_mul, norm_imageSign, mul_one]
    exact h3
  change ‖T h y - pathSign W g * u (pathMotion (r + 1) W e g y)‖ ≤ _
  rw [add_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hfirst hsecond)

/-- Existence of symmetric apertures for a path that is clear at every parameter of a compact
set. -/
theorem exists_layer_transport [FiniteDimensional ℝ P] {K : Set Dir} (hK : IsCompact K) {S : Set P}
    (hS : IsCompact S) (hne : S.Nonempty) {R : ℝ} (hR : 0 < R) : ∀ {r : ℕ} {W : Fin r → WaveModel}
      {e : Fin r → Point ≃ᵃⁱ[ℝ] Point} {g : (j : Fin r) → (W j).images.Element} {a : Fin r → ℝ}
      {x : Fin (r + 1) → Point} {ν : Dir → Point} {M : P × Dir → ℝ},
        (∀ p ∈ S, PathClear K R 0 r W e g a x ν (sliceShift M p)) →
          ContDiff ℝ ∞ ν → ContDiff ℝ ∞ M → (∀ d₀ ∈ K, ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1) →
            ∀ R' : ℝ, 0 < R' → ∃ c : Fin r → Point → ℝ, (∀ j, ContDiff ℝ ∞ (c j) ∧
              HasCompactSupport (c j) ∧ tsupport (c j) ⊆ Metric.ball (x j.castSucc) R' ∧
                c j =ᶠ[𝓝 (x j.castSucc)] 1) ∧ (∀ j d, IsAxial (c j) (x j.castSucc) d) ∧
                  ∃ δ : ℝ, 0 < δ ∧ LayerPath W e g a (x (Fin.last r)) ν M S K c δ
  | 0, W, e, g, a, x, ν, M, _, _, _, _, R', _ => by
    refine ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, 1, one_pos,
      fun q _ _ _ κ _ _ _ N => ⟨0, le_rfl, fun y p _ _ k _ => ?_⟩⟩
    simp [pathOp, pathSign, pathMotion]
  | r + 1, W, e, g, a, x, ν, M, hclear, hν, hM, hunit, R', hR' => by
    obtain ⟨p₀, hp₀⟩ := hne
    have hWall := (hclear p₀ hp₀).byImages
    obtain ⟨hW, hc0, hc1, hsep, _, _⟩ := hclear p₀ hp₀
    obtain ⟨c₀, ⟨h1, h2, h3, h4⟩, hax⟩ := exists_axial_aperture (x 0) (lt_min hR hR')
    have hC := ofReal_aperture h1 h2
    obtain ⟨δ₀, hδ₀, hstep⟩ := exists_layer_step hW (e 0) hC.1 hC.2.1 (fun y hy => hc0 y
      (Metric.ball_subset_ball (min_le_left _ _) (h3 (hC.2.2 (subset_tsupport _ hy)))))
      (a 0) hν hM hK hS hunit (x 1) (g 0) (fun d hd h hh hmem => by
        have h5 := h3 (hC.2.2 hmem)
        rw [Metric.mem_ball, dist_eq_norm] at h5
        exact absurd (h5.trans_le (min_le_left _ _)) (not_lt.mpr (hsep d hd h hh).le))
      fun p hp d hd hcrit => by
        rw [(hclear p hp).2.2.2.2.1 d hd hcrit]
        filter_upwards [h4] with y hy
        simp [hy]
    let ρ := min δ₀ (min (R / 2) R')
    have hρ : 0 < ρ := lt_min hδ₀ (lt_min (half_pos hR) hR')
    obtain ⟨c, hc, hcx, δ', hδ', hpath⟩ := exists_layer_transport hK hS ⟨p₀, hp₀⟩ hR
      (M := layerPull (imageMotion (W 0).images (e 0) (g 0)) ν M)
      (fun p hp => (hclear p hp).2.2.2.2.2)
      (contDiff_pullDir _ hν) (contDiff_layerPull _ hν hM) (fun d₀ hd => by
        filter_upwards [hunit d₀ hd] with d h5
        rw [pullDir, LinearIsometryEquiv.norm_map, h5]) ρ hρ
    refine ⟨Fin.cons c₀ c, Fin.cases ⟨h1, h2, h3.trans (Metric.ball_subset_ball
      (min_le_right _ _)), h4⟩ fun j => ⟨(hc j).1, (hc j).2.1, (hc j).2.2.1.trans
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))), (hc j).2.2.2⟩,
          Fin.cases hax hcx, min δ' ρ, lt_min hδ' hρ, ?_⟩
    refine layerPath_cons hν hM hWall h1 h2 (fun j => (hc j).1) (fun j => (hc j).2.1)
      (min_le_left _ _) (fun j y hy => ?_) (fun y hy => hc1 y ?_) hstep hpath
    · have h5 := (hc j).2.2.1 (subset_tsupport _ hy)
      rw [Metric.mem_ball, dist_eq_norm] at h5
      exact h5.le
    · rw [Metric.mem_ball, dist_eq_norm]
      refine hy.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hR))

end HearingTetrahedra.Wave.RowEvaluation
