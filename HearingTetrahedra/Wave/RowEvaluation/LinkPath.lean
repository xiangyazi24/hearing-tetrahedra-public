import HearingTetrahedra.Wave.RowEvaluation.UnfoldedRay

/-!
# Clear paths near an arbitrary central direction

A path that unfolds to a straight ray is clear for directions near the direction of the ray. The
parameter of this direction need not be zero.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A path that is clear for translated directions is clear for the directions. -/
theorem PathClear.translate (d₀ : Dir) {K K' : Set Dir} (hK : ∀ d ∈ K', d - d₀ ∈ K) {R : ℝ}
    {z₁ : Point} : ∀ {r : ℕ} {W : Fin r → WaveModel} {e : Fin r → Point ≃ᵃⁱ[ℝ] Point}
      {g : (j : Fin r) → (W j).images.Element} {a : Fin r → ℝ} {x : Fin (r + 1) → Point}
      {ν : Dir → Point} {M : Point × Dir → ℝ},
        PathClear K R z₁ r W e g a x (fun d => ν (d₀ + d)) (fun p => M (p.1, d₀ + p.2)) →
          PathClear K' R z₁ r W e g a x ν M
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, W, e, g, a, x, ν, M, ⟨h1, h2, h3, h4, h5, h6⟩ => by
    refine ⟨h1, h2, h3, fun d hd h hh => ?_, fun d hd hc => ?_, PathClear.translate d₀ hK h6⟩
    · have h7 := h4 _ (hK d hd) h hh
      beta_reduce at h7
      rwa [add_sub_cancel] at h7
    · have h7 := h5 _ (hK d hd)
      beta_reduce at h7
      rw [add_sub_cancel] at h7
      refine h7 ?_
      have h8 := fderiv_comp_add_left (𝕜 := ℝ)
        (f := dirPhase ν M (imageMotion (W 0).images (e 0) (g 0) (x 1)) z₁) (x := d - d₀) d₀
      rw [add_sub_cancel, hc] at h8
      exact h8

/-- A path that unfolds to a ray is clear for directions near the direction `d₀` of the ray, if
the phase along the ray has only `d₀` as a critical direction. -/
theorem exists_pathClear_at {P : ℝ → Point} {z₁ : Point} {ν : Dir → Point} {M : Point × Dir → ℝ}
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hν : Continuous ν) (d₀ : Dir)
    (hP : ∀ T a, P (T + a) - a • ν d₀ = P T)
    (hcrit : ∀ T, 0 < T → ∀ d, ‖d - d₀‖ < ρ₀ →
      fderiv ℝ (dirPhase ν M (P T) z₁) d = 0 → d = d₀)
    {r : ℕ} {W : Fin r → WaveModel} {e : Fin r → Point ≃ᵃⁱ[ℝ] Point}
    {g : (j : Fin r) → (W j).images.Element} {a : Fin r → ℝ} {x : Fin (r + 1) → Point}
    {G : Point ≃ᵃⁱ[ℝ] Point} {T : ℝ} (hT : 0 < T) (h : UnfoldsTo P r W e g a x G T) :
    ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ PathClear (Metric.closedBall d₀ ρ) R z₁ r W e g a x
      (pullDir G ν) (pullShift G ν M) := by
  obtain ⟨ρ, R, hρ, hR, h1⟩ := exists_pathClear (ν := fun d => ν (d₀ + d))
    (M := fun p => M (p.1, d₀ + p.2)) (P := P) (z₁ := z₁) hρ₀ (by fun_prop)
    (fun T a => by simpa using hP T a) (fun T hT d hd hc => by
      have h2 := fderiv_comp_add_left (𝕜 := ℝ) (f := dirPhase ν M (P T) z₁) (x := d) d₀
      have h3 : fderiv ℝ (dirPhase ν M (P T) z₁) (d₀ + d) = 0 := h2.symm.trans hc
      simpa using hcrit T hT (d₀ + d) (by simpa using hd) h3) hT h
  refine ⟨ρ, R, hρ, hR, PathClear.translate d₀ (K := Metric.closedBall 0 ρ) (fun d hd => ?_) h1⟩
  rwa [mem_closedBall_zero_iff, ← dist_eq_norm]

end HearingTetrahedra.Wave.RowEvaluation
