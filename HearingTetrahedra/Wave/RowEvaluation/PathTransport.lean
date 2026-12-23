import HearingTetrahedra.Wave.RowEvaluation.KernelStep
import HearingTetrahedra.Wave.RowEvaluation.PathBounds

/-!
# Transport of a front along a path of gaps

A front passes a finite sequence of gaps treated by images. The apertures are chosen one after
the other, each one small compared with the region where the preceding one is one. The front at
the end is the front at the image of the last position under the product of the motions, with
the product of the signs.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The directions seen before a motion. -/
def pullDir (G : Point ≃ᵃⁱ[ℝ] Point) (ν : Dir → Point) (d : Dir) : Point :=
  G.linearIsometryEquiv.symm (ν d)

/-- The second part of the phase seen before a motion. -/
def pullShift (G : Point ≃ᵃⁱ[ℝ] Point) (ν : Dir → Point) (M : Point × Dir → ℝ)
    (p : Point × Dir) : ℝ := M p + ⟪ν p.2, G 0⟫

/-- The phase at a moved point. -/
theorem dirPhase_pull (G : Point ≃ᵃⁱ[ℝ] Point) (ν : Dir → Point) (M : Point × Dir → ℝ)
    (y z : Point) : dirPhase ν M (G y) z = dirPhase (pullDir G ν) (pullShift G ν M) y z := by
  funext d
  have h1 : G y = G.linearIsometryEquiv y + G 0 := by simpa using G.map_vadd 0 y
  have h2 : ⟪G.linearIsometryEquiv.symm (ν d), y⟫ = ⟪ν d, G.linearIsometryEquiv y⟫ := by
    rw [← G.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [dirPhase, dirPhase, pullDir, pullShift, h2, h1, inner_add_right]
  ring

/-- The front at a moved point. -/
theorem dirWave_pull (G : Point ≃ᵃⁱ[ℝ] Point) (ν : Dir → Point) (M : Point × Dir → ℝ)
    (q : Dir → ℂ) (k : ℝ) (z y : Point) :
    dirWave ν M q k z (G y) = dirWave (pullDir G ν) (pullShift G ν M) q k z y := by
  unfold dirWave
  rw [dirPhase_pull]

/-- The product of the motions of the chosen images. -/
def pathMotion : (r : ℕ) → (W : Fin r → WaveModel) → (Fin r → Point ≃ᵃⁱ[ℝ] Point) →
    ((j : Fin r) → (W j).images.Element) → Point → Point
  | 0, _, _, _ => id
  | r + 1, W, e, g => fun x => imageMotion (W 0).images (e 0) (g 0)
      (pathMotion r (fun j => W j.succ) (fun j => e j.succ) (fun j => g j.succ) x)

/-- The product of the signs of the chosen images. -/
def pathSign {r : ℕ} (W : Fin r → WaveModel) (g : (j : Fin r) → (W j).images.Element) : ℂ :=
  ∏ j, imageSign (W j).images (g j)

/-- The geometric conditions for a path of gaps with central positions `x`, the chosen images `g`
and the delays `a`, for directions in `K` and apertures of radius at most `R`: the apertures lie
in the chambers, no other image of a ray meets an aperture, and every stationary direction for
the central positions leads back to the preceding central position. -/
def PathClear (K : Set Dir) (R : ℝ) (z₁ : Point) : (r : ℕ) → (W : Fin r → WaveModel) →
    (Fin r → Point ≃ᵃⁱ[ℝ] Point) → ((j : Fin r) → (W j).images.Element) → (Fin r → ℝ) →
      (Fin (r + 1) → Point) → (Dir → Point) → (Point × Dir → ℝ) → Prop
  | 0, _, _, _, _, _, _, _ => True
  | r + 1, W, e, g, a, x, ν, M =>
    (W 0).ByImages ∧ (∀ y ∈ Metric.ball (x 0) R, e 0 y ∈ (W 0).images.chamber) ∧
    (∀ y ∈ Metric.ball (x 1) R, e 0 y ∈ (W 0).images.chamber) ∧
    (∀ d ∈ K, ∀ h, h ≠ g 0 →
      R < ‖imageMotion (W 0).images (e 0) h (x 1) - a 0 • ν d - x 0‖) ∧
    (∀ d ∈ K, fderiv ℝ (dirPhase ν M (imageMotion (W 0).images (e 0) (g 0) (x 1)) z₁) d = 0 →
      imageMotion (W 0).images (e 0) (g 0) (x 1) - a 0 • ν d = x 0) ∧
    PathClear K R z₁ r (fun j => W j.succ) (fun j => e j.succ) (fun j => g j.succ)
      (fun j => a j.succ) (fun j => x j.succ)
        (pullDir (imageMotion (W 0).images (e 0) (g 0)) ν)
          (pullShift (imageMotion (W 0).images (e 0) (g 0)) ν M)

/-- All gaps of a clear path are treated by images. -/
theorem PathClear.byImages {K : Set Dir} {R : ℝ} {z₁ : Point} : ∀ {r : ℕ} {W : Fin r → WaveModel}
    {e : Fin r → Point ≃ᵃⁱ[ℝ] Point} {g : (j : Fin r) → (W j).images.Element} {a : Fin r → ℝ}
    {x : Fin (r + 1) → Point} {ν : Dir → Point} {M : Point × Dir → ℝ},
      PathClear K R z₁ r W e g a x ν M → ∀ j, (W j).ByImages
  | 0, _, _, _, _, _, _, _, _, j => j.elim0
  | _ + 1, _, _, _, _, _, _, _, h, j => Fin.cases h.1 (fun j => h.2.2.2.2.2.byImages j) j

/-- The conclusion of the transport along a path with the apertures `c`. -/
def PassesPath {r : ℕ} (W : Fin r → WaveModel) (e : Fin r → Point ≃ᵃⁱ[ℝ] Point)
    (g : (j : Fin r) → (W j).images.Element) (a : Fin r → ℝ) (x₁ z₁ : Point)
    (ν : Dir → Point) (M : Point × Dir → ℝ) (K : Set Dir) (c : Fin r → Point → ℝ)
    (δ : ℝ) : Prop :=
  ∀ q : Dir → ℂ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ K →
    ∀ κ : Fin r → ℝ → ℂ, (∀ j, ContDiff ℝ ∞ (κ j)) →
      (∀ j, tsupport (κ j) ⊆ Metric.closedBall (a j) δ) → (∀ j, ∫ s, κ j s = 1) →
        ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ x z : Point, ‖x - x₁‖ ≤ δ → ‖z - z₁‖ ≤ δ →
          ∀ k : ℝ, 1 ≤ k → ‖pathOp r (fun j => (W j).modes (e j)) (fun j => timeTest (κ j) k)
            (fun j y => (c j y : ℂ)) (dirWave ν M q k z) x -
              pathSign W g * dirWave ν M q k z (pathMotion r W e g x)‖ ≤ D / k ^ N

end HearingTetrahedra.Wave.RowEvaluation
