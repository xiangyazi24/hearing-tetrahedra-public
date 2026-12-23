import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndCircle
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndCore

/-!
# The reading of the value at the apex of the altitude band with one tie

The closed directions through the apex are those of two mirrors with equal azimuths, with the
constants `a`, `Q`, `0`, `Q`. The skew of the apex row is one and the row has unit weight, so
the running part of the value is read as the whole circle of the row.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The reading of the value at the apex with one tie.** The frozen azimuth `φ` is optical for
the sum. For the numerator and the density on the hyperplane that belong to a cutoff with support
near the central direction, the delay reads the value as `-M / (8 π)` times the glide profile plus
the whole circle of the row, where `M` is the integral of the transverse profile. -/
theorem exists_apexTie_value_reading {r : Row} (hw : r.owner.amplitude = 1)
    (hs : r.key.skew = 1) (hpole : r.fixed.isPole) {a φ L : ℝ} (hL : 0 < L)
    (haQ : a ^ 2 + r.key.Q ^ 2 = 1) (hφ : |φ| < Real.pi / 2)
    (hden : r.key.den (Real.tan φ) = 0) (hsin : Real.sin (Real.pi * r.key.nu) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ (bc : Dir → ℝ) (n : Dir → ℂ),
      ContDiff ℝ ∞ n → ContDiff ℝ ∞ (poleHalf (-1) bc) →
      tsupport bc ⊆ Metric.ball ![a, 0, 0] 1 → bc =ᶠ[𝓝 ![a, 0, 0]] 1 →
      (∀ u, poleCoord (-1) u ≠ 0 → n u =
        twoDensity r.key.nu φ φ bc u * (poleCoord (-1) u : ℂ)) →
      ∀ (M : ℝ) (ρ : ℝ → ℝ) (ε : ℝ), WindowCutoff ρ L ε →
        RapidDecay fun k => delayReading (fun T => ((T * ρ T : ℝ) : ℂ))
          (endSum L a r.key.Q 0 r.key.Q n (poleHalf (-1) bc) M) k -
            (((-(M / (8 * Real.pi)) : ℝ) : ℂ) * glideProfile L k + rowCircle χ L r k) := by
  have hQ := r.key.Qpos
  have hc : MirrorConstants a r.key.Q 0 r.key.Q := ⟨hQ, hQ, by ring, haQ⟩
  have hc₀0 : r.key.c₀ = 0 := by simp [Key.c₀, hs]
  have hc₁ : r.key.c₁ = 1 / r.key.Q := by simp [Key.c₁, hs]
  have hc₀ : r.key.den r.key.c₀ ≠ 0 := by
    intro h1
    rw [hc₀0, Key.den, Real.arctan_zero, mul_zero, Real.cos_zero, sub_eq_zero,
      mul_comm] at h1
    have h2 := Real.sin_sq_add_cos_sq (r.key.nu * Real.pi)
    rw [← h1] at h2
    rw [mul_comm] at hsin
    exact hsin (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination h2))
  have h0 : a * 0 / r.key.Q = 1 * r.key.c₀ := by rw [hc₀0]; ring
  have h1 : (1 - (0 : ℝ) ^ 2) / r.key.Q = r.key.c₁ := by rw [hc₁]; ring
  have hb : r.key.Q = r.key.Q * r.key.skew := by rw [hs, mul_one]
  obtain ⟨δ, hδ, hδ1, read⟩ := exists_single_running_read hw hc₀ hL
  refine ⟨δ, hδ, fun χ hχ bc n hn hq hbs hb1 hnum M ρ ε hρ => ?_⟩
  have hbs' : tsupport bc ⊆ Metric.ball ![a, 0, 0] (r.key.Q / r.key.Q) := by
    rwa [div_self hQ.ne']
  have hnum' : ∀ u, poleCoord (-1) u ≠ 0 → n u =
      twoDensity r.key.nu (φ + Real.arctan (1 * r.key.c₀)) (φ - Real.arctan (1 * r.key.c₀)) bc u *
        (poleCoord (-1) u : ℂ) := by
    simpa only [hc₀0, mul_zero, Real.arctan_zero, add_zero, sub_zero] using hnum
  obtain ⟨A1, A2⟩ := hc.endFirst_facts hn le_rfl ((tsupport_numer hn.continuous hnum).trans hbs')
  obtain ⟨B1, B2⟩ := hc.endPlane_facts hq le_rfl hbs' ((M / (2 * Real.pi) : ℝ) : ℂ)
  have hA0 := hc.endFirst_near hpole hφ hden (Or.inl rfl) hsin hc₀ hb h0 h1 hn hb1 hnum'
  refine end_value_of_read (C := fun k => rowCircle χ L r k) hL A1 B1 A2 B2
    (hc.endPlane_near hb1 M) (fun γ hγ hγc hγ1 => ?_) hρ
  refine circle_part_of_read (F := mirrorRunning r.key r.fixed.value)
    (m := r.key.Q * r.key.skew) hL (Or.inl rfl) (contDiffAt_mirrorRunning r.key r.fixed.value hc₀)
    (mul_pos r.key.Qpos r.key.skewPos).ne' hδ hδ1 (fun β hβ hβs hβ1 => ?_) hγ hγc hγ1 A1 A2 hA0
  simpa only [Complex.ofReal_mul] using read χ hχ β hβ hβs hβ1

end HearingTetrahedra.Wave.RowEvaluation
