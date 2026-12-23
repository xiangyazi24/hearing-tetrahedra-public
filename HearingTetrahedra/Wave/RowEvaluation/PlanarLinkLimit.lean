import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkChart
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorRegular
import HearingTetrahedra.Wave.RowEvaluation.PlanarAltitudeSectionReads

/-!
# The integral over the closed directions of a planar orbit

On the closed directions of a ray lying in a face, the front density with both azimuths zero is
the running wedge term minus its value at zero. The integral over these directions for one
directed orbit, with the factor one half of the face, is half of the circle integral of the row,
and the two directed orbits give the whole row.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The front density at a face on the closed directions of the chart with no third frame
component is the centred running wedge term. -/
theorem frontDensity_planarClosed (K : Key) {a u : ℝ} (ha2 : a ^ 2 = 1 - K.Q ^ 2)
    (hu : u ^ 2 < 1) : frontDensity K.nu 0 0 (mirrorClosed a K.Q 0 K.Q u) =
      centeredSineDensity K (1 / K.Q) (K.wedge 0) u := by
  have hQ := K.Qpos
  set s := Real.sqrt (1 - u ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = 1 - u ^ 2 := by rw [hs, Real.sq_sqrt (by linarith)]
  have hd : mirrorClosed a K.Q 0 K.Q u = ![a * s, -u, u] := by
    unfold mirrorClosed
    rw [← hs]
    funext i
    fin_cases i <;> simp [neg_div, mul_div_cancel_left₀ _ hQ.ne']
  have hrad (g : ℝ) (hg : g ^ 2 = u ^ 2) : radialCosine (a * s) g = K.Q * s := by
    rw [radialCosine, show 1 - (a * s) ^ 2 - g ^ 2 = (K.Q * s) ^ 2 by
      rw [mul_pow, mul_pow, hg, ha2, hs2]
      ring, Real.sqrt_sq (mul_pos hQ hs0).le]
  have ht : (1 / K.Q) * circleTangent u = u / (K.Q * s) := by
    rw [circleTangent, ← hs]
    field_simp
  have heven (x : ℝ) : angularKernel K.nu (-x) = angularKernel K.nu x := by
    unfold angularKernel
    rw [mul_neg, Real.cos_neg]
  have h0 : angularKernel K.nu 0 = K.wedge 0 := by
    have h := angularKernel_arctan K 0
    rwa [Real.arctan_zero, mul_zero] at h
  rw [hd, frontDensity, centeredSineDensity, ht]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [rayAzimuth, rayAzimuth, hrad (-u) (neg_sq u), hrad u rfl, neg_div, Real.arctan_neg,
    zero_add, zero_add]
  rw [show -Real.arctan (u / (K.Q * s)) - Real.arctan (u / (K.Q * s)) =
      -(2 * Real.arctan (u / (K.Q * s))) by ring, neg_add_cancel, heven,
    angularKernel_arctan, h0]

/-- **The integral over the closed directions of one directed planar orbit** is half of the row
circle, up to rapid decay. -/
theorem exists_planarRunning_read {r : Row} (hp : PlanarRow r) {L : ℝ} (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β →
      tsupport β ⊆ Metric.ball 0 δ → β =ᶠ[𝓝 0] 1 →
        RapidDecay fun k => Complex.I * L / (8 * Real.pi * r.key.Q) *
          (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
            (β u * ((centeredSineDensity r.key (1 / r.key.Q) (r.key.wedge 0) u : ℝ) : ℂ))) -
          (1 / 2 : ℂ) * rowCircle χ L r k := by
  obtain ⟨δ, hδ, hδ1, h⟩ := exists_matchedAngular_read r.key r.key.Q (1 / r.key.Q)
    (r.key.wedge 0) ((-1) * (-1) * (1 / 2)) hL
  refine ⟨δ, hδ, hδ1, fun χ hχ β hβ hβs hβ1 => ?_⟩
  refine (congrArg RapidDecay (funext fun k => ?_)).mp (h χ hχ β hβ hβs hβ1)
  rw [← planarDirectedSection_eq_half_rowCircle hp L χ k]
  unfold planarDirectedSection
  congr 2
  have hQ : (r.key.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.key.Qpos.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

end HearingTetrahedra.Wave.RowEvaluation
