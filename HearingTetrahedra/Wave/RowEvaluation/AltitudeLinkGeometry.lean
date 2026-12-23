import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkGeometry
import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkSection
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustRow

/-!
# The frame at the apex

A vertex row starts at a product vertex. The edge placement of the active edge, the base normal
from the vertex and the reflection in the base face carry the frame of the section: it is the
two-mirror frame of the placement reflected in the cut, with equal azimuths.
-/

noncomputable section

open Set WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.ActiveRow HearingTetrahedra.Inverse HearingTetrahedra.AreaNormals
open Geometry HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.FirstArrival
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The reflection in the cut changes the sign of the part along the edge. -/
theorem flipCoord_azimuthParts (χ ρ α z : ℝ) :
    flipCoord 2 (azimuthParts χ ρ α z) = azimuthParts χ ρ α (-z) := by
  ext i
  rw [flipCoord_apply]
  fin_cases i <;> simp [azimuthParts]

/-- The linear part of the incoming placement after the whole motion. -/
theorem cutPlace_apexTurn_linear (e G : Point ≃ᵃⁱ[ℝ] Point) (x : Point) :
    (cutPlace e).linearIsometryEquiv ((apexTurn e G).linearIsometryEquiv x) =
      e.linearIsometryEquiv (G.linearIsometryEquiv x) := by
  have h1 := (cutPlace e).map_vsub (apexTurn e G x) (apexTurn e G 0)
  have h2 := (apexTurn e G).map_vsub x 0
  have h3 := e.map_vsub (G x) (G 0)
  have h4 := G.map_vsub x 0
  simp only [vsub_eq_sub, sub_zero, cutPlace_apexTurn] at h1 h2 h3 h4
  rw [h2, h1, ← h3, ← h4]

/-- The linear part of the incoming placement. -/
theorem cutPlace_linear (e : Point ≃ᵃⁱ[ℝ] Point) (x : Point) :
    (cutPlace e).linearIsometryEquiv x = flipCoord 2 (e.linearIsometryEquiv x) := by
  have h1 := (cutPlace e).map_vsub x 0
  have h2 := e.map_vsub x 0
  simp only [vsub_eq_sub, sub_zero] at h1 h2
  rw [h1, h2, map_sub]
  rfl

/-- **The frame for a given unit normal of the base.** The vertex goes to the origin, the normal
has no azimuthal part, and the motion is the reflection in the plane at distance `L / 2` from the
vertex along the normal. -/
theorem exists_apex_mirrorFrame {e G : Point ≃ᵃⁱ[ℝ] Point} {p n : Point} {δ a Q L : ℝ}
    (hfoot : e p = 0) (hQ : 0 < Q) (haQ : a ^ 2 + Q ^ 2 = 1)
    (hn : e.linearIsometryEquiv n = azimuthParts δ Q 0 a)
    (hpoint : ∀ s : ℝ, G (p + s • n) = p + (L - s) • n)
    (hlin : ∀ w : Point, G.linearIsometryEquiv w = w - (2 * ⟪n, w⟫) • n) (X : ℝ) :
    ∃ (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point),
      MirrorFrame (cutPlace e) δ δ a Q 0 Q X (L - X) o p₀ (apexTurn e G) ∧
        p₀ = p + X • n ∧ o 0 = -n := by
  set E := e.linearIsometryEquiv with hE
  have he (x : Point) : e x = E (x - p) := by
    have h := e.map_vsub x p
    rw [hfoot, vsub_eq_sub, vsub_eq_sub, sub_zero] at h
    exact h.symm
  let f : Fin 3 → Point := ![azimuthParts δ (-Q) 0 (-a), azimuthParts δ (-a) 0 Q,
    azimuthParts δ 0 (-1) 0]
  have hf : Orthonormal ℝ fun i => E.symm (f i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [E.symm.inner_map_map]
    fin_cases i <;> fin_cases j <;>
      simp only [f, Fin.reduceFinMk, Matrix.cons_val, inner_azimuthParts,
        Fin.reduceEq, if_true, if_false] <;>
      first | linear_combination haQ | ring
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun i => E.symm (f i)) := by
    rw [hf.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)]
  let o := OrthonormalBasis.mk hf hspan
  have ho (i : Fin 3) : o i = E.symm (f i) := by simp [o, OrthonormalBasis.coe_mk]
  have hEo (i : Fin 3) : E (o i) = f i := by rw [ho, E.apply_symm_apply]
  have hEn (s : ℝ) : E (s • n) = azimuthParts δ (s * Q) 0 (s * a) := by
    rw [map_smul, hn]
    ext i
    fin_cases i <;> simp [azimuthParts] <;> ring
  have h0 : o 0 = -n := by
    apply E.injective
    rw [hEo, map_neg, hn]
    ext i
    fin_cases i <;> simp [f, azimuthParts]
  have hnn : ⟪n, n⟫ = 1 := by
    rw [← E.inner_map_map n n, hn, inner_azimuthParts]
    linear_combination haQ
  have hturn (i : Fin 3) : (cutPlace e).linearIsometryEquiv
      ((apexTurn e G).linearIsometryEquiv (o i)) = E (o i - (2 * ⟪n, o i⟫) • n) := by
    rw [cutPlace_apexTurn_linear, hlin]
  have hfix (i : Fin 3) (hi : ⟪n, o i⟫ = 0) : E (o i - (2 * ⟪n, o i⟫) • n) = f i := by
    rw [hi, mul_zero, zero_smul, sub_zero, hEo]
  have hperp (i : Fin 3) (hi : i ≠ 0) : ⟪n, o i⟫ = 0 := by
    have h := o.inner_eq_zero hi.symm
    rw [h0, inner_neg_left, neg_eq_zero] at h
    exact h
  have h0img : E (o 0 - (2 * ⟪n, o 0⟫) • n) = azimuthParts δ Q 0 a := by
    have h : o 0 - (2 * ⟪n, o 0⟫) • n = n := by
      rw [h0, inner_neg_right, hnn]
      module
    rw [h, hn]
  have hparts (x : Point) (ρ α z : ℝ) (h : x = azimuthParts δ ρ α z) : HasParts δ x ρ α z :=
    h ▸ hasParts_azimuthParts δ ρ α z
  have hQ0 := hQ.ne'
  refine ⟨o, p + X • n, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, h0⟩
  · refine hparts _ _ _ _ ?_
    change flipCoord 2 (e (p + X • n)) = _
    rw [he, add_sub_cancel_left, hEn, flipCoord_azimuthParts]
  · rw [cutPlace_apexTurn]
    refine hparts _ _ _ _ ?_
    rw [hpoint, he, add_sub_cancel_left, hEn]
  · refine hparts _ _ _ _ ?_
    rw [cutPlace_linear, ← hE, hEo]
    simp [f, flipCoord_azimuthParts]
  · refine hparts _ _ _ _ ?_
    rw [cutPlace_linear, ← hE, hEo]
    have h1 : -(a * Q) / Q = -a := by rw [neg_div, mul_div_cancel_right₀ _ hQ0]
    have h2 : -(0 / Q) = 0 := by rw [zero_div, neg_zero]
    simp only [f, Matrix.cons_val, flipCoord_azimuthParts, h1, h2]
  · refine hparts _ _ _ _ ?_
    rw [cutPlace_linear, ← hE, hEo]
    simp [f, flipCoord_azimuthParts, hQ0]
  · refine hparts _ _ _ _ ?_
    rw [hturn, h0img]
  · refine hparts _ _ _ _ ?_
    have h1 : -(a * Q) / Q = -a := by rw [neg_div, mul_div_cancel_right₀ _ hQ0]
    have h2 : (0 : ℝ) / Q = 0 := zero_div Q
    rw [hturn, hfix 1 (hperp 1 (by decide)), h1, h2]
    rfl
  · refine hparts _ _ _ _ ?_
    rw [hturn, hfix 2 (hperp 2 (by decide))]
    simp [f, hQ0]

end HearingTetrahedra.Wave.RowEvaluation
