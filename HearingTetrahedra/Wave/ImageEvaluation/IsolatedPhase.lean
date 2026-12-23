import HearingTetrahedra.Wave.ImageEvaluation.ChainCoordinates
import HearingTetrahedra.Wave.ImageEvaluation.PlaneMoment
import HearingTetrahedra.Wave.RowEvaluation.FreeTransport

/-!
# The phase of a chain near an isolated closed line

In the coordinates of an isolated closed line the phase of a chain is the inner product of the
transverse position and the transverse covector, and a function of the covectors and the delays.
This function and its transverse derivative are computed at the direction of the line.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The part of the phase that depends on the covectors and the delays only. The function `N` is a
smooth norm. -/
def linePhase (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (N : Point → ℝ)
    (F : (W × ℝ) ≃L[ℝ] (Fin (m + 1) → Point)) (z : W × (ℝ × (Fin (m + 1) → ℝ))) : ℝ :=
  ∑ j, (⟪F (z.1, z.2.1) j, M j 0⟫ + z.2.2 j * (1 - N (F (z.1, z.2.1) j)))

/-- The length of the closed line with directions `ν`. -/
def lineLength (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (ν : Fin (m + 1) → Point) : ℝ :=
  ∑ j, ⟪ν j, M j 0⟫

/-- A motion is its linear part followed by the translation by the image of the origin. -/
theorem motion_apply (G : Point ≃ᵃⁱ[ℝ] Point) (x : Point) :
    G x = G.linearIsometryEquiv x + G 0 := by
  simpa using G.map_vadd 0 x

variable {M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} {N : Point → ℝ} {ν : Fin (m + 1) → Point}
  {E F : (W × ℝ) ≃L[ℝ] (Fin (m + 1) → Point)}

/-- The function is smooth. -/
theorem contDiff_linePhase (hN : ContDiff ℝ ∞ N) : ContDiff ℝ ∞ (linePhase M N F) := by
  unfold linePhase
  refine ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ ∞ fun z : W × (ℝ × (Fin (m + 1) → ℝ)) => F (z.1, z.2.1) j :=
    (contDiff_apply ℝ Point j).comp (F.contDiff.comp (by fun_prop))
  exact (h1.inner ℝ contDiff_const).add
    (ContDiff.mul (by fun_prop) (contDiff_const.sub (hN.comp h1)))

/-- The phase of the chain in the coordinates. -/
theorem chainPhase_coordinates (hN : ∀ v : Point, 1 / 2 < ‖v‖ → N v = ‖v‖)
    (hEF : ∀ y t w u, ∑ j, ⟪F (w, u) j, (M j).linearIsometryEquiv (E (y, t) (j + 1)) - E (y, t) j⟫ =
      ⟪w, y⟫) (y w : W) (t u : ℝ) (s : Fin (m + 1) → ℝ) (h : ∀ j, 1 / 2 < ‖F (w, u) j‖) :
    chainPhase M (F (w, u), (E (y, t), s)) = ⟪y, w⟫ + linePhase M N F (w, (u, s)) := by
  rw [real_inner_comm, ← hEF y t w u, linePhase, ← Finset.sum_add_distrib, chainPhase]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gapVector, motion_apply (M j), hN _ (h j), ← add_assoc, ← inner_add_right]
  congr 3
  abel

/-- The total delay of a tuple on the closed line is its length. -/
theorem sum_delay_eq_length {z : MarkedPoint m} (h : UnfoldsAlong M ν z) :
    ∑ j, z.2 j = lineLength M ν := by
  have h1 : ∑ j, ⟪ν j, gapVector M z.1 j⟫ = ∑ j, z.2 j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(h j).2.1, real_inner_smul_right, real_inner_self_eq_norm_sq, (h j).1]
    ring
  have h2 (j : Fin (m + 1)) : ⟪ν j, gapVector M z.1 j⟫ =
      ⟪ν j, M j 0⟫ + (⟪ν (j + 1), z.1 (j + 1)⟫ - ⟪ν j, z.1 j⟫) := by
    rw [gapVector, motion_apply (M j), inner_sub_right, inner_add_right]
    nth_rewrite 1 [← (h j).2.2]
    rw [LinearIsometryEquiv.inner_map_map]
    ring
  have h3 : ∑ j, ⟪ν (j + 1), z.1 (j + 1)⟫ = ∑ j, ⟪ν j, z.1 j⟫ :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) fun j => ⟪ν j, z.1 j⟫
  rw [← h1]
  simp only [h2]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h3, sub_self, add_zero, lineLength]

variable (hF : ∀ t, F (0, t) = t • ν) (hν : ∀ j, ‖ν j‖ = 1)
include hF hν

/-- The function at the direction of the line. -/
theorem linePhase_zero (hN : ∀ v : Point, 1 / 2 < ‖v‖ → N v = ‖v‖) {u : ℝ} (hu : 1 / 2 < u)
    (s : Fin (m + 1) → ℝ) : linePhase M N F (0, (u, s)) =
      lineLength M ν + (1 - u) * (∑ j, s j - lineLength M ν) := by
  have h1 (j : Fin (m + 1)) : ‖u • ν j‖ = u := by
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  simp only [linePhase, hF, Pi.smul_apply]
  simp only [hN _ ((h1 _).symm ▸ hu), h1, real_inner_smul_left]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, lineLength]
  ring

/-- The transverse derivative at the direction of the line. -/
theorem firstDeriv_linePhase (hN : ContDiff ℝ ∞ N)
    (hN1 : ∀ v : Point, 1 / 2 < ‖v‖ → N =ᶠ[𝓝 v] fun w => ‖w‖) {u : ℝ} (hu : 1 / 2 < u)
    (s : Fin (m + 1) → ℝ) (e : W) : firstDeriv (linePhase M N F) e (0, (u, s)) =
      ∑ j, (⟪F (e, 0) j, M j 0⟫ - s j * ⟪ν j, F (e, 0) j⟫) := by
  have hu0 : 0 < u := by linarith
  have h1 (j : Fin (m + 1)) : ‖u • ν j‖ = u := by
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hu0]
  have hline (t : ℝ) (j : Fin (m + 1)) : F (0 + t • e, u) j = u • ν j + t • F (e, 0) j := by
    have h2 : ((0 : W) + t • e, u) = (0, u) + t • (e, (0 : ℝ)) := by simp
    rw [h2, map_add, map_smul, hF]
    rfl
  refine (hasDerivAt_line (contDiff_linePhase hN) e 0 (u, s)).unique ?_
  simp only [linePhase, hline]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h3 : HasDerivAt (fun t : ℝ => u • ν j + t • F (e, 0) j) (F (e, 0) j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (F (e, 0) j)).const_add (u • ν j)
  have h4 : HasDerivAt (fun t : ℝ => ‖u • ν j + t • F (e, 0) j‖) ⟪ν j, F (e, 0) j⟫ 0 := by
    have hp : ‖u • ν j + (0 : ℝ) • F (e, 0) j‖ ^ 2 ≠ 0 := by
      rw [zero_smul, add_zero, h1]
      positivity
    have h5 := (h3.norm_sq).sqrt hp
    simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero, h1, real_inner_smul_left] at h5
    refine h5.congr_deriv ?_
    rw [Real.sqrt_sq hu0.le]
    field_simp
  have h6 : (fun t : ℝ => N (u • ν j + t • F (e, 0) j)) =ᶠ[𝓝 0]
      fun t => ‖u • ν j + t • F (e, 0) j‖ := by
    have h7 := h3.continuousAt.tendsto
    rw [zero_smul, add_zero] at h7
    exact h7.eventually (hN1 _ ((h1 j).symm ▸ hu))
  have h8 := (h3.inner ℝ (hasDerivAt_const (0 : ℝ) (M j 0))).add
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (h4.congr_of_eventuallyEq h6)).const_mul (s j))
  refine h8.congr_deriv ?_
  simp only [inner_zero_right, zero_add]
  ring

end HearingTetrahedra.Wave.ImageEvaluation
