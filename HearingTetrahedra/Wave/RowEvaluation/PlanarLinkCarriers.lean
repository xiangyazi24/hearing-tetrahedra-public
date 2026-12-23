import HearingTetrahedra.Wave.RowEvaluation.PlanarFaceRayChain
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkHook
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkPlaced

/-!
# The doubled modes of the gaps of a ray in a face

The doubled chain of a ray in the face `a` consists of the odd modes at the active edge, the
doubled modes of the later gaps, and a free gap at the base point. This family has the trace of
the chain with the free gap placed at the standard origin, and its true modes on the chamber
side are the local models of the tetrahedron. The file also constructs a cutoff of the
directions that is even in the two transverse parameters.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A cutoff about the direction `![a, 0, 0]` that is even in both transverse parameters. -/
theorem exists_even_cutoff (a : ℝ) {R : ℝ} (hR : 0 < R) : ∃ b : Dir → ℝ, ContDiff ℝ ∞ b ∧
    tsupport b ⊆ Metric.ball ![a, 0, 0] R ∧ b =ᶠ[𝓝 ![a, 0, 0]] 1 ∧
      (∀ d : Dir, b ![d 0, -d 1, d 2] = b d) ∧ (∀ d : Dir, b ![d 0, d 1, -d 2] = b d) := by
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  let β : ContDiffBump (0 : ℝ) := ⟨R ^ 2 / 4, R ^ 2 / 2, by positivity, by linarith⟩
  let q : Dir → ℝ := fun d => (d 0 - a) ^ 2 + d 1 ^ 2 + d 2 ^ 2
  have hq : ContDiff ℝ ∞ q := by
    have h (i : Fin 3) : ContDiff ℝ ∞ fun d : Dir => d i := contDiff_apply ℝ ℝ i
    exact ((((h 0).sub contDiff_const).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)
  refine ⟨fun d => β (q d), β.contDiff.comp hq, ?_, ?_, fun d => ?_, fun d => ?_⟩
  · have h1 : tsupport (fun d => β (q d)) ⊆ {d | q d ≤ R ^ 2 / 2} := by
      refine closure_minimal (fun d hd => ?_) (isClosed_le hq.continuous continuous_const)
      have h2 : q d ∈ Function.support β := hd
      rw [β.support_eq, mem_ball_zero_iff, Real.norm_eq_abs] at h2
      exact (le_abs_self _).trans h2.le
    refine h1.trans fun d (hd : q d ≤ R ^ 2 / 2) => ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hR]
    have h3 (x : ℝ) (hx : x ^ 2 ≤ R ^ 2 / 2) : |x| < R :=
      abs_lt_of_sq_lt_sq (by linarith) hR.le
    have h4 := sq_nonneg (d 0 - a)
    have h5 := sq_nonneg (d 1)
    have h6 := sq_nonneg (d 2)
    simp only [q] at hd
    intro i
    fin_cases i
    · exact h3 (d 0 - a) (by linarith)
    · change |d 1 - 0| < R
      rw [sub_zero]
      exact h3 (d 1) (by linarith)
    · change |d 2 - 0| < R
      rw [sub_zero]
      exact h3 (d 2) (by linarith)
  · have h1 : ∀ᶠ d in 𝓝 (![a, 0, 0] : Dir), q d < R ^ 2 / 4 :=
      hq.continuous.continuousAt.eventually_lt continuousAt_const (by simpa [q] using hR2)
    filter_upwards [h1] with d hd
    refine β.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hd.le
  · simp [q]
  · simp [q]

/-- A wedge mode vanishes off the upper half space of the placed coordinates. -/
theorem wedge_mode_zero {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) (e : Point ≃ᵃⁱ[ℝ] Point)
    (a : ModeIndex) {x : Point} (hx : e x 1 ≤ 0) : ((WaveModel.wedge β).modes e).mode a x = 0 :=
  wedgeFamily_zero hβ a hx

/-- The wedge modes are the odd modes of the edge on the upper side. -/
theorem wedge_mode_eq_indicator {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) (e : Point ≃ᵃⁱ[ℝ] Point)
    {H : Set Point} (hH : ∀ x, x ∈ H ↔ 0 < e x 1) (a : ModeIndex) (x : Point) :
    ((WaveModel.wedge β).modes e).mode a x = H.indicator ((placedOddModes β e).mode a) x := by
  by_cases hx : 0 < e x 1
  · have h1 : e (faceReflection e x) 1 ≤ 0 := by
      rw [apply_faceReflection, flipCoord_apply, if_pos rfl]
      linarith
    have h2 : (placedOddModes β e).mode a x = ((WaveModel.wedge β).modes e).mode a x -
        ((WaveModel.wedge β).modes e).mode a (faceReflection e x) := rfl
    rw [indicator_of_mem ((hH x).mpr hx), h2, wedge_mode_zero hβ e a h1, sub_zero]
  · rw [indicator_of_notMem (fun h => hx ((hH x).mp h)),
      wedge_mode_zero hβ e a (not_lt.mp hx)]

/-- The reflection in the placed coordinates exchanges the two sides almost everywhere. -/
theorem ae_faceReflection_side (e : Point ≃ᵃⁱ[ℝ] Point) {H : Set Point}
    (hH : ∀ x, x ∈ H ↔ 0 < e x 1) :
    ∀ᵐ y : Point, faceReflection e y ∈ H ↔ y ∉ H := by
  have hae : ∀ᵐ x : Point, x 1 ≠ 0 := by
    exact (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae
      (Measure.ae_eval_ne (μ := fun _ : Fin 3 => (volume : Measure ℝ)) 1 0)
  have hmp : MeasurePreserving (fun y => e y) := by
    have h1 : (fun y => e y) = fun y => e.linearIsometryEquiv y + e 0 := by
      funext y
      simpa using e.map_vadd 0 y
    rw [h1]
    exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving
  filter_upwards [hmp.quasiMeasurePreserving.ae hae] with y hy
  rw [hH, hH, apply_faceReflection, flipCoord_apply, if_pos rfl, neg_pos, not_lt]
  exact ⟨fun h => h.le, fun h => h.lt_of_ne hy⟩

variable {n : ℕ}

/-- The family of doubled modes: the odd modes of the first gap, the later gaps, and a free gap
placed by `e`. -/
def doubledFamily (first : GapModes) (later : Fin (n + 1) → GapModes) (e : Point ≃ᵃⁱ[ℝ] Point) :
    Fin (n + 3) → GapModes :=
  Fin.cons first (Fin.snoc later (WaveModel.free.modes e))

/-- **Moving the last free gap** to the standard origin does not change the trace. -/
theorem chainTrace_doubledFamily (first : GapModes) (later : Fin (n + 1) → GapModes)
    (e : Point ≃ᵃⁱ[ℝ] Point) (w : MarkedPoint (n + 2) → ℂ) (k : ℝ) :
    chainTrace (doubledFamily first later e) w k =
      chainTrace (doubledFamily first later (AffineIsometryEquiv.refl ℝ Point)) w k := by
  set F := doubledFamily first later (AffineIsometryEquiv.refl ℝ Point) with hF
  set G := doubledFamily first later e with hG
  have h : ∀ j : Fin (n + 3), ∃ τ : ModeIndex ≃ᵐ ModeIndex, ∃ z : ModeIndex → ℂ,
      MeasurePreserving τ (G j).measure (F j).measure ∧
        (∀ a, (G j).frequency a = (F j).frequency (τ a)) ∧
          (∀ a x, (G j).mode a x = z a * (F j).mode (τ a) x) ∧ ∀ a, ‖z a‖ = 1 := by
    have same (j : Fin (n + 3)) (hj : G j = F j) : ∃ τ : ModeIndex ≃ᵐ ModeIndex,
        ∃ z : ModeIndex → ℂ, MeasurePreserving τ (G j).measure (F j).measure ∧
          (∀ a, (G j).frequency a = (F j).frequency (τ a)) ∧
            (∀ a x, (G j).mode a x = z a * (F j).mode (τ a) x) ∧ ∀ a, ‖z a‖ = 1 := by
      refine ⟨MeasurableEquiv.refl _, fun _ => 1, ?_, fun a => ?_, fun a x => ?_, fun _ => by simp⟩
      · rw [hj]
        exact MeasurePreserving.id _
      · rw [hj]
        rfl
      · rw [hj, one_mul]
        rfl
    refine Fin.cases (same 0 rfl) (fun j => Fin.lastCases ?_ (fun j => ?_) j)
    · have h1 : G (Fin.last (n + 1)).succ = WaveModel.free.modes e := by
        simp [hG, doubledFamily]
      have h2 : F (Fin.last (n + 1)).succ =
          WaveModel.free.modes (AffineIsometryEquiv.refl ℝ Point) := by
        simp [hF, doubledFamily]
      rw [h1, h2]
      obtain ⟨τ, z, h3, h4, h5, h6⟩ := free_placement e
      exact ⟨τ, z, h3, h4, h5, h6⟩
    · exact same _ (by simp [hF, hG, doubledFamily])
  choose τ z h1 h2 h3 h4 using h
  exact chainTrace_reindex F G τ z h1 h2 h3 h4 w k

end HearingTetrahedra.Wave.RowEvaluation
