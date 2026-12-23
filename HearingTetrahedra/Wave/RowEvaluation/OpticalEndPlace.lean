import HearingTetrahedra.Wave.RowEvaluation.OpticalEndNormal
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndWedge

/-!
# The chain at an end of an optical band

The chain of the end member starts at an arbitrarily small time before the active edge, on the
end member itself. The transverse vector of its frame is the normal of the band up to the sign.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- The velocity part of the motion of the closed path. -/
theorem mirrorMotion_linear (k l : Face) (w : Point) :
    (mirrorMotion v k l).linearIsometryEquiv w = faceTurn v k (faceTurn v l w) := rfl

/-- The component of a vector along the edge determines its products with the vectors along the
edge. -/
theorem EdgePlacement.inner_edge {i j : Face} {A : Point} {e : Point ≃ᵃⁱ[ℝ] Point}
    (he : EdgePlacement v i j A e) (hsin : Real.sin (dihedral v i j) ≠ 0) {u : Point}
    (hi : ⟪grad v i, u⟫ = 0) (hj : ⟪grad v j, u⟫ = 0) (x : Point) :
    ⟪x, u⟫ = e.linearIsometryEquiv x 2 * e.linearIsometryEquiv u 2 := by
  have h1 : e.linearIsometryEquiv u 1 = 0 := by
    have h2 := he.grad_i u
    rw [hi] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left he.pos_i.ne'
  have h0 : e.linearIsometryEquiv u 0 = 0 := by
    have h2 := he.grad_j u
    rw [hj, h1, mul_zero, sub_zero] at h2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2.symm).resolve_left he.pos_j.ne')).resolve_left hsin
  rw [← e.linearIsometryEquiv.inner_map_map x u, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [h0, h1, RCLike.inner_apply, conj_trivial]
  ring

/-- **The chain at an end of an optical band.** The end member `y` is at the foot at the time `t₀`
and arrives there along a segment; periodic rays converge to it, displaced along the normal `n`.
Then the chain starts at every small time before `t₀` on `y`, and the transverse vector of its frame
is the normal up to the sign. -/
theorem exists_opticalWedge_at (R : PhysicalRow v hv L hL) (hR : OpticalTwoMirror R.row)
    {k l : Face} (hkl : k = R.ρ 2 ∧ l = R.ρ 3 ∨ k = R.ρ 3 ∧ l = R.ρ 2) {A B P Q : Point} {κ : ℝ}
    (T : MirrorTriangle v (R.ρ 0) (R.ρ 1) k l A B P Q κ L) {P' Q' : Point}
    (T23 : MirrorTriangle v (R.ρ 0) (R.ρ 1) (R.ρ 2) (R.ρ 3) A B P' Q' κ L)
    (hopt : OpticalAngle v (R.ρ 0) (R.ρ 1) A B) {y : Path} (hy : y ∈ rays v L)
    (hvis : OrderedVisits y L (A, P, Q)) {t₀ ξ₀ : ℝ} {n : Point} (ht₀ : y t₀ = A) (hξ₀ : 0 < ξ₀)
    (line : ∃ e : Point, ‖e‖ = 1 ∧ ⟪n, e⟫ = 0 ∧ ∀ t ∈ Icc (t₀ - ξ₀) t₀, y t = y t₀ + (t - t₀) • e)
    (hn : ‖n‖ = 1) {z : ℝ → Path} (hz : Tendsto z (𝓝[>] 0) (𝓝 y))
    (hzr : ∀ᶠ s in 𝓝[>] 0, z s ∈ rays v L)
    (hzn : ∀ ξ ∈ Ioc 0 ξ₀, ∀ᶠ s in 𝓝[>] 0, z s (t₀ - ξ) = y (t₀ - ξ) + s • n) :
    ∃ e : Point ≃ᵃⁱ[ℝ] Point, ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      ∃ (r : ℕ) (W : WedgeEnd r) (O : DirectedOrbit v L) (η a b c d : ℝ),
        OpticalWedge R k l A e y x W O η a b c d ∧ O.path = timeShift y (t₀ - x) ∧
          (n = W.frame 1 ∨ n = -W.frame 1) := by
  obtain ⟨e, he⟩ := exists_edgePlacement T.independent T.ne_ij T.A_i T.A_j
  obtain ⟨x₁, hx₁, wedge⟩ := exists_opticalWedge R hR hkl T T23 he hy hvis
  obtain ⟨p, -, hnp, line⟩ := line
  refine ⟨e, min x₁ ξ₀, lt_min hx₁ hξ₀, fun x hx hxx => ?_⟩
  obtain ⟨r, W, O, η, a, b, c, d, h⟩ := wedge x hx (hxx.trans (min_le_left _ _))
  have hper := PeriodicRay.periodic hy
  have hpath : O.path = timeShift y (t₀ - x) := by
    obtain ⟨s, hs⟩ := h.orbit_shift
    obtain ⟨m, hm⟩ := h.orbit_foot (t₀ - s) (by rw [hs, timeShift_apply, sub_add_cancel, ht₀])
    refine ContinuousMap.ext fun u => ?_
    have h1 := hper.sub_zsmul_eq (x := u + (t₀ - x)) m
    rw [hs, timeShift_apply, timeShift_apply, ← h1, zsmul_eq_mul]
    congr 1
    linarith
  refine ⟨r, W, O, η, a, b, c, d, h, hpath, ?_⟩
  obtain ⟨o, hframe, f0, f1, -⟩ := h.mirrorFrame
  have hp : p = o 0 := by
    have h1 := h.orbit_base
    rw [hpath, timeShift_apply, zero_add, h.base, ← h.frame_zero, f0,
      line _ ⟨by linarith [hxx.trans (min_le_right _ _)], by linarith⟩, ht₀,
      show t₀ - x - t₀ = -x by ring, sub_eq_add_neg, ← neg_smul, add_right_inj] at h1
    exact smul_right_injective Point (neg_ne_zero.mpr hx.ne') h1
  rw [f1]
  refine band_normal T hopt hy hvis ht₀ hξ₀ (e := p) (fun t ht => by rw [line t ht, ht₀]) hn hnp hz
    hzr hzn (o.norm_eq_one 2) ?_ fun u hi hj => ?_
  · rw [hp, o.inner_eq_zero (by decide)]
  · have hsin : Real.sin (dihedral v (R.ρ 0) (R.ρ 1)) ≠ 0 := by
      obtain ⟨h1, h2⟩ := dihedral_mem_Ioo v hv _ _ T.ne_ij
      exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    have h1 := hframe.third.2.2
    have h2 := hframe.thirdImage.2.2
    rw [h.turn, mirrorMotion_linear] at h2
    rw [he.inner_edge hsin hi hj, he.inner_edge hsin hi hj, h1, h2]

end HearingTetrahedra.Wave.RowEvaluation
