import HearingTetrahedra.Wave.OrbitCover.EdgeLimit

/-!
# The azimuth of a ray that passes around an edge

While a ray passes around an edge without meeting it, its folded azimuth is that of the straight
line with the same angular momentum: the cosine of the scaled azimuth and its derivative satisfy
the same linear equations.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays

namespace HearingTetrahedra.Wave.OrbitCover

/-- Two solutions of the equations of a rotation with the same start agree. -/
theorem rotation_unique {ν ω a b : ℝ} (hν : 0 < ν) (hω : ω ≠ 0) {c s θ R : ℝ → ℝ}
    (hc : ∀ u ∈ Icc a b, HasDerivAt c (s u / R u) u)
    (hs : ∀ u ∈ Icc a b, HasDerivAt s (-(ν ^ 2 * c u * ω ^ 2 / R u)) u)
    (hθ : ∀ u ∈ Icc a b, HasDerivAt θ (ω / R u) u) (c0 : c a = Real.cos (ν * θ a))
    (s0 : s a = -(ν * Real.sin (ν * θ a) * ω)) :
    ∀ u ∈ Icc a b, c u = Real.cos (ν * θ u) := by
  intro u hu
  have hab : a ∈ Icc a b := ⟨le_rfl, hu.1.trans hu.2⟩
  let E : ℝ → ℝ := fun t => ν ^ 2 * ω ^ 2 * (c t - Real.cos (ν * θ t)) ^ 2 +
    (s t + ν * Real.sin (ν * θ t) * ω) ^ 2
  have hE (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt E 0 t := by
    have h1 := (hθ t ht).const_mul ν
    have h2 := (((hc t ht).fun_sub h1.cos).fun_pow 2).const_mul (ν ^ 2 * ω ^ 2)
    have h3 := ((hs t ht).fun_add ((h1.sin.const_mul ν).mul_const ω)).fun_pow 2
    refine (h2.fun_add h3).congr_deriv ?_
    norm_num
    ring
  have h1 := constant_of_has_deriv_right_zero
    (fun t ht => (hE t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hE t (Ico_subset_Icc_self ht)).hasDerivWithinAt) u hu
  have h2 : E a = 0 := by
    simp only [E, c0, s0]
    ring
  rw [h2] at h1
  have h3 : 0 < ν ^ 2 * ω ^ 2 := by positivity
  have h4 : ν ^ 2 * ω ^ 2 * (c u - Real.cos (ν * θ u)) ^ 2 = 0 := by
    have h5 : 0 ≤ ν ^ 2 * ω ^ 2 * (c u - Real.cos (ν * θ u)) ^ 2 := by positivity
    have h6 := sq_nonneg (s u + ν * Real.sin (ν * θ u) * ω)
    simp only [E] at h1
    linarith
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h4).resolve_left h3.ne'))

variable {v : Tet} {W : Set Point} (D : EdgeWedge v W)

namespace EdgeWedge

/-- **The azimuth of a passage.** If a function has the angular velocity of the ray at the start
divided by the squared distance to the edge, and the azimuth of the ray as initial value, then
it gives the cosine of the scaled azimuth of the ray. -/
theorem cosine_eq_of_turn {z : C(ℝ, Point)} {Γ : ℝ → Phase v} (hΓ : Normalized v Γ)
    (hs : ∀ u, space (Γ u) = z u) {δ : ℝ} (hδ : 0 < δ) (hW : ∀ t ∈ Icc (-δ) δ, z t ∈ W)
    (hω : along D.ang Γ (-δ) ≠ 0) {θ : ℝ → ℝ}
    (hθ : ∀ u ∈ Icc (-δ) δ, HasDerivAt θ (along D.ang Γ (-δ) / D.distSq (z u)) u)
    (h0 : θ (-δ) = (D.pos (z (-δ))).arg) :
    ∀ u ∈ Icc (-δ) δ, D.cosine (z u) = Real.cos (D.ν * θ u) := by
  have hle : -δ ≤ δ := by linarith
  have hWs (u : ℝ) (hu : u ∈ Icc (-δ) δ) : space (Γ u) ∈ W := by rw [hs]; exact hW u hu
  have hR (u : ℝ) : along (fR D) Γ u = D.distSq (z u) := by
    rw [along, ← hs, ← lift_space]
    rfl
  have hC (u : ℝ) : along (fC D) Γ u = D.cosine (z u) := by
    rw [along, ← hs, ← lift_space]
    rfl
  obtain ⟨f1, -, -⟩ := D.passage_path hΓ hs hδ hW
  have hK (u : ℝ) (hu : u ∈ Icc (-δ) δ) :
      along D.ang Γ u ^ 2 = along D.ang Γ (-δ) ^ 2 :=
    (f1 u hu).2.2.2.2.trans (f1 (-δ) (left_mem_Icc.mpr hle)).2.2.2.2.symm
  have key := rotation_unique (c := along (fC D) Γ) (s := along (fS D) Γ)
    (R := along (fR D) Γ) D.ν_pos hω
    (fun u hu => (obs_C D).hasDerivAt_along (obs_C' D) D.isOpen (flow_C D) hΓ (hWs u hu))
    (fun u hu => by
      refine ((obs_S D).hasDerivAt_along (obs_S' D) D.isOpen (flow_S D) hΓ
        (hWs u hu)).congr_deriv ?_
      rw [← hK u hu]
      change -(_ * (_ * _ - _ ^ 2) / _) = _
      rw [← shell_ang]
      rfl)
    (fun u hu => by rw [hR]; exact hθ u hu)
    (by rw [hC, h0]; rfl)
    (by
      rw [h0, ← hs, ← lift_space]
      rfl)
  intro u hu
  rw [← hC]
  exact key u hu

end EdgeWedge

end HearingTetrahedra.Wave.OrbitCover
