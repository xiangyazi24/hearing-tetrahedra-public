import HearingTetrahedra.Wave.ImageEvaluation.RayMotion
import HearingTetrahedra.Wave.ImageEvaluation.SectionCover
import HearingTetrahedra.Wave.ImageEvaluation.VertexClock
import HearingTetrahedra.Wave.OrbitCover.FaceContact

/-!
# Rays up to the first active time are not run several times

A closed path of unit speed that meets all four faces of a tetrahedron is longer than the least
altitude. The barycentric coordinates at two opposite times have sum two, and the coordinate of a
face grows at most with the distance to this face. The first active time is at most twice the least
altitude, so a ray with at most this period has no smaller period.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.FirstArrival
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {l : ℝ}

private theorem abs_bary_difference_le (i : Fin 4) (x y : Point) :
    |bary v i x - bary v i y| ≤ ‖grad v i‖ * ‖x - y‖ := by
  rw [bary_sub]
  exact abs_real_inner_le_norm _ _

private theorem parallel_of_eq {g w : Point} {d : ℝ} (hg : g ≠ 0) (hw : ‖w‖ ≤ d)
    (h : ⟪g, w⟫ = ‖g‖ * d) : ∃ c : ℝ, w = c • g := by
  have hgp := norm_pos_iff.mpr hg
  have h1 : ⟪g, w⟫ = ‖g‖ * ‖w‖ := by
    refine le_antisymm (real_inner_le_norm _ _) ?_
    rw [h]
    exact mul_le_mul_of_nonneg_left hw hgp.le
  have h2 := inner_eq_norm_mul_iff_real.mp h1
  refine ⟨‖g‖⁻¹ * ‖w‖, ?_⟩
  rw [mul_smul, h2, smul_smul, inv_mul_cancel₀ hgp.ne', one_smul]

/-- The normals of two faces are not parallel. -/
private theorem grad_not_parallel (hv : AffineIndependent ℝ v) (c : ℝ) :
    grad v 1 ≠ c • grad v 0 := by
  intro h
  have h1 := bary_sub (v := v) 1 (v 1) (v 0)
  have h2 := bary_sub (v := v) 1 (v 2) (v 0)
  have h3 := bary_sub (v := v) 0 (v 1) (v 0)
  have h4 := bary_sub (v := v) 0 (v 2) (v 0)
  simp only [bary_vertex v hv] at h1 h2 h3 h4
  rw [h, real_inner_smul_left, ← h3] at h1
  rw [h, real_inner_smul_left, ← h4] at h2
  simp only [if_true, show ¬(1 : Fin 4) = 0 by decide, show ¬(0 : Fin 4) = 1 by decide,
    show ¬(1 : Fin 4) = 2 by decide, show ¬(0 : Fin 4) = 2 by decide, if_false] at h1 h2
  linarith

/-- A closed path of unit speed that meets every face is longer than the least altitude. -/
theorem minAltitude_lt_period (hv : AffineIndependent ℝ v) (hl : 0 < l) {y : Path}
    (hper : Function.Periodic y l) (hlip : LipschitzWith 1 y)
    (hface : ∀ i : Fin 4, ∃ s : ℝ, i ∈ faces v (y s)) : minAltitude v < l := by
  by_contra! hle
  have hdist (a b : ℝ) : ‖y a - y b‖ ≤ |a - b| := by
    have h1 := hlip.dist_le_mul a b
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1
  have hg (i : Fin 4) : ‖grad v i‖ * l ≤ 1 := by
    have h1 : l ≤ ‖grad v i‖⁻¹ := hle.trans (Finset.inf'_le _ (Finset.mem_univ i))
    have h2 := norm_pos_iff.mpr (FirstActive.grad_ne_zero hv i)
    calc _ ≤ ‖grad v i‖ * ‖grad v i‖⁻¹ := mul_le_mul_of_nonneg_left h1 h2.le
      _ = 1 := mul_inv_cancel₀ h2.ne'
  -- the distance of the times to the contact with a face
  have hpair (i : Fin 4) (t : ℝ) : ∃ s d d' : ℝ, i ∈ faces v (y s) ∧
      d + d' = l / 2 ∧ ‖y t - y s‖ ≤ d ∧ ‖y (t + l / 2) - y s‖ ≤ d' := by
    obtain ⟨s₀, hs₀⟩ := hface i
    obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico hl s₀ t
    rw [he] at hs₀
    rcases le_total s (t + l / 2) with h | h
    · refine ⟨s, s - t, t + l / 2 - s, hs₀, by ring, ?_, ?_⟩
      · refine (hdist _ _).trans ?_
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
      · refine (hdist _ _).trans ?_
        rw [abs_of_nonneg (by linarith)]
    · refine ⟨s, t + l - s, s - (t + l / 2), hs₀, by ring, ?_, ?_⟩
      · rw [← hper t]
        refine (hdist _ _).trans ?_
        rw [abs_of_nonneg (by linarith [hs.2])]
      · refine (hdist _ _).trans ?_
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have hbound (i : Fin 4) {x x₀ : Point} (hx₀ : i ∈ faces v x₀) {d : ℝ} (hd : ‖x - x₀‖ ≤ d) :
      bary v i x ≤ ‖grad v i‖ * d := by
    have h1 := (le_abs_self _).trans (abs_bary_difference_le (v := v) i x x₀)
    rw [mem_faces.mp hx₀, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have hsum (i : Fin 4) (t : ℝ) : bary v i (y t) + bary v i (y (t + l / 2)) ≤ 1 / 2 := by
    obtain ⟨s, d, d', hs, hd, h1, h2⟩ := hpair i t
    have h3 := hbound i hs h1
    have h4 := hbound i hs h2
    have h5 : ‖grad v i‖ * d + ‖grad v i‖ * d' = ‖grad v i‖ * l / 2 := by
      rw [← mul_add, hd]
      ring
    linarith [hg i]
  have heq (i : Fin 4) (t : ℝ) : bary v i (y t) + bary v i (y (t + l / 2)) = 1 / 2 := by
    have h1 := bary_sum v (y t)
    have h2 := bary_sum v (y (t + l / 2))
    rw [Fin.sum_univ_four] at h1 h2
    have h3 := hsum 0 t
    have h4 := hsum 1 t
    have h5 := hsum 2 t
    have h6 := hsum 3 t
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  -- in the case of equality the path moves along the normal of each face
  have hline (i : Fin 4) (t : ℝ) : ∃ c : ℝ, y (t + l / 2) - y t = c • grad v i := by
    obtain ⟨s, d, d', hs, hd, h1, h2⟩ := hpair i t
    have h3 := hbound i hs h1
    have h4 := hbound i hs h2
    have h5 : ‖grad v i‖ * d + ‖grad v i‖ * d' = ‖grad v i‖ * l / 2 := by
      rw [← mul_add, hd]
      ring
    have h6 := heq i t
    have h7 := hg i
    have e1 := bary_sub (v := v) i (y t) (y s)
    have e2 := bary_sub (v := v) i (y (t + l / 2)) (y s)
    rw [mem_faces.mp hs, sub_zero] at e1 e2
    obtain ⟨c, hc⟩ := parallel_of_eq (FirstActive.grad_ne_zero hv i) h1 (by linarith)
    obtain ⟨c', hc'⟩ := parallel_of_eq (FirstActive.grad_ne_zero hv i) h2 (by linarith)
    refine ⟨c' - c, ?_⟩
    rw [sub_smul, ← hc, ← hc']
    abel
  obtain ⟨t, ht⟩ := hface 1
  obtain ⟨c₀, h0⟩ := hline 0 t
  obtain ⟨c₁, h1⟩ := hline 1 t
  have h2 := heq 1 t
  rw [mem_faces.mp ht, zero_add] at h2
  have h3 := bary_sub (v := v) 1 (y (t + l / 2)) (y t)
  rw [mem_faces.mp ht, sub_zero, h2] at h3
  have hc : c₁ ≠ 0 := by
    intro hc
    rw [h1, hc, zero_smul, inner_zero_right] at h3
    norm_num at h3
  refine grad_not_parallel hv (c₁⁻¹ * c₀) ?_
  rw [mul_smul, ← h0, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- For every wave type the first active time is at most twice the least altitude. -/
theorem firstActive_le_two_mul_minAltitude (hv : AffineIndependent ℝ v) (hs : WaveShape v) :
    firstActive v ≤ ((2 * minAltitude v : ℝ) : WithTop ℝ) := by
  have key (hn : NonDiametral v) : firstActive v ≤ ((2 * minAltitude v : ℝ) : WithTop ℝ) := by
    refine (firstActive_le_two_mul_min_of_nonDiametral hv hn).trans (WithTop.coe_le_coe.mpr ?_)
    linarith [min_le_left (minAltitude v) (width v)]
  obtain ⟨t, hl, hh, hd⟩ := hs
  match t, hl, hh, hd with
  | .interior k, _, hh, _ =>
    exact key (HearingTetrahedra.Wave.ForbiddenArc.strict_label_nonDiametral hv k hh)
  | .triangle true, _, hh, _ =>
    exact key (HearingTetrahedra.Wave.ForbiddenArc.triangle_label_nonDiametral hv hh)
  | .pair false, _, hh, hd =>
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (altitude v)
    have hj' : minAltitude v = altitude v j := hj
    rw [hj']
    exact (firstActive_lt_altitude_of_partition hv hh (hd rfl) j).le

/-- **Rays up to the first active time have no smaller period.** -/
theorem primitive_of_periodicRay (hv : AffineIndependent ℝ v) (hs : WaveShape v) {L : ℝ}
    (hL : 0 < L) (hle : (L : WithTop ℝ) ≤ firstActive v) {y : Path} (hy : PeriodicRay v L y) {u : ℝ}
    (hu : u ∈ Ioo 0 L) : timeShift y u ≠ y := by
  intro he
  have h1 : Function.Periodic y u := fun t => by
    have := congrArg (fun p : Path => p t) he
    rwa [timeShift_apply] at this
  have h2 : Function.Periodic y (L - u) := fun t => by
    rw [← h1 (t + (L - u)), show t + (L - u) + u = t + L by ring]
    exact PeriodicRay.periodic hy t
  have hlip := lipschitz_of_periodicRay hy
  have hface := exists_mem_faces_of_periodicRay hv hL hy
  have h3 := minAltitude_lt_period hv hu.1 h1 hlip hface
  have h4 := minAltitude_lt_period hv (sub_pos.mpr hu.2) h2 hlip hface
  have h5 : L ≤ 2 * minAltitude v :=
    WithTop.coe_le_coe.mp (hle.trans (firstActive_le_two_mul_minAltitude hv hs))
  linarith

end HearingTetrahedra.Wave.ImageEvaluation
