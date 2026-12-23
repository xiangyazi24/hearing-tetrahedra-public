import HearingTetrahedra.Wave.RowEvaluation.BandFamily
import HearingTetrahedra.Wave.RowEvaluation.BandExpansion

/-!
# The sign of the chain of a band ray

The physical chain of a closed ray, started a little after the marks, is an unfolding of the ray.
So the product of the determinants of its motions is the determinant of the composite motion.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {m : ℕ}

/-- The marks of a cyclic tuple continued over all periods. -/
theorem exists_cyclic_times (t : Fin (m + 1) → ℝ) :
    ∃ (J : ℕ → Fin (m + 1)) (T : ℕ → ℝ), J 0 = 0 ∧ T 0 = 0 ∧ (∀ n, J (n + 1) = J n + 1) ∧
      (∀ n, T (n + 1) = T n + t (J n)) ∧ (∀ n, J (n + (m + 1)) = J n) ∧
      (∀ n, T (n + (m + 1)) = T n + ∑ j, t j) ∧ (∀ j : Fin (m + 1), J j = j) ∧
      ∀ y : ℝ → Point, Function.Periodic y (∑ j, t j) →
        ∀ n s, y (T n + s) = y (markTime t (J n) + s) := by
  have hJ1 (n : ℕ) : Fin.ofNat (m + 1) (n + 1) = Fin.ofNat (m + 1) n + 1 := by
    apply Fin.ext
    simp [Fin.val_add]
  have hJn (n : ℕ) : Fin.ofNat (m + 1) (n + (m + 1)) = Fin.ofNat (m + 1) n := by
    apply Fin.ext
    simp
  have hJv (j : Fin (m + 1)) : Fin.ofNat (m + 1) (j : ℕ) = j := by
    apply Fin.ext
    simp
  refine ⟨fun n => Fin.ofNat (m + 1) n, fun n => ∑ i ∈ Finset.range n, t (Fin.ofNat (m + 1) i),
    rfl, by simp, hJ1, fun n => Finset.sum_range_succ _ _, hJn, fun n => ?_, hJv,
    fun y hy n s => ?_⟩
  · induction n with
    | zero =>
      beta_reduce
      rw [zero_add, Finset.sum_range, Finset.range_zero, Finset.sum_empty, zero_add]
      exact Finset.sum_congr rfl fun j _ => by rw [hJv]
    | succ n ih =>
      beta_reduce at ih ⊢
      rw [show n + 1 + (m + 1) = (n + (m + 1)) + 1 by ring, Finset.sum_range_succ, ih, hJn,
        Finset.sum_range_succ]
      ring
  · beta_reduce
    induction n generalizing s with
    | zero =>
      have h1 : markTime t (Fin.ofNat (m + 1) 0) = 0 := by
        change markTime t 0 = 0
        rw [markTime, show Finset.Iio (0 : Fin (m + 1)) = ∅ from rfl, Finset.sum_empty]
      rw [Finset.range_zero, Finset.sum_empty, h1]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, ih, hJ1, ← gap_end hy, add_assoc]

/-- A line that enters the tetrahedron and starts in it is inside for a short time. -/
theorem Enters.eventually {x d : Point} (h : Enters v x d) (hx : ∀ k, 0 ≤ bary v k x) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ k, 0 < bary v k (x + s • d) := by
  refine eventually_all.mpr fun k => ?_
  have h1 (s : ℝ) : bary v k (x + s • d) = bary v k x + s * ⟪grad v k, d⟫ := by
    rw [ImageEvaluation.bary_add, real_inner_smul_right]
  rcases (hx k).lt_or_eq with h2 | h2
  · have hc : Continuous fun s : ℝ => bary v k (x + s • d) := by
      simp_rw [h1]
      fun_prop
    refine nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds ?_))
    simpa using h2
  · obtain ⟨s, hs, hs0⟩ := (h.and_eventually self_mem_nhdsWithin).exists
    have h3 := hs k
    rw [h1, ← h2, zero_add] at h3
    have h4 : 0 < ⟪grad v k, d⟫ := (mul_pos_iff_of_pos_left hs0).mp h3
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [h1, ← h2, zero_add]
    exact mul_pos hu h4

/-- In a ball with a chart a ray with the image law is the fold of a straight line. -/
theorem BandRay.eq_fold (hv : AffineIndependent ℝ v) {y : Path} (hy : BandRay v y)
    (hin : ∀ t k, 0 ≤ bary v k (y t)) {q : Point} {R : ℝ} (hq : ChartBall v q R) {a : ℝ}
    {d : Point} (hd : Leaves y a d) {b : ℝ} (hb : 0 ≤ b)
    (hball : ∀ s ∈ Icc 0 b, y (a + s) ∈ Metric.ball q R) :
    y (a + b) = fold v q (y a + b • d) := by
  obtain ⟨d', M, h⟩ := exists_transfer hv hy.lipschitz hy.law hd (a + b) (by linarith)
  have h1 : M ∈ contactGroup v (contactFaces v q) := h.mem _ fun s hs => hq.faces_mem (by
    have h2 := hball (s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [add_sub_cancel] at h2)
  have h2 := h.position
  rw [add_sub_cancel_left] at h2
  rw [← h2, hq.fold_motion hv h1]
  exact (hq.fold_eq hv (one_mem _) (x := y (a + b)) fun k _ => hin _ k).symm

/-- **The sign of a physical chain** is the determinant of the composite motion of an unfolding of
the ray. -/
theorem BandRay.exists_unfolding_of_chain (hv : AffineIndependent ℝ v) {y : Path}
    (hy : BandRay v y) (hin : ∀ t k, 0 ≤ bary v k (y t)) {t : Fin (m + 1) → ℝ}
    (hper : Function.Periodic y (∑ j, t j)) (ht : ∀ j, 0 < t j) {q : Fin (m + 1) → Point}
    {R : Fin (m + 1) → ℝ} (hq : ∀ j, ChartBall v (q j) (R j))
    (hball : ∀ j, ∀ s ∈ Icc 0 (t j), y (markTime t j + s) ∈ Metric.ball (q j) (R j))
    {d : Fin (m + 1) → Point} {M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (hM : CyclicChain v q (fun j => y (markTime t j)) d t M)
    (hd : ∀ j, Leaves y (markTime t j) (d j)) :
    ∃ (σ : ℝ) (τ : ℕ → ℝ) (d' : ℕ → Point) (N : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point),
      Unfolding v (timeShift y σ) (∑ j, t j) (m + 1) τ d' N c ∧
        motionDet (holonomy N (m + 1)) = ∏ j, motionDet (M j) := by
  obtain ⟨J, T, hJ0, hT0, hJ1, hT1, hJn, hTn, hJv, hyT⟩ := exists_cyclic_times t
  -- a common small shift
  have hsmall (j : Fin (m + 1)) : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      (∀ k, 0 < bary v k (y (markTime t j) + σ • d j)) ∧
      y (markTime t j + σ) = y (markTime t j) + σ • d j ∧
      ∀ s ∈ Icc 0 (t j + σ), y (markTime t j + s) ∈ Metric.ball (q j) (R j) := by
    obtain ⟨-, ε, hε, h1⟩ := hd j
    have h2 := Metric.mem_ball.mp (hball j (t j) ⟨(ht j).le, le_rfl⟩)
    have h3 : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        σ ∈ Ioo 0 (min ε (R j - dist (y (markTime t j + t j)) (q j))) :=
      Ioo_mem_nhdsGT (lt_min hε (by linarith))
    filter_upwards [(hy.enters_leaves (hd j)).eventually (hin _), h3] with σ h4 h5
    have h6 := h5.2.le.trans (min_le_left _ _)
    have h7 := h5.2.trans_le (min_le_right _ _)
    refine ⟨h4, h1 σ ⟨h5.1.le, h6⟩, fun s hs => ?_⟩
    rcases le_total s (t j) with h8 | h8
    · exact hball j s ⟨hs.1, h8⟩
    · rw [Metric.mem_ball]
      have h9 := hy.lipschitz.dist_le_mul (markTime t j + s) (markTime t j + t j)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_left_eq_sub,
        abs_of_nonneg (by linarith)] at h9
      linarith [hs.2, dist_triangle (y (markTime t j + s)) (y (markTime t j + t j)) (q j)]
  obtain ⟨σ, hσ, hσ0⟩ := ((eventually_all.mpr hsmall).and self_mem_nhdsWithin).exists
  have hσ0' : 0 < σ := hσ0
  have hY (n : ℕ) (s : ℝ) : timeShift y σ (T n + s) = y (markTime t (J n) + (s + σ)) := by
    change y (T n + s + σ) = _
    rw [add_assoc, hyT y hper]
  have hY0 (n : ℕ) : timeShift y σ (T n) = y (markTime t (J n)) + σ • d (J n) := by
    have h1 := hY n 0
    rw [add_zero, zero_add, (hσ (J n)).2.1] at h1
    exact h1
  refine ⟨σ, T, fun n => d (J n), fun n => M (J n), fun n => q (J n), ?_, ?_⟩
  · refine
      { count := Nat.succ_pos m
        zero := hT0
        mono := fun n => by rw [hT1]; linarith [ht (J n)]
        time_period := hTn
        dir_period := fun n => by rw [hJn]
        motion_period := fun n => by rw [hJn]
        center_period := fun n => by rw [hJn]
        chart := fun n => (hq _).chart
        center := fun n => (hq _).inside
        motion := fun n => hM.mem _
        norm := fun n => hM.unit _
        turn := fun n => by rw [hJ1]; exact (hM.carries _).2
        join := fun n => ?_
        inside := fun n k => by rw [hY0]; exact (hσ (J n)).1 k
        piece := fun n s hs => ?_
        periodic := fun s => ?_ }
    · rw [hY0, hY0, hJ1, (hM.carries (J n)).apply, hT1]
      module
    · have h1 : timeShift y σ s = y (markTime t (J n) + (s - T n + σ)) := by
        rw [← hY, add_sub_cancel]
      rw [hT1] at hs
      have h2 : s - T n + σ ∈ Icc 0 (t (J n) + σ) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨?_, fun k hk => ?_⟩
      · rw [h1, hY0, hy.eq_fold hv hin (hq (J n)) (hd (J n)) h2.1 fun u hu =>
          (hσ (J n)).2.2 u ⟨hu.1, hu.2.trans h2.2⟩]
        congr 1
        module
      · rw [h1]
        exact (hq (J n)).clear k hk _ ((hσ (J n)).2.2 _ h2)
    · change y (s + ∑ j, t j + σ) = y (s + σ)
      rw [add_right_comm, hper]
  · have h1 (n : ℕ) : motionDet (holonomy (fun n => M (J n)) n) =
        ∏ i ∈ Finset.range n, motionDet (M (J i)) := by
      induction n with
      | zero => exact motionDet_one
      | succ n ih => rw [holonomy, motionDet_mul, ih, Finset.prod_range_succ]
    rw [h1, Finset.prod_range]
    exact Finset.prod_congr rfl fun j _ => by rw [hJv]

/-- **The sign of the chain of a band ray is `-1`.** -/
theorem DirectedBand.prod_motionDet {ι : Type*} (hv : AffineIndependent ℝ v) {L width : ℝ}
    {z : ι → ℝ → Path} (hz : DirectedBand v L width z) {i : ι} {s : ℝ} (hs : s ∈ Ioo 0 width)
    {φ : ℝ} {t : Fin (m + 1) → ℝ} (hL : ∑ j, t j = L) (ht : ∀ j, 0 < t j)
    {q : Fin (m + 1) → Point} {R : Fin (m + 1) → ℝ} (hq : ∀ j, ChartBall v (q j) (R j))
    (hy : BandRay v (timeShift (z i s) φ))
    (hball : ∀ j, ∀ u ∈ Icc 0 (t j),
      timeShift (z i s) φ (markTime t j + u) ∈ Metric.ball (q j) (R j))
    {d : Fin (m + 1) → Point} {M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (hM : CyclicChain v q (fun j => timeShift (z i s) φ (markTime t j)) d t M)
    (hd : ∀ j, Leaves (timeShift (z i s) φ) (markTime t j) (d j)) :
    ∏ j, motionDet (M j) = -1 := by
  have hray := hz.rays_mem i s ⟨hs.1.le, hs.2.le⟩
  have hper : Function.Periodic (timeShift (z i s) φ) (∑ j, t j) := fun u => by
    change z i s (u + ∑ j, t j + φ) = z i s (u + φ)
    rw [hL, add_right_comm]
    exact PeriodicRay.periodic hray _
  obtain ⟨σ, τ, d', N, c, hU, hdet⟩ := hy.exists_unfolding_of_chain hv
    (fun u k => PeriodicRay.inside hray _ k) hper ht hq hball hM hd
  rw [hL] at hU
  have h1 : timeShift (timeShift (z i s) φ) σ = timeShift (z i s) (σ + φ) := by
    ext1 u
    change z i s (u + σ + φ) = z i s (u + (σ + φ))
    rw [add_assoc]
  rw [h1] at hU
  rw [← hdet]
  exact hz.odd i s hs _ _ _ _ _ _ hU

end HearingTetrahedra.Wave.RowEvaluation
