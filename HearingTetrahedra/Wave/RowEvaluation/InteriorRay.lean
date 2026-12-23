import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedCompressed
import HearingTetrahedra.Wave.OrbitCover.FaceContact

/-!
# Rays in the interior of a tetrahedron

A periodic ray is straight as long as it stays in the interior. A path of speed at most one that
covers the distance between two points in the time equal to this distance is straight.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.CompressedRays
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- In the interior the position at the middle of a time interval is the middle position. -/
theorem symmetric_step {v : Fin 4 → Point} {L : ℝ} {y : Path} (hy : y ∈ rays v L) {t₀ δ : ℝ}
    (hδ : 0 < δ) (h : ∀ t, |t - t₀| ≤ δ → ∀ k, 0 < bary v k (y t)) :
    y (t₀ + δ) + y (t₀ - δ) = (2 : ℝ) • y t₀ := by
  obtain ⟨Γ, hΓ, -, hs⟩ := periodicRay_shiftPath hy t₀
  have h1 (w : Point) := uniform_motion hΓ (I := ∅) (w := w)
    (fun k hk => (Set.notMem_empty k hk).elim) hδ (fun t ht k _ => by
      rw [hs]
      refine h (t + t₀) ?_ k
      rw [add_sub_cancel_right]
      exact abs_le.mpr ht)
  have h2 := inner_self_eq_zero.mp (h1 _)
  rw [hs, hs, hs, sub_eq_zero] at h2
  have h3 : y (δ + t₀) + y (-δ + t₀) = (2 : ℝ) • y (0 + t₀) := h2
  rwa [zero_add, neg_add_eq_sub, add_comm δ] at h3

/-- **A ray continues along its line in the interior.** Here `σ` is the direction of time. -/
theorem continue_line {v : Fin 4 → Point} {L : ℝ} {y : Path} (hy : y ∈ rays v L) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {t₀ δ₀ x : ℝ} (hδ₀ : 0 < δ₀) (_hx : 0 < x) {p d : Point}
    (hline : ∀ s ∈ Icc (-δ₀) 0, y (t₀ + σ * s) = p + s • d)
    (hin : ∀ s ∈ Ico 0 x, ∀ k, 0 < bary v k (p + s • d)) :
    ∀ s ∈ Icc 0 x, y (t₀ + σ * s) = p + s • d := by
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  let F : ℝ → Point := fun s => y (t₀ + σ * s) - (p + s • d)
  have hF : Continuous F := (y.continuous.comp (by fun_prop)).sub (by fun_prop)
  let S : Set ℝ := {s | ∀ r, -δ₀ ≤ r → F (min r s) = 0}
  have hSc : IsClosed S := by
    have h1 : S = ⋂ r, ⋂ _ : -δ₀ ≤ r, {s | F (min r s) = 0} := by
      ext s
      simp [S]
    rw [h1]
    exact isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_eq (hF.comp (continuous_const.min continuous_id)) continuous_const
  have hS {s : ℝ} (hs : s ∈ S) {r : ℝ} (h1 : -δ₀ ≤ r) (h2 : r ≤ s) :
      y (t₀ + σ * r) = p + r • d := by
    have h3 := hs r h1
    rw [min_eq_left h2] at h3
    exact sub_eq_zero.mp h3
  have h0 : (0 : ℝ) ∈ S := fun r hr => sub_eq_zero.mpr
    (hline _ ⟨le_min hr (by linarith), min_le_right _ _⟩)
  have hstep : ∀ s ∈ S ∩ Ico 0 x, S ∈ 𝓝[>] s := by
    rintro s ⟨hs, hs0⟩
    have hopen : IsOpen {z : Point | ∀ k, 0 < bary v k z} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_bary k)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ (hin s hs0)
    have hnew : ∀ s', s < s' → s' < s + min (ε / 2) δ₀ → F s' = 0 := by
      intro s' h1 h2
      have h3 : s' - s < ε / 2 ∧ s' - s < δ₀ := lt_min_iff.mp (by linarith)
      have h4 := symmetric_step hy (t₀ := t₀ + σ * s) (sub_pos.mpr h1) (fun t ht => by
        apply hball
        have h5 := (lipschitz_of_periodicRay hy).dist_le_mul t (t₀ + σ * s)
        rw [hS hs (by linarith [hs0.1]) le_rfl, NNReal.coe_one, one_mul, Real.dist_eq] at h5
        rw [Metric.mem_ball]
        linarith)
      have h5 : y (t₀ + σ * s') + y (t₀ + σ * (2 * s - s')) = (2 : ℝ) • y (t₀ + σ * s) := by
        rcases hσ with rfl | rfl
        · convert h4 using 3 <;> ring_nf
        · rw [add_comm]
          convert h4 using 3 <;> ring_nf
      rw [hS hs (r := 2 * s - s') (by linarith [hs0.1]) (by linarith),
        hS hs (by linarith [hs0.1]) le_rfl] at h5
      apply sub_eq_zero.mpr
      rw [eq_sub_of_add_eq h5]
      module
    refine mem_nhdsWithin.mpr ⟨Iio (s + min (ε / 2) δ₀), isOpen_Iio, by
      simp only [mem_Iio]
      linarith [lt_min (half_pos hε) hδ₀], ?_⟩
    rintro s' ⟨h1, h2⟩ r hr
    by_cases h3 : min r s' ≤ s
    · have h4 := hS hs (r := min r s') (le_min hr (by
        have : s < s' := h2
        linarith [hs0.1])) h3
      exact sub_eq_zero.mpr h4
    · exact hnew _ (not_le.mp h3) ((min_le_right _ _).trans_lt h1)
  have h1 := IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hSc.inter isClosed_Icc) h0 hstep
  intro s hs
  exact hS (h1 hs) (by linarith [hs.1]) le_rfl

/-- A path of speed at most one that covers a distance in the shortest time is straight. -/
theorem line_of_lipschitz {y : Path} (hy : LipschitzWith 1 y) {a b : ℝ} {p d : Point}
    (hd : ‖d‖ = 1) (ha : y a = p) (hb : y b = p + (b - a) • d) :
    ∀ t ∈ Icc a b, y t = p + (t - a) • d := by
  intro t ht
  have h1 := hy.dist_le_mul t a
  have h2 := hy.dist_le_mul b t
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (by linarith [ht.1]), dist_eq_norm,
    ha] at h1
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (by linarith [ht.2]), dist_eq_norm,
    hb] at h2
  set w := y t - p with hw
  have h3 : p + (b - a) • d - y t = (b - a) • d - w := by
    rw [hw]
    abel
  rw [h3] at h2
  have hdd : ⟪d, d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hd, one_pow]
  have h4 : (b - a) - ⟪w, d⟫ ≤ b - t := by
    have h5 := (real_inner_le_norm ((b - a) • d - w) d).trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg d))
    rwa [inner_sub_left, real_inner_smul_left, hdd, hd, mul_one, mul_one] at h5
  have h5 : ‖w - (t - a) • d‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hd, mul_one, Real.norm_eq_abs, sq_abs]
    have h6 : ‖w‖ ^ 2 ≤ (t - a) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) h1 2
    nlinarith [ht.1]
  have h6 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h5 (sq_nonneg _))
  rw [← sub_eq_zero.mp (norm_eq_zero.mp h6), hw, add_sub_cancel]

end HearingTetrahedra.Wave.RowEvaluation
