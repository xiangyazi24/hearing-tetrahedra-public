import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedPath
import HearingTetrahedra.Wave.ImageEvaluation.ContactGroup
import HearingTetrahedra.Wave.ImageEvaluation.ImageFold

/-!
# Folded lines and their displacement

A closed path that consists of folded straight pieces, one for each contact, and passes from one
piece to the next at interior places by a motion of the contact group, can be displaced by every
small vector that is fixed by the composite of these motions. The displaced paths are periodic
rays that follow the image law.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {x₀ : Point}

/-- A motion moves a translate by the linear part. -/
theorem motion_add (M : Point ≃ᵃⁱ[ℝ] Point) (a w : Point) :
    M (a + w) = M a + M.linearIsometryEquiv w := by
  have h := M.map_vadd a w
  rwa [vadd_eq_add, vadd_eq_add, add_comm w, add_comm (M.linearIsometryEquiv w)] at h

private theorem affine_side (a b : ℝ) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ a + s * b) ∨ (∀ᶠ s in 𝓝[>] (0 : ℝ), a + s * b < 0) := by
  have hc : Continuous fun s : ℝ => a + s * b := by fun_prop
  have h0 : Filter.Tendsto (fun s : ℝ => a + s * b) (𝓝[>] 0) (𝓝 a) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr (h0.eventually (gt_mem_nhds h))
  · subst h
    rcases le_or_gt 0 b with hb | hb
    · refine Or.inl (eventually_nhdsWithin_of_forall fun s hs => ?_)
      rw [zero_add]
      exact mul_nonneg (le_of_lt hs) hb
    · refine Or.inr (eventually_nhdsWithin_of_forall fun s hs => ?_)
      rw [zero_add]
      exact mul_neg_of_pos_of_neg hs hb
  · exact Or.inl ((h0.eventually (lt_mem_nhds h)).mono fun _ h => h.le)

/-- On each side of a point of a line one motion of the group folds the line. -/
theorem exists_fold_side (hv : AffineIndependent ℝ v) (hch : HasChart v x₀)
    (hin : ∀ k, 0 ≤ bary v k x₀) (z p : Point) :
    ∃ M ∈ contactGroup v (contactFaces v x₀), ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Icc (0 : ℝ) δ, fold v x₀ (z + s • p) = M (z + s • p) := by
  obtain ⟨I, U, e, h⟩ := hch
  have hfin := finite_contactGroup h
  have hex : ∃ M ∈ contactGroup v (contactFaces v x₀),
      ∀ᶠ s in 𝓝[>] (0 : ℝ), M (z + s • p) ∈ closedCone v x₀ := by
    by_contra! hcon
    have hall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ M ∈ (contactGroup v (contactFaces v x₀) :
        Set (Point ≃ᵃⁱ[ℝ] Point)), M (z + s • p) ∉ closedCone v x₀ := by
      refine (hfin.eventually_all).mpr fun M hM => ?_
      have hside (k : Fin 4) : (∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ bary v k (M (z + s • p))) ∨
          (∀ᶠ s in 𝓝[>] (0 : ℝ), bary v k (M (z + s • p)) < 0) := by
        have he (s : ℝ) : bary v k (M (z + s • p)) =
            bary v k (M z) + s * ⟪grad v k, M.linearIsometryEquiv p⟫ := by
          rw [motion_add, map_smul, bary_add, real_inner_smul_right]
        simp_rw [he]
        exact affine_side _ _
      by_cases hgood : ∀ k ∈ contactFaces v x₀,
          ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ bary v k (M (z + s • p))
      · have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), M (z + s • p) ∈ closedCone v x₀ :=
          (Filter.eventually_all_finset _).mpr hgood
        have h2 := hcon M hM
        exact (h2 (h1.mono fun _ h => not_not.mpr h)).elim
      · push Not at hgood
        obtain ⟨k, hk, hbad⟩ := hgood
        exact ((hside k).resolve_left fun h => hbad (h.mono fun _ h => not_lt.mpr h)).mono fun s hs hmem => not_le.mpr hs (hmem k hk)
    obtain ⟨s, hs⟩ := hall.exists
    obtain ⟨⟨M, hM, hMz⟩, hf⟩ := fold_spec hv h (z + s • p)
    exact hs M hM (hMz ▸ hf)
  obtain ⟨M, hM, hev⟩ := hex
  have hev' : ∀ᶠ s in 𝓝[>] (0 : ℝ), fold v x₀ (z + s • p) = M (z + s • p) :=
    hev.mono fun s hs => fold_eq hv h hin hM hs
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev'
  refine ⟨M, hM, u, hu, fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with h0 | h0
  · subst h0
    have h1 : Filter.Tendsto (fun s : ℝ => M (z + s • p)) (𝓝[>] 0) (𝓝 (M (z + (0:ℝ) • p))) :=
      (M.continuous.comp (by fun_prop : Continuous fun s : ℝ => z + s • p)).continuousWithinAt
    have h2 : M (z + (0:ℝ) • p) ∈ closedCone v x₀ := by
      intro k hk
      have hc : Continuous (bary v k) := by
        unfold bary
        fun_prop
      exact ge_of_tendsto ((hc.tendsto _).comp h1) (hev.mono fun _ h => h k hk)
    exact fold_eq hv h hin hM h2
  · exact hsub ⟨h0, hs.2⟩

private theorem linear_fixes (hv : AffineIndependent ℝ v) {J : Finset Face} {w : Point}
    (hw : ∀ k ∈ J, ⟪grad v k, w⟫ = 0) {N : Point ≃ᵃⁱ[ℝ] Point} (hN : N ∈ contactGroup v J) :
    N.linearIsometryEquiv w = w := by
  have key : ∀ x, N (x + w) = N x + w := by
    induction hN using Subgroup.closure_induction with
    | mem F hF =>
      obtain ⟨k, hk, rfl⟩ := hF
      intro x
      rw [faceReflect_formula hv, faceReflect_formula hv, bary_add, hw k hk, add_zero]
      abel
    | one => exact fun _ => rfl
    | mul F G _ _ hF hG =>
      intro x
      change F (G (x + w)) = F (G x) + w
      rw [hG, hF]
    | inv F _ hF =>
      intro x
      have h1 : F (F⁻¹ x + w) = x + w := by
        rw [hF]
        change (F * F⁻¹) x + w = x + w
        rw [mul_inv_cancel]
        rfl
      have h2 := congrArg (F⁻¹ : Point ≃ᵃⁱ[ℝ] Point) h1
      have h3 : ∀ a, F⁻¹ (F a) = a := fun a => by
        change (F⁻¹ * F) a = a
        rw [inv_mul_cancel]
        rfl
      rw [h3] at h2
      exact h2.symm
  have h := key 0
  rw [motion_add] at h
  exact add_left_cancel h

/-- **A folded line is a ray with the image law.** Near a time at which a path is the fold of a
unit speed line, it reflects and follows the image law. -/
theorem reflectsAt_of_fold (hv : AffineIndependent ℝ v) (hch : HasChart v x₀)
    (hin : ∀ k, 0 ≤ bary v k x₀) {y : ℝ → Point} {t δ : ℝ} (hδ : 0 < δ) {z p : Point}
    (hp : ‖p‖ = 1) (hy : ∀ s ∈ Icc (t - δ) (t + δ), y s = fold v x₀ (z + (s - t) • p)) :
    ReflectsAt v y t ∧ ∃ M ∈ contactGroup v (contactFaces v (y t)), ∃ η : ℝ, 0 < η ∧
      ∀ s ∈ Ioo (t - η) t, ∀ u ∈ Ioo t (t + η), dist (y s) (M (y u)) = u - s := by
  obtain ⟨M, hM, δ₁, hδ₁, hr⟩ := exists_fold_side hv hch hin z p
  obtain ⟨N, hN, δ₂, hδ₂, hl⟩ := exists_fold_side hv hch hin z (-p)
  set η := min δ (min δ₁ δ₂) with hη
  have hη0 : 0 < η := lt_min hδ (lt_min hδ₁ hδ₂)
  have h1 : η ≤ δ := min_le_left _ _
  have h2 : η ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : η ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hR : ∀ s ∈ Icc t (t + η), y s = M (z + (s - t) • p) := fun s hs => by
    rw [hy s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    exact hr _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hLf : ∀ s ∈ Icc (t - η) t, y s = N (z + (s - t) • p) := fun s hs => by
    rw [hy s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    have h4 : (s - t) • p = (t - s) • (-p) := by
      rw [smul_neg, ← neg_smul, neg_sub]
    rw [h4]
    exact hl _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hMt : y t = M z := by
    have h := hR t ⟨le_rfl, by linarith⟩
    rwa [sub_self, zero_smul, add_zero] at h
  have hNt : y t = N z := by
    have h := hLf t ⟨by linarith, le_rfl⟩
    rwa [sub_self, zero_smul, add_zero] at h
  have hRl : ∀ s ∈ Icc t (t + η), y s = y t + (s - t) • M.linearIsometryEquiv p := fun s hs => by
    rw [hR s hs, motion_add, map_smul, hMt]
  have hLl : ∀ s ∈ Icc (t - η) t, y s = y t + (s - t) • N.linearIsometryEquiv p := fun s hs => by
    rw [hLf s hs, motion_add, map_smul, hNt]
  -- the two motions differ by an element of the stabilizer of the position
  have hstab : M * N⁻¹ ∈ contactGroup v
      ((contactFaces v x₀).filter fun k => bary v k (y t) = 0) := by
    obtain ⟨I, U, e, h⟩ := hch
    have hcone : y t ∈ closedCone v x₀ := by
      rw [hy t ⟨by linarith, by linarith⟩]
      exact (fold_spec hv h _).2
    refine mem_stabilizer hv h hin hcone (mul_mem hM (inv_mem hN)) ?_
    have h4 : N⁻¹ (y t) = z := by
      rw [hNt]
      change (N⁻¹ * N) z = z
      rw [inv_mul_cancel]
      rfl
    exact (congrArg M h4).trans hMt.symm
  have hMN : ∀ w, M w = (M * N⁻¹) (N w) := fun w => by
    have h4 : N⁻¹ (N w) = w := by
      change (N⁻¹ * N) w = w
      rw [inv_mul_cancel]
      rfl
    exact (congrArg M h4).symm
  have hlin : M.linearIsometryEquiv p =
      (M * N⁻¹).linearIsometryEquiv (N.linearIsometryEquiv p) := by
    have h4 := hMN (z + p)
    rw [motion_add, motion_add N, motion_add (M * N⁻¹), ← hMN z] at h4
    exact add_left_cancel h4
  constructor
  · refine ⟨N.linearIsometryEquiv p, M.linearIsometryEquiv p, η, hη0, hLl, hRl,
      (N.linearIsometryEquiv.norm_map p).trans hp, (M.linearIsometryEquiv.norm_map p).trans hp,
      fun w hw => ?_⟩
    have hfix : (M * N⁻¹).linearIsometryEquiv w = w :=
      linear_fixes hv (fun k hk => hw k (mem_faces.mpr (Finset.mem_filter.mp hk).2)) hstab
    conv_rhs => rw [hlin, ← hfix]
    rw [LinearIsometryEquiv.inner_map_map]
  · have hmem : (M * N⁻¹)⁻¹ ∈ contactGroup v (contactFaces v (y t)) := by
      refine inv_mem (contactGroup_mono v (fun k hk => ?_) hstab)
      simpa [contactFaces] using (Finset.mem_filter.mp hk).2
    refine ⟨_, hmem, η, hη0, fun s hs u hu => ?_⟩
    have hsI : s ∈ Icc (t - η) t := ⟨hs.1.le, hs.2.le⟩
    have huI : u ∈ Icc t (t + η) := ⟨hu.1.le, hu.2.le⟩
    have h4 : (M * N⁻¹)⁻¹ (y u) = N (z + (u - t) • p) := by
      rw [hR u huI, hMN]
      change ((M * N⁻¹)⁻¹ * (M * N⁻¹)) _ = _
      rw [inv_mul_cancel]
      rfl
    rw [h4, hLf s hsI, N.dist_map, dist_eq_norm,
      show z + (s - t) • p - (z + (u - t) • p) = (s - u) • p by module, norm_smul, hp, mul_one,
      Real.norm_eq_abs, abs_of_neg (by linarith [hs.2, hu.1])]
    ring

/-- A closed path made of folded straight pieces. The piece `j` runs from the time `τ j` to the
time `τ (j + 1)`, starts in the interior with direction `d j`, and is folded by the group of the
chart at `c j`. The motion `M j` carries the start of the next piece to the end of the unfolded
piece. All data repeat after `n` pieces. -/
structure Unfolding (v : Fin 4 → Point) (y : ℝ → Point) (L : ℝ) (n : ℕ) (τ : ℕ → ℝ)
    (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point) : Prop where
  /-- There is at least one piece. -/
  count : 0 < n
  /-- The first piece starts at time zero. -/
  zero : τ 0 = 0
  /-- The times increase. -/
  mono : ∀ j, τ j < τ (j + 1)
  /-- The times advance by the period. -/
  time_period : ∀ j, τ (j + n) = τ j + L
  /-- The directions repeat. -/
  dir_period : ∀ j, d (j + n) = d j
  /-- The motions repeat. -/
  motion_period : ∀ j, M (j + n) = M j
  /-- The chart points repeat. -/
  center_period : ∀ j, c (j + n) = c j
  /-- There is a chart at each chart point. -/
  chart : ∀ j, HasChart v (c j)
  /-- The chart points lie in the tetrahedron. -/
  center : ∀ j k, 0 ≤ bary v k (c j)
  /-- The motion belongs to the contact group. -/
  motion : ∀ j, M j ∈ contactGroup v (contactFaces v (c j))
  /-- The directions have unit length. -/
  norm : ∀ j, ‖d j‖ = 1
  /-- The motion turns the next direction into the present one. -/
  turn : ∀ j, (M j).linearIsometryEquiv (d (j + 1)) = d j
  /-- The motion carries the next start to the end of the straight piece. -/
  join : ∀ j, M j (y (τ (j + 1))) = y (τ j) + (τ (j + 1) - τ j) • d j
  /-- The starts are interior points. -/
  inside : ∀ j k, 0 < bary v k (y (τ j))
  /-- Each piece is the fold of a straight segment and stays off the other faces. -/
  piece : ∀ j, ∀ s ∈ Icc (τ j) (τ (j + 1)),
    y s = fold v (c j) (y (τ j) + (s - τ j) • d j) ∧
      ∀ k, k ∉ contactFaces v (c j) → 0 < bary v k (y s)
  /-- The path is periodic. -/
  periodic : Function.Periodic y L

/-- The composite of the first `k` motions. -/
def holonomy (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) : ℕ → Point ≃ᵃⁱ[ℝ] Point
  | 0 => 1
  | k + 1 => holonomy M k * M k

/-- The composite over a period splits off the front. -/
theorem holonomy_add {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {n : ℕ} (h : ∀ j, M (j + n) = M j) (k : ℕ) :
    holonomy M (n + k) = holonomy M n * holonomy M k := by
  induction k with
  | zero => exact (mul_one _).symm
  | succ k ih =>
    change holonomy M (n + k) * M (n + k) = holonomy M n * (holonomy M k * M k)
    rw [ih, add_comm n k, h, mul_assoc]

namespace Unfolding

variable {y : ℝ → Point} {L : ℝ} {n : ℕ} {τ : ℕ → ℝ} {d : ℕ → Point}
  {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}

/-- The period is positive. -/
theorem pos (h : Unfolding v y L n τ d M c) : 0 < L := by
  have h1 := h.time_period 0
  rw [zero_add, h.zero, zero_add] at h1
  rw [← h1, ← h.zero]
  exact strictMono_nat_of_lt_succ h.mono h.count

/-- The composite carries the direction of a piece to the first direction. -/
theorem holonomy_dir (h : Unfolding v y L n τ d M c) (k : ℕ) :
    (holonomy M k).linearIsometryEquiv (d k) = d 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (holonomy M k).linearIsometryEquiv ((M k).linearIsometryEquiv (d (k + 1))) = d 0
    rw [h.turn, ih]

/-- The composite carries the start of a piece along the first direction. -/
theorem holonomy_start (h : Unfolding v y L n τ d M c) (k : ℕ) :
    holonomy M k (y (τ k)) = y 0 + τ k • d 0 := by
  induction k with
  | zero =>
    change y (τ 0) = _
    rw [h.zero, zero_smul, add_zero]
  | succ k ih =>
    change holonomy M k (M k (y (τ (k + 1)))) = _
    rw [h.join, motion_add, map_smul, h.holonomy_dir, ih, add_assoc, ← add_smul,
      add_sub_cancel]

/-- **The return.** The composite over one period is, at the start, the translation by the period
along the first direction. -/
theorem holonomy_return (h : Unfolding v y L n τ d M c) :
    holonomy M n (y 0) = y 0 + L • d 0 := by
  have h1 := h.holonomy_start n
  have h2 := h.time_period 0
  rw [zero_add, h.zero, zero_add] at h2
  have h3 : y L = y 0 := by simpa using h.periodic 0
  rwa [h2, h3] at h1

/-- The displacement of the start of a piece. -/
def shiftAt (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (w : Point) (j : ℕ) : Point :=
  (holonomy M j).linearIsometryEquiv.symm w

/-- Displacements keep their length. -/
theorem norm_shiftAt (w : Point) (j : ℕ) : ‖shiftAt M w j‖ = ‖w‖ :=
  LinearIsometryEquiv.norm_map _ _

/-- Each motion carries the next displacement to the present one. -/
theorem shiftAt_turn (w : Point) (j : ℕ) :
    (M j).linearIsometryEquiv (shiftAt M w (j + 1)) = shiftAt M w j := by
  apply (holonomy M j).linearIsometryEquiv.injective
  have h : (holonomy M (j + 1)).linearIsometryEquiv (shiftAt M w (j + 1)) = w :=
    (holonomy M (j + 1)).linearIsometryEquiv.apply_symm_apply w
  exact h.trans ((holonomy M j).linearIsometryEquiv.apply_symm_apply w).symm

private theorem shiftAt_period (h : Unfolding v y L n τ d M c) {w : Point}
    (hw : (holonomy M n).linearIsometryEquiv w = w) (j : ℕ) :
    shiftAt M w (j + n) = shiftAt M w j := by
  apply (holonomy M (j + n)).linearIsometryEquiv.injective
  have h1 : (holonomy M (j + n)).linearIsometryEquiv (shiftAt M w (j + n)) = w :=
    (holonomy M (j + n)).linearIsometryEquiv.apply_symm_apply w
  have h2 : (holonomy M j).linearIsometryEquiv (shiftAt M w j) = w :=
    (holonomy M j).linearIsometryEquiv.apply_symm_apply w
  rw [h1, add_comm j n, holonomy_add h.motion_period]
  change w = (holonomy M n).linearIsometryEquiv
    ((holonomy M j).linearIsometryEquiv (shiftAt M w j))
  rw [h2, hw]

/-- The displaced piece `j`. -/
def pieceAt (v : Fin 4 → Point) (y : ℝ → Point) (τ : ℕ → ℝ) (d : ℕ → Point)
    (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point) (w : Point) (j : ℕ) (s : ℝ) : Point :=
  fold v (c j) (y (τ j) + shiftAt M w j + (s - τ j) • d j)

/-- The displaced path. -/
def displaced (v : Fin 4 → Point) (y : ℝ → Point) (L : ℝ) (n : ℕ) (τ : ℕ → ℝ) (d : ℕ → Point)
    (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point) (w : Point) (hL : 0 < L) (s : ℝ) : Point :=
  pieceAt v y τ d M c w
    (Nat.findGreatest (fun j => τ j ≤ toIcoMod hL 0 s) n) (toIcoMod hL 0 s)

/-- The room around a path made of folded pieces: displacements below `ρ` keep the starts in the
interior and the pieces off the other faces. -/
structure Room (v : Fin 4 → Point) (y : ℝ → Point) (n : ℕ) (τ : ℕ → ℝ) (c : ℕ → Point)
    (ρ : ℝ) : Prop where
  /-- The radius is positive. -/
  radius : 0 < ρ
  /-- Points near a start are interior points. -/
  start : ∀ j ≤ n, ∀ x, dist x (y (τ j)) < 2 * ρ → ∀ k, 0 < bary v k x
  /-- Points near a piece are off the faces away from its chart point. -/
  away : ∀ j ≤ n, ∀ s ∈ Icc (τ j) (τ (j + 1)), ∀ x, dist x (y s) ≤ ρ →
    ∀ k, k ∉ contactFaces v (c j) → 0 < bary v k x

/-- A closed path of folded pieces has room around it. -/
theorem exists_room (h : Unfolding v y L n τ d M c) (hy : Continuous y) :
    ∃ ρ, Room v y n τ c ρ := by
  have hb (k : Fin 4) : Continuous (bary v k) := by
    unfold bary
    fun_prop
  have hstart : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range (n + 1),
      ∀ x, dist x (y (τ j)) < 2 * ρ → ∀ k, 0 < bary v k x := by
    refine (Filter.eventually_all_finset _).mpr fun j _ => ?_
    have h1 : ∀ᶠ x in 𝓝 (y (τ j)), ∀ k, 0 < bary v k x :=
      Filter.eventually_all.mpr fun k =>
        (hb k).continuousAt.eventually (lt_mem_nhds (h.inside j k))
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.mp h1
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < r / 2 by positivity)] with ρ hρ x hx
    exact h2 (hx.trans (by linarith [hρ.2]))
  have haway : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range (n + 1),
      ∀ s ∈ Icc (τ j) (τ (j + 1)), ∀ x, dist x (y s) ≤ ρ →
        ∀ k, k ∉ contactFaces v (c j) → 0 < bary v k x := by
    refine (Filter.eventually_all_finset _).mpr fun j _ => ?_
    have hK : IsCompact (y '' Icc (τ j) (τ (j + 1))) := isCompact_Icc.image hy
    have hsub : y '' Icc (τ j) (τ (j + 1)) ⊆ offFaces v (contactFaces v (c j) : Set Face) := by
      rintro _ ⟨s, hs, rfl⟩ k hk
      exact (h.piece j s hs).2 k hk
    obtain ⟨r, hr, h2⟩ := hK.exists_cthickening_subset_open (isOpen_offFaces _) hsub
    filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ s hs x hx k hk
    refine h2 (Metric.mem_cthickening_of_dist_le x (y s) r _ (mem_image_of_mem y hs)
      (hx.trans hρ.2.le)) k hk
  obtain ⟨ρ, ⟨h1, h2⟩, h3⟩ := ((hstart.and haway).and
    (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  exact ⟨ρ, h3, fun j hj => h1 j (Finset.mem_range.mpr (by omega)),
    fun j hj => h2 j (Finset.mem_range.mpr (by omega))⟩

private theorem fold_interior (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (j : ℕ) {x : Point} (hx : ∀ k, 0 < bary v k x) : fold v (c j) x = x := by
  obtain ⟨I, U, e, hc⟩ := h.chart j
  exact fold_eq hv hc (h.center j) (M := 1) (one_mem _) fun k _ => (hx k).le

private theorem piece_start (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    {ρ : ℝ} (hr : Room v y n τ c ρ) {w : Point} (hw : ‖w‖ < ρ) {j : ℕ} (hj : j ≤ n) {u : ℝ}
    (hu : |u| < ρ) :
    (∀ k, 0 < bary v k (y (τ j) + shiftAt M w j + u • d j)) ∧
      pieceAt v y τ d M c w j (τ j + u) = y (τ j) + shiftAt M w j + u • d j := by
  have h1 : ∀ k, 0 < bary v k (y (τ j) + shiftAt M w j + u • d j) := by
    refine hr.start j hj _ ?_
    rw [dist_eq_norm, show y (τ j) + shiftAt M w j + u • d j - y (τ j) =
      shiftAt M w j + u • d j by abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_shiftAt, norm_smul, h.norm, mul_one, Real.norm_eq_abs]
    linarith
  refine ⟨h1, ?_⟩
  rw [pieceAt, add_sub_cancel_left]
  exact fold_interior h hv j h1

private theorem piece_next (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    {ρ : ℝ} (hr : Room v y n τ c ρ) {w : Point} (hw : ‖w‖ < ρ) {j : ℕ} (hj : j + 1 ≤ n) {u : ℝ}
    (hu : |u| < ρ) :
    pieceAt v y τ d M c w j (τ (j + 1) + u) =
      y (τ (j + 1)) + shiftAt M w (j + 1) + u • d (j + 1) := by
  have h1 := (piece_start h hv hr hw hj hu).1
  obtain ⟨I, U, e, hc⟩ := h.chart j
  have h2 : y (τ j) + shiftAt M w j + (τ (j + 1) + u - τ j) • d j =
      M j (y (τ (j + 1)) + shiftAt M w (j + 1) + u • d (j + 1)) := by
    rw [motion_add, motion_add, h.join, map_smul, h.turn, shiftAt_turn]
    module
  rw [pieceAt, h2, fold_motion hv hc (h.center j) (h.motion j)]
  exact fold_interior h hv j h1

private theorem piece_close (h : Unfolding v y L n τ d M c) {w : Point}
    (hw : (holonomy M n).linearIsometryEquiv w = w) (j : ℕ) (s : ℝ) :
    pieceAt v y τ d M c w (j + n) (s + L) = pieceAt v y τ d M c w j s := by
  have hy : y (τ (j + n)) = y (τ j) := by rw [h.time_period, h.periodic]
  rw [pieceAt, pieceAt, h.center_period, h.dir_period, shiftAt_period h hw, hy,
    h.time_period, add_sub_add_right_eq_sub]

private theorem displaced_periodic (hL : 0 < L) (w : Point) :
    Function.Periodic (displaced v y L n τ d M c w hL) L := fun s => by
  rw [displaced, displaced, toIcoMod_add_right]

private theorem displaced_on (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    {ρ : ℝ} (hr : Room v y n τ c ρ) {w : Point} (hw : ‖w‖ < ρ)
    (hfix : (holonomy M n).linearIsometryEquiv w = w) (hL : 0 < L) {j : ℕ} (hj : j < n) {s : ℝ}
    (hs : s ∈ Icc (τ j) (τ (j + 1))) :
    displaced v y L n τ d M c w hL s = pieceAt v y τ d M c w j s := by
  have hm : StrictMono τ := strictMono_nat_of_lt_succ h.mono
  have hn : τ n = L := by
    have h1 := h.time_period 0
    rwa [zero_add, h.zero, zero_add] at h1
  have inner : ∀ i < n, ∀ r ∈ Ico (τ i) (τ (i + 1)),
      displaced v y L n τ d M c w hL r = pieceAt v y τ d M c w i r := by
    intro i hi r hr'
    have h0 : 0 ≤ r := by
      refine le_trans ?_ hr'.1
      rw [← h.zero]
      exact hm.monotone (Nat.zero_le i)
    have h1 : r < L := by
      rw [← hn]
      exact hr'.2.trans_le (hm.monotone hi)
    have h2 : toIcoMod hL 0 r = r := (toIcoMod_eq_self hL).mpr ⟨h0, by rwa [zero_add]⟩
    have h3 : Nat.findGreatest (fun j => τ j ≤ r) n = i := by
      refine Nat.findGreatest_eq_iff.mpr ⟨hi.le, fun _ => hr'.1, fun m hm1 _ => ?_⟩
      exact not_le.mpr (hr'.2.trans_le (hm.monotone hm1))
    rw [displaced, h2, h3]
  rcases hs.2.lt_or_eq with hlt | heq
  · exact inner j hj s ⟨hs.1, hlt⟩
  have h0ρ : |(0:ℝ)| < ρ := by
    rw [abs_zero]
    exact hr.radius
  have h1 := piece_next h hv hr hw (j := j) hj h0ρ
  have h2 := (piece_start h hv hr hw (j := j + 1) hj h0ρ).2
  rw [add_zero] at h1 h2
  rw [heq, h1, ← h2]
  rcases (Nat.succ_le_of_lt hj).lt_or_eq with hlt | hlast
  · exact inner (j + 1) hlt _ ⟨le_rfl, h.mono _⟩
  · change j + 1 = n at hlast
    rw [hlast, hn]
    have h3 : displaced v y L n τ d M c w hL L = displaced v y L n τ d M c w hL 0 := by
      simpa using displaced_periodic (v := v) (y := y) (τ := τ) (d := d) (M := M) (c := c)
        (n := n) hL w 0
    have h4 := piece_close h hfix 0 0
    rw [zero_add, zero_add] at h4
    rw [h3, h4]
    exact inner 0 h.count 0 ⟨h.zero.le, h.zero ▸ h.mono 0⟩

/-- Near every time the displaced path is the fold of a unit speed line, inside the
tetrahedron. -/
private theorem germ (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    {ρ : ℝ} (hr : Room v y n τ c ρ) {w : Point} (hw : ‖w‖ < ρ)
    (hfix : (holonomy M n).linearIsometryEquiv w = w) (hL : 0 < L) (t : ℝ) :
    ∃ j, ∃ δ : ℝ, 0 < δ ∧ ∃ z p : Point, ‖p‖ = 1 ∧ ∀ s ∈ Icc (t - δ) (t + δ),
      displaced v y L n τ d M c w hL s = fold v (c j) (z + (s - t) • p) := by
  have hm : StrictMono τ := strictMono_nat_of_lt_succ h.mono
  have hn : τ n = L := by
    have h1 := h.time_period 0
    rwa [zero_add, h.zero, zero_add] at h1
  set r := toIcoMod hL 0 t with hrdef
  set m := toIcoDiv hL 0 t with hmdef
  have htr : t = r + m • L := (toIcoMod_add_toIcoDiv_zsmul hL 0 t).symm
  have hrI := toIcoMod_mem_Ico hL 0 t
  rw [zero_add, ← hrdef] at hrI
  have hper (s : ℝ) : displaced v y L n τ d M c w hL s =
      displaced v y L n τ d M c w hL (s - m • L) := by
    have := (displaced_periodic (v := v) (y := y) (τ := τ) (d := d) (M := M) (c := c)
      (n := n) hL w).sub_zsmul_eq (x := s) m
    exact this.symm
  set j := Nat.findGreatest (fun j => τ j ≤ r) n with hj
  have hjr : τ j ≤ r := Nat.findGreatest_spec (P := fun j => τ j ≤ r) (Nat.zero_le n)
    (by rw [h.zero]; exact hrI.1)
  have hjn : j < n := by
    refine (Nat.findGreatest_le n).lt_of_ne fun he => ?_
    rw [← hj] at he
    rw [he, hn] at hjr
    exact absurd hrI.2 (not_lt.mpr hjr)
  have hrj : r < τ (j + 1) := by
    by_contra! hcon
    exact Nat.findGreatest_is_greatest (P := fun j => τ j ≤ r) (Nat.lt_succ_self j) hjn hcon
  rcases hjr.lt_or_eq with hlt | heq
  · refine ⟨j, min (r - τ j) (τ (j + 1) - r), lt_min (by linarith) (by linarith),
      y (τ j) + shiftAt M w j + (r - τ j) • d j, d j, h.norm j, fun s hs => ?_⟩
    have h1 := min_le_left (r - τ j) (τ (j + 1) - r)
    have h2 := min_le_right (r - τ j) (τ (j + 1) - r)
    have h3 : s - m • L ∈ Icc (τ j) (τ (j + 1)) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hper, displaced_on h hv hr hw hfix hL hjn h3, pieceAt]
    congr 1
    rw [show s - m • L - τ j = (r - τ j) + (s - t) by rw [htr]; ring]
    module
  · -- a start of a piece: the path is straight
    have hgap : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < ρ ∧ u < τ (j + 1) - τ j ∧ -u < L - τ (n - 1) ∧
        (0 < j → -u < τ j - τ (j - 1)) := by
      have h1 : τ (n - 1) < L := by
        rw [← hn]
        exact hm (Nat.sub_lt h.count one_pos)
      refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
      · exact continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hr.radius))
      · exact gt_mem_nhds (sub_pos.mpr (h.mono j))
      · exact continuous_neg.continuousAt.eventually (gt_mem_nhds (by simpa using h1))
      · by_cases h0 : 0 < j
        · have h2 : τ (j - 1) < τ j := hm (Nat.sub_lt h0 one_pos)
          exact (continuous_neg.continuousAt.eventually
            (gt_mem_nhds (by simpa using h2))).mono fun _ h _ => h
        · exact .of_forall fun _ h => absurd h h0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hgap
    have hstr : ∀ u, |u| < δ → displaced v y L n τ d M c w hL (τ j + u) =
        y (τ j) + shiftAt M w j + u • d j := by
      intro u hu
      obtain ⟨g1, g2, g3, g4⟩ := hball (y := u) (by rwa [Real.dist_eq, sub_zero])
      rcases le_or_gt 0 u with h0 | h0
      · rw [displaced_on h hv hr hw hfix hL hjn ⟨by linarith, by linarith⟩]
        exact (piece_start h hv hr hw hjn.le g1).2
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · have h1 : n - 1 + 1 = n := Nat.sub_add_cancel h.count
        have h2 : τ (n - 1) < L := by
          rw [← hn]
          exact hm (Nat.sub_lt h.count one_pos)
        have h3 : displaced v y L n τ d M c w hL (τ j + u) =
            displaced v y L n τ d M c w hL (L + u) := by
          rw [hj0, h.zero, zero_add, add_comm]
          exact (displaced_periodic (v := v) (y := y) (τ := τ) (d := d) (M := M) (c := c)
            (n := n) hL w u).symm
        rw [h3, displaced_on h hv hr hw hfix hL (j := n - 1) (Nat.sub_lt h.count one_pos)
          ⟨by linarith, by rw [h1, hn]; linarith⟩]
        have h4 := piece_next h hv hr hw (j := n - 1) h1.le g1
        rw [h1, hn] at h4
        rw [h4, hj0, h.zero]
        have h5 := h.time_period 0
        have h6 : y L = y 0 := by simpa using h.periodic 0
        have h7 := shiftAt_period h hfix 0
        have h8 := h.dir_period 0
        rw [zero_add] at h7 h8
        rw [h6, h7, h8]
      · have h1 : j - 1 + 1 = j := Nat.sub_add_cancel hjpos
        have h2 := g4 hjpos
        rw [displaced_on h hv hr hw hfix hL (j := j - 1) (by omega)
          ⟨by linarith, by rw [h1]; linarith⟩]
        have h4 := piece_next h hv hr hw (j := j - 1) (by omega) g1
        rwa [h1] at h4
    refine ⟨j, min (δ / 2) (ρ / 2), lt_min (by positivity) (by linarith [hr.radius]),
      y (τ j) + shiftAt M w j, d j, h.norm j, fun s hs => ?_⟩
    have h1 := min_le_left (δ / 2) (ρ / 2)
    have h2 := min_le_right (δ / 2) (ρ / 2)
    have h3 : |s - t| < δ := by
      rw [abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h4 : |s - t| < ρ := by
      rw [abs_lt]
      exact ⟨by linarith [hs.1, hr.radius], by linarith [hs.2, hr.radius]⟩
    have h5 : s - m • L = τ j + (s - t) := by rw [heq, htr]; ring
    rw [hper, h5, hstr _ h3]
    exact (fold_interior h hv j (piece_start h hv hr hw hjn.le h4).1).symm

/-- The displaced path stays close to the path. -/
private theorem dist_displaced_le (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hL : 0 < L) (w w' : Point) (s : ℝ) :
    dist (displaced v y L n τ d M c w hL s) (displaced v y L n τ d M c w' hL s) ≤
      dist w w' := by
  unfold displaced pieceAt
  generalize Nat.findGreatest (fun j => τ j ≤ toIcoMod hL 0 s) n = j
  obtain ⟨I, U, e, hc⟩ := h.chart j
  refine (dist_fold_le hv hc (h.center j) _ _).trans_eq ?_
  rw [dist_add_right, dist_add_left, shiftAt, shiftAt, LinearIsometryEquiv.dist_map]

/-- **Displacement.** A closed path of folded pieces can be displaced by every small vector fixed
by the composite of its motions. The displaced path is a periodic ray with the image law, it is
made of pieces with the same data, and it differs from the path by at most the length of the
vector. -/
theorem exists_displaced (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hy : Continuous y) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ Y : Point → Path,
      (∀ w : Point, ‖w‖ < ρ → (holonomy M n).linearIsometryEquiv w = w →
        PeriodicRay v L (Y w) ∧ FollowsImageLaw v (Y w) ∧ Unfolding v (Y w) L n τ d M c ∧
          Y w 0 = y 0 + w ∧ ∀ s, dist (Y w s) (y s) ≤ ‖w‖) ∧
      ∀ w w' : Point, ‖w‖ < ρ → (holonomy M n).linearIsometryEquiv w = w → ‖w'‖ < ρ →
        (holonomy M n).linearIsometryEquiv w' = w' → ∀ s, dist (Y w s) (Y w' s) ≤ dist w w' := by
  obtain ⟨ρ, hr⟩ := h.exists_room hy
  have hL := h.pos
  have hm : StrictMono τ := strictMono_nat_of_lt_succ h.mono
  have h0fix : (holonomy M n).linearIsometryEquiv (0 : Point) = 0 := map_zero _
  have h0ρ : ‖(0 : Point)‖ < ρ := by
    rw [norm_zero]
    exact hr.radius
  have hzero (s : ℝ) : displaced v y L n τ d M c 0 hL s = y s := by
    have h1 : toIcoMod hL 0 s + toIcoDiv hL 0 s • L = s := toIcoMod_add_toIcoDiv_zsmul hL 0 s
    have h2 := toIcoMod_mem_Ico hL 0 s
    rw [zero_add] at h2
    have h3 : y (toIcoMod hL 0 s) = y s := by
      conv_rhs => rw [← h1]
      exact (h.periodic.zsmul _ _).symm
    rw [← h3]
    unfold displaced pieceAt
    set r := toIcoMod hL 0 s
    set j := Nat.findGreatest (fun j => τ j ≤ r) n with hj
    have hjr : τ j ≤ r := Nat.findGreatest_spec (P := fun j => τ j ≤ r) (Nat.zero_le n)
      (by rw [h.zero]; exact h2.1)
    have hrj : r ≤ τ (j + 1) := by
      rcases (hj ▸ Nat.findGreatest_le n : j ≤ n).lt_or_eq with hlt | heq
      · by_contra! hcon
        exact Nat.findGreatest_is_greatest (P := fun j => τ j ≤ r) (Nat.lt_succ_self j) hlt
          hcon.le
      · have h4 : τ n = L := by
          have h5 := h.time_period 0
          rwa [zero_add, h.zero, zero_add] at h5
        exact (h2.2.le.trans (h4 ▸ heq ▸ le_rfl : L ≤ τ j)).trans (h.mono j).le
    rw [shiftAt, map_zero, add_zero]
    exact (h.piece j r ⟨hjr, hrj⟩).1.symm
  -- continuity and the ray property for admissible vectors
  have hray (w : Point) (hw : ‖w‖ < ρ) (hfix : (holonomy M n).linearIsometryEquiv w = w) :
      ∃ Z : Path, ⇑Z = displaced v y L n τ d M c w hL ∧ PeriodicRay v L Z ∧
        FollowsImageLaw v Z := by
    have hlocal (t : ℝ) : ReflectsAt v (displaced v y L n τ d M c w hL) t ∧
        ∃ N ∈ contactGroup v (contactFaces v (displaced v y L n τ d M c w hL t)), ∃ η : ℝ,
          0 < η ∧ ∀ s ∈ Ioo (t - η) t, ∀ u ∈ Ioo t (t + η),
            dist (displaced v y L n τ d M c w hL s)
              (N (displaced v y L n τ d M c w hL u)) = u - s := by
      obtain ⟨j, δ, hδ, z, p, hp, hg⟩ := germ h hv hr hw hfix hL t
      exact reflectsAt_of_fold hv (h.chart j) (h.center j) hδ hp hg
    have hinside (t : ℝ) : Inside v (displaced v y L n τ d M c w hL t) := by
      set r := toIcoMod hL 0 t with hrdef
      have h2 := toIcoMod_mem_Ico hL 0 t
      rw [zero_add, ← hrdef] at h2
      set j := Nat.findGreatest (fun j => τ j ≤ r) n with hj
      have hjr : τ j ≤ r := Nat.findGreatest_spec (P := fun j => τ j ≤ r) (Nat.zero_le n)
        (by rw [h.zero]; exact h2.1)
      have hjn : j < n := by
        refine (hj ▸ Nat.findGreatest_le n : j ≤ n).lt_of_ne fun he => ?_
        have h4 : τ n = L := by
          have h5 := h.time_period 0
          rwa [zero_add, h.zero, zero_add] at h5
        rw [he, h4] at hjr
        exact absurd h2.2 (not_lt.mpr hjr)
      have hrj : r ≤ τ (j + 1) := by
        by_contra! hcon
        exact Nat.findGreatest_is_greatest (P := fun j => τ j ≤ r) (Nat.lt_succ_self j) hjn
          hcon.le
      have hd := dist_displaced_le h hv hL w 0 t
      rw [dist_zero_right, hzero] at hd
      have h3 : y r = y t := by
        conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul hL 0 t]
        exact (h.periodic.zsmul _ _).symm
      have h5 : dist (displaced v y L n τ d M c w hL t) (y r) ≤ ρ := h3 ▸ hd.trans hw.le
      intro k
      by_cases hk : k ∈ contactFaces v (c j)
      · obtain ⟨I, U, e, hc⟩ := h.chart j
        have h6 : displaced v y L n τ d M c w hL t ∈ closedCone v (c j) := by
          rw [displaced, ← hrdef, ← hj]
          exact (fold_spec hv hc _).2
        exact h6 k hk
      · exact (hr.away j hjn.le r ⟨hjr, hrj⟩ _ h5 k hk).le
    obtain ⟨Z, hZ, hZr⟩ := exists_periodicRay_of_reflectsAt (L := L) hinside
      (displaced_periodic hL w) fun t => (hlocal t).1
    refine ⟨Z, hZ, hZr, fun t => ?_⟩
    have := (hlocal t).2
    rwa [← hZ] at this
  classical
  let Y (w : Point) : Path :=
    if hw : ‖w‖ < ρ ∧ (holonomy M n).linearIsometryEquiv w = w then
      (hray w hw.1 hw.2).choose
    else ⟨y, hy⟩
  have hY (w : Point) (hw : ‖w‖ < ρ) (hfix : (holonomy M n).linearIsometryEquiv w = w) :
      ⇑(Y w) = displaced v y L n τ d M c w hL ∧ PeriodicRay v L (Y w) ∧
        FollowsImageLaw v (Y w) := by
    have : Y w = (hray w hw hfix).choose := dif_pos ⟨hw, hfix⟩
    rw [this]
    exact (hray w hw hfix).choose_spec
  have hfixed (w : Point) (hw : ‖w‖ < ρ) (hfix : (holonomy M n).linearIsometryEquiv w = w) :
      Unfolding v (Y w) L n τ d M c ∧ Y w 0 = y 0 + w ∧ ∀ s, dist (Y w s) (y s) ≤ ‖w‖ := by
    obtain ⟨hZ, hZr, -⟩ := hY w hw hfix
    have hstart (j : ℕ) (hj : j ≤ n) : Y w (τ j) = y (τ j) + shiftAt M w j := by
      have h0 : |(0 : ℝ)| < ρ := by
        rw [abs_zero]
        exact hr.radius
      have h1 := (piece_start h hv hr hw hj h0).2
      rw [add_zero, zero_smul, add_zero] at h1
      rw [← h1, hZ]
      rcases hj.lt_or_eq with hlt | heq
      · exact displaced_on h hv hr hw hfix hL hlt ⟨le_rfl, (h.mono _).le⟩
      · have h2 : n - 1 + 1 = n := Nat.sub_add_cancel h.count
        have h3 : n - 1 < n := Nat.sub_lt h.count one_pos
        rw [heq, displaced_on h hv hr hw hfix hL h3 ⟨(hm h3).le, by rw [h2]⟩]
        have h4 := piece_next h hv hr hw (j := n - 1) h2.le h0
        have h5 := (piece_start h hv hr hw (j := n) le_rfl h0).2
        rw [h2, add_zero, zero_smul, add_zero] at h4
        rw [add_zero, zero_smul, add_zero] at h5
        rw [h4, h5]
    have hstartn (j : ℕ) : Y w (τ j) = y (τ j) + shiftAt M w j := by
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        rcases le_or_gt j n with hj | hj
        · exact hstart j hj
        · have h1 : j = (j - n) + n := by omega
          have h2 := ih (j - n) (by have := h.count; omega)
          rw [h1, h.time_period, hZr.periodic, h.periodic, shiftAt_period h hfix]
          exact h2
    have hpiece (j : ℕ) : ∀ s ∈ Icc (τ j) (τ (j + 1)),
        Y w s = pieceAt v y τ d M c w j s := by
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro s hs
        rcases lt_or_ge j n with hj | hj
        · rw [hZ]
          exact displaced_on h hv hr hw hfix hL hj hs
        · have h1 : j = (j - n) + n := by omega
          have h2 : τ j = τ (j - n) + L := by
            conv_lhs => rw [h1]
            exact h.time_period _
          have h3 : τ (j + 1) = τ (j - n + 1) + L := by
            conv_lhs => rw [show j + 1 = (j - n + 1) + n by omega]
            exact h.time_period _
          have h4 := ih (j - n) (by have := h.count; omega) (s - L)
            ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have h5 := piece_close h hfix (j - n) (s - L)
          rw [← h1, sub_add_cancel] at h5
          rw [h5, ← h4, hZr.periodic.sub_eq]
    have hdist (s : ℝ) : dist (Y w s) (y s) ≤ ‖w‖ := by
      have h1 := dist_displaced_le h hv hL w 0 s
      rwa [dist_zero_right, hzero, ← hZ] at h1
    refine ⟨?_, ?_, hdist⟩
    swap
    · have h1 := hstartn 0
      have h2 : shiftAt M w 0 = w := rfl
      rwa [h.zero, h2] at h1
    refine
      { count := h.count, zero := h.zero, mono := h.mono, time_period := h.time_period,
        dir_period := h.dir_period, motion_period := h.motion_period,
        center_period := h.center_period, chart := h.chart, center := h.center,
        motion := h.motion, norm := h.norm, turn := h.turn, periodic := hZr.periodic,
        join := ?_, inside := ?_, piece := ?_ }
    · intro j
      rw [hstartn, hstartn, motion_add, h.join, shiftAt_turn]
      abel
    · intro j
      have h1 : ∀ i < n, ∀ k, 0 < bary v k (Y w (τ i)) := fun i hi k => by
        refine hr.start i hi.le _ ?_ k
        rw [hstartn, dist_eq_norm, add_sub_cancel_left, norm_shiftAt]
        linarith [hr.radius]
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro k
        rcases lt_or_ge j n with hj | hj
        · exact h1 j hj k
        · have h2 : j = (j - n) + n := by omega
          rw [h2, h.time_period, hZr.periodic]
          exact ih (j - n) (by have := h.count; omega) k
    · intro j s hs
      have hs' := hpiece j s hs
      constructor
      · rw [hs', hstartn, pieceAt]
      · intro k hk
        have key : ∀ j < n, ∀ s ∈ Icc (τ j) (τ (j + 1)), ∀ k, k ∉ contactFaces v (c j) →
            0 < bary v k (Y w s) := fun i hi t ht k hk =>
          hr.away i hi.le t ht _ ((hdist t).trans hw.le) k hk
        clear hs'
        induction j using Nat.strong_induction_on generalizing s with
        | _ j ih =>
          rcases lt_or_ge j n with hj | hj
          · exact key j hj s hs k hk
          · have h2 : τ j = τ (j - n) + L := by
              conv_lhs => rw [show j = (j - n) + n by omega]
              exact h.time_period _
            have h3 : τ (j + 1) = τ (j - n + 1) + L := by
              conv_lhs => rw [show j + 1 = (j - n + 1) + n by omega]
              exact h.time_period _
            have h4 : c j = c (j - n) := by
              conv_lhs => rw [show j = (j - n) + n by omega]
              exact h.center_period _
            have h5 := ih (j - n) (by have := h.count; omega) (s - L)
              ⟨by linarith [hs.1], by linarith [hs.2]⟩ (h4 ▸ hk)
            rwa [hZr.periodic.sub_eq] at h5
  refine ⟨ρ, hr.radius, Y, fun w hw hfix => ?_, fun w w' hw hfix hw' hfix' s => ?_⟩
  · obtain ⟨-, h1, h2⟩ := hY w hw hfix
    obtain ⟨h3, h4, h5⟩ := hfixed w hw hfix
    exact ⟨h1, h2, h3, h4, h5⟩
  · rw [(hY w hw hfix).1, (hY w' hw' hfix').1]
    exact dist_displaced_le h hv hL w w' s

end Unfolding

end HearingTetrahedra.Wave.ImageEvaluation
