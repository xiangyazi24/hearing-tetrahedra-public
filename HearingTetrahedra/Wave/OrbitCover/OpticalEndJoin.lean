import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedPath
import HearingTetrahedra.Wave.OrbitCover.OpticalEndSides

/-!
# Closed paths glued from three pieces

Three pieces that agree on overlapping intervals form a periodic path, and the reflection law
can be checked on the pieces. The pieces at the two mirrors are straight lines folded in the
plane of a face.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

/-- Three pieces that agree on the overlaps form a periodic function. -/
theorem exists_glued {X : Type*} {L δ η b : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h1 : 2 * δ < b - η)
    (h2 : b + η < L - 2 * δ) {E F₁ F₂ : ℝ → X}
    (e1 : ∀ t ∈ Ioo (δ / 2) (2 * δ), E t = F₁ t) (e2 : ∀ t ∈ Ioo (b - η) (b + η), F₁ t = F₂ t)
    (e3 : ∀ t ∈ Ioo (-(2 * δ)) (-(δ / 2)), F₂ (t + L) = E t) :
    ∃ z : ℝ → X, Function.Periodic z L ∧ (∀ t ∈ Ioo (-(2 * δ)) (2 * δ), z t = E t) ∧
      (∀ t ∈ Ioo (δ / 2) (b + η), z t = F₁ t) ∧ ∀ t ∈ Ioo (b - η) (L - δ / 2), z t = F₂ t := by
  have hL : 0 < L := by linarith
  let x : ℝ → X := fun r => if r < δ then E r else if r < b then F₁ r else F₂ r
  have hmain (t : ℝ) (ht : t ∈ Ico (-δ) (L - δ)) : x (toIcoMod hL (-δ) t) = x t := by
    rw [(toIcoMod_eq_self hL).mpr ⟨ht.1, by linarith [ht.2]⟩]
  have hper : Function.Periodic (fun t => x (toIcoMod hL (-δ) t)) L := fun t => by
    simp only [toIcoMod_add_right]
  have hE (t : ℝ) (ht : t ∈ Ico (-δ) (2 * δ)) : x (toIcoMod hL (-δ) t) = E t := by
    rw [hmain t ⟨ht.1, by linarith [ht.2]⟩]
    by_cases h : t < δ
    · exact if_pos h
    · rw [not_lt] at h
      simp only [x, if_neg (not_lt.mpr h), if_pos (show t < b by linarith [ht.2])]
      exact (e1 t ⟨by linarith, ht.2⟩).symm
  have hF (t : ℝ) (ht : t ∈ Ioo (b - η) (L - δ)) : x (toIcoMod hL (-δ) t) = F₂ t := by
    rw [hmain t ⟨by linarith [ht.1], ht.2⟩]
    have h : ¬ t < δ := by linarith [ht.1]
    by_cases h' : t < b
    · simp only [x, if_neg h, if_pos h']
      exact e2 t ⟨ht.1, by linarith⟩
    · simp only [x, if_neg h, if_neg h']
  refine ⟨fun t => x (toIcoMod hL (-δ) t), hper, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_or_gt (-δ) t with h | h
    · exact hE t ⟨h, ht.2⟩
    · rw [← hper t]
      change x (toIcoMod hL (-δ) (t + L)) = _
      rw [hF (t + L) ⟨by linarith [ht.1], by linarith⟩, e3 t ⟨ht.1, by linarith⟩]
  · by_cases h : t < δ
    · change x (toIcoMod hL (-δ) t) = _
      rw [hE t ⟨by linarith [ht.1], by linarith⟩, e1 t ⟨ht.1, by linarith⟩]
    · change x (toIcoMod hL (-δ) t) = _
      by_cases h' : t < b
      · rw [hmain t ⟨by linarith, by linarith⟩]
        simp only [x, if_neg h, if_pos h']
      · rw [hF t ⟨by linarith, by linarith [ht.2]⟩, e2 t ⟨by linarith, ht.2⟩]
  · rcases lt_or_ge t (L - δ) with h | h
    · exact hF t ⟨ht.1, h⟩
    · have h3 := hper (t - L)
      rw [sub_add_cancel] at h3
      rw [h3]
      change x (toIcoMod hL (-δ) (t - L)) = _
      rw [hE (t - L) ⟨by linarith, by linarith [ht.2]⟩, ← e3 (t - L) ⟨by linarith,
        by linarith [ht.2]⟩, sub_add_cancel]

/-- Every time is, up to periods, in one of the three intervals. -/
theorem exists_window {L δ η b : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h1 : 2 * δ < b - η)
    (h2 : b + η < L - 2 * δ) (t : ℝ) : ∃ n : ℤ, t - n • L ∈ Ioo (-(2 * δ)) (2 * δ) ∨
      t - n • L ∈ Ioo (δ / 2) (b + η) ∨ t - n • L ∈ Ioo (b - η) (L - δ / 2) := by
  have hL : 0 < L := by linarith
  refine ⟨toIcoDiv hL (-δ) t, ?_⟩
  have h3 := toIcoMod_mem_Ico hL (-δ) t
  rw [toIcoMod] at h3
  set r := t - toIcoDiv hL (-δ) t • L
  rcases lt_or_ge r δ with h | h
  · exact Or.inl ⟨by linarith [h3.1], by linarith⟩
  · rcases lt_or_ge r b with h' | h'
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith [h3.2]⟩)

variable {v : Tet}

/-- The reflection law is local and invariant under time shifts. -/
theorem reflectsAt_congr {x y : ℝ → Point} {t c : ℝ} (h : ReflectsAt v y (t - c))
    (he : ∀ᶠ s in 𝓝 t, x s = y (s - c)) : ReflectsAt v x t := by
  obtain ⟨a, b, δ, hδ, hl, hr, ha, hb, ht⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp he
  have h0 : x t = y (t - c) := he.self_of_nhds
  have hmin : 0 < min δ (ε / 2) := lt_min hδ (half_pos hε)
  have h1 := min_le_left δ (ε / 2)
  have h2 := min_le_right δ (ε / 2)
  refine ⟨a, b, min δ (ε / 2), hmin, fun s hs => ?_, fun s hs => ?_, ha, hb, ?_⟩
  · rw [hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]), h0,
      hl (s - c) ⟨by linarith [hs.1], by linarith [hs.2]⟩, sub_sub_sub_cancel_right]
  · rw [hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]), h0,
      hr (s - c) ⟨by linarith [hs.1], by linarith [hs.2]⟩, sub_sub_sub_cancel_right]
  · rw [h0]
    exact ht

/-- **A folded line obeys the reflection law.** -/
theorem reflectsAt_planeFold (hv : AffineIndependent ℝ v) (m : Face) (x q : Point) (hq : ‖q‖ = 1)
    (t : ℝ) : ReflectsAt v (fun s => planeFold v m (x + s • q)) t := by
  have hg := grad_ne_zero hv m
  set c := bary v m (x + t • q) with hc
  set n := ⟪grad v m, q⟫ with hn
  have hb (s : ℝ) : bary v m (x + s • q) = c + (s - t) * n := by
    have h1 := bary_sub v m (x + s • q) (x + t • q)
    rw [add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_right] at h1
    linarith
  have line (s : ℝ) : x + s • q = x + t • q + (s - t) • q := by module
  have hr : ‖reflectDir v m q‖ = 1 := by
    have h1 := inner_reflectDir hg q q
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hq, one_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  have inner_side (s : ℝ) (h0 : 0 ≤ c) (h : 0 ≤ c + (s - t) * n) :
      planeFold v m (x + s • q) = planeFold v m (x + t • q) + (s - t) • q := by
    rw [planeFold_of_nonneg (by rw [hb]; exact h), planeFold_of_nonneg h0, ← line]
  have outer_side (s : ℝ) (h0 : c ≤ 0) (h : c + (s - t) * n ≤ 0) :
      planeFold v m (x + s • q) = planeFold v m (x + t • q) + (s - t) • reflectDir v m q := by
    rw [planeFold_of_nonpos (by rw [hb]; exact h), planeFold_of_nonpos h0, line, reflectFace_add,
      reflectDir_smul]
  have small (h0 : c ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (t - δ) (t + δ), |(s - t) * n| < |c| := by
    refine ⟨|c| / (|n| + 1), div_pos (abs_pos.mpr h0) (by positivity), fun s hs => ?_⟩
    have h1 : |s - t| ≤ |c| / (|n| + 1) := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [abs_mul]
    rw [le_div_iff₀ (by positivity)] at h1
    rcases (abs_nonneg (s - t)).eq_or_lt with h2 | h2
    · rw [← h2, zero_mul]
      exact abs_pos.mpr h0
    · linarith
  rcases lt_trichotomy c 0 with h | h | h
  · obtain ⟨δ, hδ, hs⟩ := small h.ne
    have h3 (s : ℝ) (h' : s ∈ Icc (t - δ) (t + δ)) := outer_side s h.le (by
      have h4 := (abs_lt.mp (hs s h')).2
      rw [abs_of_neg h] at h4
      linarith)
    exact ⟨_, _, δ, hδ, fun s hs => h3 s ⟨hs.1, by linarith [hs.2]⟩,
      fun s hs => h3 s ⟨by linarith [hs.1], hs.2⟩, hr, hr, fun _ _ => rfl⟩
  · have tang (w : Point) (hw : w ∈ tangent v (planeFold v m (x + t • q))) :
        ⟪w, reflectDir v m q⟫ = ⟪w, q⟫ := by
      have h1 : ⟪grad v m, w⟫ = 0 := hw m (mem_faces.mpr (by
        rw [bary_planeFold hg, ← hc, h, abs_zero]))
      rw [reflectDir, inner_sub_right, real_inner_smul_right, real_inner_comm (grad v m) w, h1,
        mul_zero, sub_zero]
    rcases le_total 0 n with h' | h'
    · refine ⟨reflectDir v m q, q, 1, one_pos, fun s hs => outer_side s h.le ?_,
        fun s hs => inner_side s h.ge ?_, hr, hq, tang⟩
      · rw [h, zero_add]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) h'
      · rw [h, zero_add]
        exact mul_nonneg (by linarith [hs.1]) h'
    · refine ⟨q, reflectDir v m q, 1, one_pos, fun s hs => inner_side s h.ge ?_,
        fun s hs => outer_side s h.le ?_, hq, hr, fun w hw => (tang w hw).symm⟩
      · rw [h, zero_add]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hs.2]) h'
      · rw [h, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.1]) h'
  · obtain ⟨δ, hδ, hs⟩ := small h.ne'
    have h3 (s : ℝ) (h' : s ∈ Icc (t - δ) (t + δ)) := inner_side s h.le (by
      have h4 := (abs_lt.mp (hs s h')).1
      rw [abs_of_pos h] at h4
      linarith)
    exact ⟨_, _, δ, hδ, fun s hs => h3 s ⟨hs.1, by linarith [hs.2]⟩,
      fun s hs => h3 s ⟨by linarith [hs.1], hs.2⟩, hq, hq, fun _ _ => rfl⟩

end HearingTetrahedra.Wave.OrbitCover
