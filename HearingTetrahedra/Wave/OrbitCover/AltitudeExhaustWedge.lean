import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# The angle swept around an edge

Tied ends. The displacement from an edge, taken orthogonally to the edge, has squared length
`μ (1 + (q (t - t₁)) ^ 2)` and speed at most `√μ q`. The angles between its successive positions
are then at most the angles along a straight line at distance `√μ` from the edge, so their sum
is less than `π`. The displacement cannot return to one ray of the wedge while its component
along this ray is affine.
-/

noncomputable section

open Set InnerProductGeometry
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The angle between two positions is at most the angle along the straight line. -/
theorem angle_le_arctan {r r' : E} {μ a a' : ℝ} (hμ : 0 < μ) (haa : a ≤ a')
    (hr : ‖r‖ ^ 2 = μ * (1 + a ^ 2)) (hr' : ‖r'‖ ^ 2 = μ * (1 + a' ^ 2))
    (hd : ‖r - r'‖ ^ 2 ≤ μ * (a - a') ^ 2) :
    angle r r' ≤ Real.arctan a' - Real.arctan a := by
  have h1 := Real.arctan_mem_Ioo a
  have h2 := Real.arctan_mem_Ioo a'
  have h3 : Real.arctan a ≤ Real.arctan a' := Real.arctan_strictMono.monotone haa
  refine (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith [h1.1, h2.2]⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩).mp ?_
  have hp : 0 < 1 + a ^ 2 := by positivity
  have hp' : 0 < 1 + a' ^ 2 := by positivity
  have hn : 0 < ‖r‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg r)] at hr
    nlinarith [mul_pos hμ hp]
  have hn' : 0 < ‖r'‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg r')] at hr'
    nlinarith [mul_pos hμ hp']
  have hprod : ‖r‖ * ‖r'‖ = μ * (√(1 + a ^ 2) * √(1 + a' ^ 2)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hp'.le, hr, hr']
    ring
  have hin : μ * (1 + a * a') ≤ ⟪r, r'⟫ := by
    rw [norm_sub_sq_real, hr, hr'] at hd
    linarith
  rw [Real.cos_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan, cos_angle,
    hprod]
  have hs := Real.sqrt_pos.mpr hp
  have hs' := Real.sqrt_pos.mpr hp'
  rw [show 1 / √(1 + a' ^ 2) * (1 / √(1 + a ^ 2)) + a' / √(1 + a' ^ 2) * (a / √(1 + a ^ 2)) =
    μ * (1 + a * a') / (μ * (√(1 + a ^ 2) * √(1 + a' ^ 2))) by
      field_simp]
  gcongr

/-- The displacement from an edge along a ray, in the plane orthogonal to the edge. -/
structure WedgeMotion (μ q t₁ a b : ℝ) (r : ℝ → E) : Prop where
  /-- The squared distance from the edge is positive. -/
  μ_pos : 0 < μ
  /-- The motion is not parallel to the edge. -/
  q_pos : 0 < q
  /-- The squared length of the displacement. -/
  radius : ∀ t ∈ Icc a b, ‖r t‖ ^ 2 = μ * (1 + (q * (t - t₁)) ^ 2)
  /-- The speed bound. -/
  speed : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖r s - r t‖ ^ 2 ≤ μ * (q * (s - t)) ^ 2

namespace WedgeMotion

variable {μ q t₁ a b : ℝ} {r : ℝ → E}

/-- The sum of four successive angles is less than `π`. -/
theorem angle_sum_lt (W : WedgeMotion μ q t₁ a b r) {T₁ T₂ T₃ : ℝ} (h1 : a ≤ T₁) (h12 : T₁ ≤ T₂)
    (h23 : T₂ ≤ T₃) (h3 : T₃ ≤ b) :
    angle (r a) (r T₁) + angle (r T₁) (r T₂) + angle (r T₂) (r T₃) + angle (r T₃) (r b) <
      Real.pi := by
  have key (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      angle (r s) (r t) ≤ Real.arctan (q * (t - t₁)) - Real.arctan (q * (s - t₁)) := by
    refine angle_le_arctan W.μ_pos (mul_le_mul_of_nonneg_left (by linarith) W.q_pos.le)
      (W.radius s hs) (W.radius t ht) ((W.speed s hs t ht).trans_eq ?_)
    ring
  have k1 := key a T₁ ⟨le_rfl, by linarith⟩ ⟨h1, by linarith⟩ h1
  have k2 := key T₁ T₂ ⟨h1, by linarith⟩ ⟨by linarith, by linarith⟩ h12
  have k3 := key T₂ T₃ ⟨by linarith, by linarith⟩ ⟨by linarith, h3⟩ h23
  have k4 := key T₃ b ⟨by linarith, h3⟩ ⟨by linarith, le_rfl⟩ h3
  have k5 := (Real.arctan_mem_Ioo (q * (b - t₁))).2
  have k6 := (Real.arctan_mem_Ioo (q * (a - t₁))).1
  linarith

/-- The displacement does not lie on the same ray at two times between which its component along
this ray is affine. -/
theorem not_same_ray (W : WedgeMotion μ q t₁ a b r) {T₁ T₃ : ℝ} (h1 : a ≤ T₁) (h13 : T₁ < T₃)
    (h3 : T₃ ≤ b) {e : E} {l₁ l₃ : ℝ} (e1 : r T₁ = l₁ • e) (e3 : r T₃ = l₃ • e)
    (hmid : 2 * ⟪r ((T₁ + T₃) / 2), e⟫ = ⟪r T₁, e⟫ + ⟪r T₃, e⟫) : False := by
  have m1 : T₁ ∈ Icc a b := ⟨h1, by linarith⟩
  have m3 : T₃ ∈ Icc a b := ⟨by linarith, h3⟩
  have m2 : (T₁ + T₃) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have q1 := W.radius _ m1
  have q2 := W.radius _ m2
  have q3 := W.radius _ m3
  have q4 := W.speed _ m1 _ m3
  have cs := real_inner_mul_inner_self_le (r ((T₁ + T₃) / 2)) e
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, q2] at cs
  rw [e1, e3, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hmid
  rw [e1, e3, ← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at q4
  rw [e1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at q1
  rw [e3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at q3
  have hμ := W.μ_pos
  have hq := W.q_pos
  set N := ‖e‖ ^ 2 with hN
  have hN0 : 0 < N := by
    refine lt_of_le_of_ne (sq_nonneg _) fun h => ?_
    rw [← h, mul_zero] at q1
    have : 0 < μ * (1 + (q * (T₁ - t₁)) ^ 2) := by positivity
    exact this.ne q1
  have hI : ⟪r ((T₁ + T₃) / 2), e⟫ = (l₁ + l₃) * N / 2 := by linarith
  rw [hI] at cs
  have cs' : (l₁ + l₃) ^ 2 * N ≤ 4 * (μ * (1 + (q * ((T₁ + T₃) / 2 - t₁)) ^ 2)) := by
    refine le_of_mul_le_mul_right ?_ hN0
    linarith
  have heq : (l₁ - l₃) ^ 2 * N = μ * (q * (T₁ - T₃)) ^ 2 := by
    refine le_antisymm q4 ?_
    linarith
  have hl : l₁ * l₃ * N = μ * (1 + q ^ 2 * (T₁ - t₁) * (T₃ - t₁)) := by linarith
  have hfin : μ ^ 2 * q ^ 2 * (T₁ - T₃) ^ 2 = 0 := by
    have h4 : (l₁ ^ 2 * N) * (l₃ ^ 2 * N) = (l₁ * l₃ * N) ^ 2 := by ring
    rw [q1, q3, hl] at h4
    linear_combination h4
  have : 0 < μ ^ 2 * q ^ 2 * (T₁ - T₃) ^ 2 := by
    have := sq_pos_of_neg (sub_neg.mpr h13)
    positivity
  exact this.ne' hfin

end WedgeMotion

end HearingTetrahedra.Wave.OrbitCover
