import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Absorb

/-! # Small balls around given centers

For given positions and delays the deviations of the multipliers are of the order of the
radius, so a small radius makes them small against the center value of the turn. -/

noncomputable section

open Set TopologicalSpace Filter Metric
open scoped Topology InnerProductSpace ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

variable {U : Opens Point} {W : Quadratic} {a : Weight}

/-- Frames with a small radius. -/
theorem exists_frame (ha : W.Agrees a U) (x₀ x₁ x₂ : Point) (τ₁ τ₂ : ℝ) {d : ℝ} (hd : 0 < d)
    (ht : τ₁ * (W.value x₂ - W.value x₁) - τ₂ * (W.value x₁ - W.value x₀) -
      W.square * (τ₁ * τ₂ * (τ₁ + τ₂)) ≠ 0) :
    ∃ F : Frame U W a, F.x₀ = x₀ ∧ F.x₁ = x₁ ∧ F.x₂ = x₂ ∧ F.τ₁ = τ₁ ∧ F.τ₂ = τ₂ ∧
      F.s ≤ d ∧ F.turn ≠ 0 ∧ (8 + 4 * |W.square|) * (F.η * F.R) ≤ |F.turn| / 2 := by
  let e : Point → ℝ := fun x => 3 * |W.square| + ‖W.grad x‖
  have he (x) : 0 ≤ e x := by positivity
  let w : Point → ℝ := fun x => |W.value x|
  have hw (x) : 0 ≤ w x := abs_nonneg _
  let E : ℝ := 1 + 2 * |τ₁| + 2 * |τ₂| + e x₀ + e x₁ + e x₂
  let R : ℝ := E + τ₁ ^ 2 + τ₂ ^ 2 + w x₀ + w x₁ + w x₂
  have t1 := abs_nonneg τ₁
  have t2 := abs_nonneg τ₂
  have q1 := sq_nonneg τ₁
  have q2 := sq_nonneg τ₂
  have hE : 1 ≤ E := by
    simp only [E]
    linarith [he x₀, he x₁, he x₂]
  have hR : 1 ≤ R := by
    simp only [R]
    linarith [hw x₀, hw x₁, hw x₂]
  set θ := |τ₁ * (W.value x₂ - W.value x₁) - τ₂ * (W.value x₁ - W.value x₀) -
      W.square * (τ₁ * τ₂ * (τ₁ + τ₂))| with hθ
  have hθ0 : 0 < θ := abs_pos.mpr ht
  let c : ℝ := (8 + 4 * |W.square|) * (2 * E * R)
  have hc : 0 < c := by positivity
  let s : ℝ := min (min d (1 / 2)) (θ / 2 / c)
  have hs : 0 < s := by positivity
  have hsd : s ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have hs1 : 2 * s ≤ 1 := by
    have : s ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hsc : s * c ≤ θ / 2 := by
    rw [← le_div_iff₀ hc]
    exact min_le_right _ _
  have dev {X : ℝ} (hX : X ≤ E) : 2 * s * X ≤ 2 * s * E :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have hτE : ∀ τ ∈ ({τ₁, τ₂} : Set ℝ), 1 + 2 * |τ| ≤ E := by
    rintro τ (rfl | rfl) <;>
    · simp only [E]
      linarith [he x₀, he x₁, he x₂]
  have hτR : ∀ τ ∈ ({τ₁, τ₂} : Set ℝ), 1 + 2 * |τ| + τ ^ 2 ≤ R := by
    rintro τ (rfl | rfl) <;>
    · simp only [R, E]
      linarith [he x₀, he x₁, he x₂, hw x₀, hw x₁, hw x₂]
  have hxE : ∀ z ∈ ({x₀, x₁, x₂} : Set Point), e z ≤ E := by
    rintro z (h | h | h) <;>
    · rw [h]
      simp only [E]
      linarith [he x₀, he x₁, he x₂]
  have hxR : ∀ z ∈ ({x₀, x₁, x₂} : Set Point), e z + w z ≤ R := by
    rintro z (h | h | h) <;>
    · rw [h]
      simp only [R, E]
      linarith [he x₀, he x₁, he x₂, hw x₀, hw x₁, hw x₂]
  have sub {z : Point} (hz : z ∈ ({x₀, x₂} : Set Point)) : z ∈ ({x₀, x₁, x₂} : Set Point) := by
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  let F : Frame U W a :=
    { x₀ := x₀
      x₁ := x₁
      x₂ := x₂
      τ₁ := τ₁
      τ₂ := τ₂
      s := s
      η := 2 * s * E
      R := R
      s_pos := hs
      η_nonneg := by positivity
      one_le_R := hR
      time_dev := fun p τ hτ => (TimeClass.reg_shift hs τ p).mono
        ((mul_one (2 * s)).symm.le.trans (dev (le_trans (by linarith [abs_nonneg τ]) (hτE τ hτ))))
      timeSq_dev := fun p τ hτ => (TimeClass.reg_shiftSq hs hs1 τ p).mono (dev (hτE τ hτ))
      time_reg := fun p τ hτ => TimeClass.reg_time hs hs1
        (le_trans (by linarith [abs_nonneg τ, sq_nonneg τ]) (hτR τ hτ)) p
      timeSq_reg := fun p τ hτ => TimeClass.reg_timeSq hs hs1 (hτR τ hτ) p
      mark_dev := fun p => (MarkClass.reg_value W hs hs1 x₁ p).mono
        (dev (hxE x₁ (Or.inr (Or.inl rfl))))
      mark_reg := fun p => MarkClass.reg_value_full W hs hs1 (hxR x₁ (Or.inr (Or.inl rfl))) p
      vec_dev := fun z hz x hx hxU => by
        rw [ha x hxU]
        exact ((MarkClass.reg_value W hs hs1 z 0).norm_le hx).trans (dev (hxE z (sub hz)))
      vec_reg := fun z hz x hx hxU => by
        rw [ha x hxU]
        exact (MarkClass.reg_value_full W hs hs1 (hxR z (sub hz)) 0).norm_le hx
      time_le := fun τ hτ => by
        have h1 := hτR τ hτ
        have h2 := abs_nonneg τ
        have h3 := sq_nonneg τ
        constructor <;> linarith }
  refine ⟨F, rfl, rfl, rfl, rfl, rfl, hsd, ht, ?_⟩
  change (8 + 4 * |W.square|) * (2 * s * E * R) ≤ θ / 2
  refine le_trans (le_of_eq ?_) hsc
  simp only [c]
  ring

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
