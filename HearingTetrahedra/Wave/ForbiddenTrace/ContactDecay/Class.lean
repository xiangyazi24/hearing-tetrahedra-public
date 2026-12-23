import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Regular
import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Flights

/-! # Localized functions and their small multipliers

Time functions, middle marks and end vectors are localized in balls of radius `s` and
measured in the scale `s`. Multiplication by the deviation of a polynomial from its value
at the center of the ball has a constant of order `s`, uniformly in the number of
derivatives. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

/-- A smooth real function on space with compact support. -/
structure SpaceTest where
  /-- The function. -/
  toFun : Point → ℝ
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- Compact support. -/
  compact : HasCompactSupport toFun

namespace SpaceTest

instance : CoeFun SpaceTest fun _ => Point → ℝ := ⟨SpaceTest.toFun⟩

variable (m : SpaceTest)

/-- The function as a weight. -/
def weight : Weight := cutoffWeight m m.smooth m.compact

/-- The product with a smooth function. -/
def times (φ : Point → ℝ) (hφ : ContDiff ℝ ∞ φ) : SpaceTest :=
  ⟨fun x => φ x * m x, hφ.mul m.smooth, m.compact.mul_left⟩

/-- The derivative along the gradient field of a quadratic weight. -/
def along (W : Quadratic) : SpaceTest where
  toFun := fun x => fderiv ℝ m x (W.grad x)
  smooth := (m.smooth.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])).clm_apply
    ((contDiff_id.const_smul (2 * W.square)).add contDiff_const)
  compact := by
    refine m.compact.mono' fun x hx => ?_
    by_contra h
    apply hx
    have h2 : fderiv ℝ m x = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => h (tsupport_fderiv_subset ℝ h3)
    simp [h2]

theorem tsupport_along_subset (W : Quadratic) : tsupport (m.along W) ⊆ tsupport m := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra h
  apply hx
  have h2 : fderiv ℝ m x = 0 := image_eq_zero_of_notMem_tsupport
    fun h3 => h (tsupport_fderiv_subset ℝ h3)
  change fderiv ℝ m x (W.grad x) = 0
  simp [h2]

end SpaceTest

/-- A time function localized at `τ`, with `p` derivatives measured in the scale `s`. -/
structure TimeClass (τ s : ℝ) (p : ℕ) (A : ℝ) (b : TimeTest) : Prop where
  /-- The derivative bounds. -/
  reg : RegOn (closedBall τ s) s p A b
  /-- The localization. -/
  supp : tsupport b ⊆ closedBall τ s

/-- A mark localized at `x`, with `p` derivatives measured in the scale `s`. -/
structure MarkClass (x : Point) (s : ℝ) (p : ℕ) (A : ℝ) (m : SpaceTest) : Prop where
  /-- The derivative bounds. -/
  reg : RegOn (closedBall x s) s p A m
  /-- The localization. -/
  supp : tsupport m ⊆ closedBall x s

/-- A vector localized at `x` with a norm bound. -/
structure VecClass {U : Opens Point} (x : Point) (s A : ℝ) (g : Physical U) : Prop where
  /-- The norm bound. -/
  bound : ‖g‖ ≤ A
  /-- The localization. -/
  off : Off (g : Ambient ℂ) (closedBall x s)

namespace TimeClass

variable {τ s A R : ℝ} {p : ℕ} {b : TimeTest}

theorem mono_order (h : TimeClass τ s p A b) {q : ℕ} (hq : q ≤ p) : TimeClass τ s q A b :=
  ⟨h.reg.mono_order hq, h.supp⟩

theorem mono (h : TimeClass τ s p A b) {A' : ℝ} (hA : A ≤ A') : TimeClass τ s p A' b :=
  ⟨h.reg.mono hA, h.supp⟩

theorem times (hs : 0 < s) (h : TimeClass τ s p A b) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hr : RegOn (closedBall τ s) s p R φ) : TimeClass τ s p (R * A) (b.times φ hφ) :=
  ⟨hr.mul hs h.reg, (tsupport_mul_subset_right (f := φ) (g := b)).trans h.supp⟩

theorem der (hs : 0 < s) (h : TimeClass τ s (p + 1) A b) :
    TimeClass τ s p ((p + 1) / s * A) b.der := by
  refine ⟨?_, (tsupport_fderiv_apply_subset ℝ _).trans h.supp⟩
  have h1 := h.reg.fderiv_apply hs (1 : ℝ)
  rwa [norm_one, one_mul] at h1

/-- The deviation of time from the center. -/
theorem reg_shift (hs : 0 < s) (τ : ℝ) (p : ℕ) :
    RegOn (closedBall τ s) s p (2 * s) (fun t : ℝ => (t : ℂ) - τ) := by
  have h := RegOn.affine (p := p) (δ := s) (z := τ) (f := fun t : ℝ => (t : ℂ) - τ) hs
    (L := Complex.ofRealCLM) (fun x => (Complex.ofRealCLM.hasFDerivAt).sub_const _) (sub_self _)
  rw [Complex.ofRealCLM_norm, one_mul, one_mul, abs_of_pos hs] at h
  exact h.mono (by linarith)

/-- The deviation of the square of time from its value at the center. -/
theorem reg_shiftSq (hs : 0 < s) (hs1 : 2 * s ≤ 1) (τ : ℝ) (p : ℕ) :
    RegOn (closedBall τ s) s p (2 * s * (1 + 2 * |τ|)) (fun t : ℝ => (t : ℂ) ^ 2 - (τ : ℂ) ^ 2) := by
  have h1 := reg_shift hs τ p
  have h2 := h1.mul hs (h1.add (RegOn.const (closedBall τ s) p (2 * (τ : ℂ))))
  have h3 : ‖(2 * (τ : ℂ))‖ = 2 * |τ| := by simp
  rw [h3] at h2
  have h4 : (fun t : ℝ => ((t : ℂ) - τ) * (((t : ℂ) - τ) + 2 * (τ : ℂ))) =
      fun t : ℝ => (t : ℂ) ^ 2 - (τ : ℂ) ^ 2 := by
    funext t
    ring
  rw [h4] at h2
  exact h2.mono (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

theorem reg_time (hs : 0 < s) (hs1 : 2 * s ≤ 1) (hR : 1 + |τ| ≤ R) (p : ℕ) :
    RegOn (closedBall τ s) s p R (fun t : ℝ => (t : ℂ)) := by
  have h2 := (reg_shift hs τ p).add (RegOn.const (closedBall τ s) p (τ : ℂ))
  simp only [sub_add_cancel] at h2
  refine h2.mono ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith

theorem reg_timeSq (hs : 0 < s) (hs1 : 2 * s ≤ 1) (hR : 1 + 2 * |τ| + τ ^ 2 ≤ R) (p : ℕ) :
    RegOn (closedBall τ s) s p R (fun t : ℝ => (t : ℂ) ^ 2) := by
  have h2 := (reg_shiftSq hs hs1 τ p).add (RegOn.const (closedBall τ s) p ((τ : ℂ) ^ 2))
  simp only [sub_add_cancel] at h2
  refine h2.mono ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h3 : 2 * s * (1 + 2 * |τ|) ≤ 1 * (1 + 2 * |τ|) :=
    mul_le_mul_of_nonneg_right hs1 (by positivity)
  linarith

/-- Values vanish off the ball. -/
theorem norm_le (h : TimeClass τ s p A b) (t : ℝ) : ‖b t‖ ≤ A := by
  by_cases ht : t ∈ closedBall τ s
  · exact h.reg.norm_le ht
  · rw [image_eq_zero_of_notMem_tsupport fun h1 => ht (h.supp h1), norm_zero]
    exact h.reg.nonneg

end TimeClass

namespace MarkClass

variable {x₀ : Point} {s A R : ℝ} {p : ℕ} {m : SpaceTest}

theorem mono_order (h : MarkClass x₀ s p A m) {q : ℕ} (hq : q ≤ p) : MarkClass x₀ s q A m :=
  ⟨h.reg.mono_order hq, h.supp⟩

theorem times (hs : 0 < s) (h : MarkClass x₀ s p A m) {φ : Point → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hr : RegOn (closedBall x₀ s) s p R φ) : MarkClass x₀ s p (R * A) (m.times φ hφ) :=
  ⟨hr.mul hs h.reg, (tsupport_mul_subset_right (f := φ) (g := m)).trans h.supp⟩

theorem norm_le (h : MarkClass x₀ s p A m) (x : Point) : ‖m x‖ ≤ A := by
  by_cases hx : x ∈ closedBall x₀ s
  · exact h.reg.norm_le hx
  · rw [image_eq_zero_of_notMem_tsupport fun h1 => hx (h.supp h1), norm_zero]
    exact h.reg.nonneg

/-- A linear function of the deviation from the center. -/
theorem reg_linear (hs : 0 < s) (x₀ v : Point) (p : ℕ) :
    RegOn (closedBall x₀ s) s p (‖v‖ * (2 * s)) (fun x : Point => ⟪v, x - x₀⟫_ℝ) := by
  have h := RegOn.affine (p := p) (δ := s) (z := x₀) (f := fun x : Point => ⟪v, x - x₀⟫_ℝ) hs
    (L := innerSL ℝ v) (fun x => by
      exact ((innerSL ℝ v).hasFDerivAt (x := x - x₀)).comp x ((hasFDerivAt_id x).sub_const x₀))
    (by simp)
  rw [innerSL_apply_norm, abs_of_pos hs] at h
  exact h.mono (by linarith)

/-- The deviation of a quadratic weight from its value at the center. -/
theorem reg_value (W : Quadratic) (hs : 0 < s) (hs1 : 2 * s ≤ 1) (x₀ : Point) (p : ℕ) :
    RegOn (closedBall x₀ s) s p (2 * s * (3 * |W.square| + ‖W.grad x₀‖))
      (fun x : Point => W.value x - W.value x₀) := by
  have h1 (i : Fin 3) : RegOn (closedBall x₀ s) s p (2 * s * (2 * s))
      (fun x : Point => ⟪frame i, x - x₀⟫_ℝ * ⟪frame i, x - x₀⟫_ℝ) := by
    have h := reg_linear hs x₀ (frame i) p
    rw [frame.orthonormal.1 i, one_mul] at h
    exact h.mul hs h
  have h2 := ((RegOn.const (closedBall x₀ s) p W.square).mul hs
    (((h1 0).add (h1 1)).add (h1 2))).add (reg_linear hs x₀ (W.grad x₀) p)
  have h3 : (fun x : Point => W.square * (⟪frame 0, x - x₀⟫_ℝ * ⟪frame 0, x - x₀⟫_ℝ +
      ⟪frame 1, x - x₀⟫_ℝ * ⟪frame 1, x - x₀⟫_ℝ + ⟪frame 2, x - x₀⟫_ℝ * ⟪frame 2, x - x₀⟫_ℝ) +
      ⟪W.grad x₀, x - x₀⟫_ℝ) = fun x : Point => W.value x - W.value x₀ := by
    funext x
    have h4 : ‖x - x₀‖ ^ 2 = ⟪frame 0, x - x₀⟫_ℝ * ⟪frame 0, x - x₀⟫_ℝ +
        ⟪frame 1, x - x₀⟫_ℝ * ⟪frame 1, x - x₀⟫_ℝ +
        ⟪frame 2, x - x₀⟫_ℝ * ⟪frame 2, x - x₀⟫_ℝ := by
      rw [← frame.sum_sq_norm_inner_right (x - x₀), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have h5 : ‖x‖ ^ 2 = ‖x - x₀‖ ^ 2 + 2 * ⟪x₀, x - x₀⟫_ℝ + ‖x₀‖ ^ 2 := by
      have h6 := norm_add_sq_real (x - x₀) x₀
      rw [sub_add_cancel, real_inner_comm] at h6
      exact h6
    have h7 : ⟪W.linear, x⟫_ℝ = ⟪W.linear, x - x₀⟫_ℝ + ⟪W.linear, x₀⟫_ℝ := by
      rw [← inner_add_right, sub_add_cancel]
    rw [← h4, Quadratic.value, Quadratic.value, Quadratic.grad, inner_add_left,
      real_inner_smul_left, h5, h7]
    ring
  rw [h3] at h2
  refine h2.mono ?_
  rw [Real.norm_eq_abs]
  have h4 : 2 * s * (2 * s) ≤ 2 * s * 1 := mul_le_mul_of_nonneg_left hs1 (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg W.square)
  nlinarith

theorem reg_value_full (W : Quadratic) (hs : 0 < s) (hs1 : 2 * s ≤ 1)
    (hR : 3 * |W.square| + ‖W.grad x₀‖ + |W.value x₀| ≤ R) (p : ℕ) :
    RegOn (closedBall x₀ s) s p R W.value := by
  have h2 := (reg_value W hs hs1 x₀ p).add (RegOn.const (closedBall x₀ s) p (W.value x₀))
  simp only [sub_add_cancel] at h2
  refine h2.mono ?_
  rw [Real.norm_eq_abs]
  have h3 : 2 * s * (3 * |W.square| + ‖W.grad x₀‖) ≤ 1 * (3 * |W.square| + ‖W.grad x₀‖) :=
    mul_le_mul_of_nonneg_right hs1 (by positivity)
  linarith

/-- The derivative along the gradient field costs one order. -/
theorem along (hs : 0 < s) (W : Quadratic) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : ℝ) (m : SpaceTest), MarkClass x₀ s (p + 1) A m →
      MarkClass x₀ s p (C * A) (m.along W) := by
  have h1 (i : Fin 3) : RegOn (closedBall x₀ s) s p
      (‖(2 * W.square) • frame i‖ * (2 * s) + ‖⟪frame i, W.grad x₀⟫_ℝ‖)
      (fun x : Point => ⟪frame i, W.grad x⟫_ℝ) := by
    have h := (reg_linear hs x₀ ((2 * W.square) • frame i) p).add
      (RegOn.const (closedBall x₀ s) p ⟪frame i, W.grad x₀⟫_ℝ)
    have h2 : (fun x : Point => ⟪(2 * W.square) • frame i, x - x₀⟫_ℝ + ⟪frame i, W.grad x₀⟫_ℝ) =
        fun x : Point => ⟪frame i, W.grad x⟫_ℝ := by
      funext x
      rw [Quadratic.grad, Quadratic.grad, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, inner_sub_right]
      ring
    rwa [h2] at h
  let c : Fin 3 → ℝ := fun i =>
    (‖(2 * W.square) • frame i‖ * (2 * s) + ‖⟪frame i, W.grad x₀⟫_ℝ‖) * ((p + 1) / s)
  have hc (i : Fin 3) : 0 ≤ c i := by positivity
  refine ⟨c 0 + c 1 + c 2, by have := hc 0; have := hc 1; have := hc 2; linarith,
    fun A m hm => ⟨?_, (m.tsupport_along_subset W).trans hm.supp⟩⟩
  have h2 (i : Fin 3) : RegOn (closedBall x₀ s) s p (c i * A)
      (fun x => ⟪frame i, W.grad x⟫_ℝ * fderiv ℝ m x (frame i)) := by
    have h3 := (h1 i).mul hs (hm.reg.fderiv_apply hs (frame i))
    rw [frame.orthonormal.1 i, one_mul, ← mul_assoc] at h3
    exact h3
  have h3 := ((h2 0).add (h2 1)).add (h2 2)
  have h4 : (fun x => ⟪frame 0, W.grad x⟫_ℝ * fderiv ℝ m x (frame 0) +
      ⟪frame 1, W.grad x⟫_ℝ * fderiv ℝ m x (frame 1) +
      ⟪frame 2, W.grad x⟫_ℝ * fderiv ℝ m x (frame 2)) = (m.along W).toFun := by
    funext x
    change _ = fderiv ℝ m x (W.grad x)
    have h8 : W.grad x = ∑ i, ⟪frame i, W.grad x⟫_ℝ • frame i := by
      conv_lhs => rw [← frame.sum_repr (W.grad x)]
      simp only [frame.repr_apply_apply]
    conv_rhs => rw [h8, map_sum, Fin.sum_univ_three]
    simp only [map_smul, smul_eq_mul]
  rw [h4] at h3
  exact h3.mono (by linarith)

end MarkClass

namespace VecClass

variable {U : Opens Point} {x₀ : Point} {s A R : ℝ} {g : Physical U}

theorem nonneg (h : VecClass x₀ s A g) : 0 ≤ A := (norm_nonneg _).trans h.bound

/-- A multiplier that is bounded on the ball. -/
theorem mul (h : VecClass x₀ s A g) (a : Weight) (c : ℝ) (hR : 0 ≤ R)
    (ha : ∀ x ∈ closedBall x₀ s, x ∈ U → |a x - c| ≤ R) :
    VecClass x₀ s (R * A) (weightOp U a g - (c : ℂ) • g) := by
  have h1 : (((weightOp U a g - (c : ℂ) • g : Physical U) : Ambient ℂ) : Point → ℂ) =ᵐ[volume]
      fun x => ((a x - c : ℝ) : ℂ) * (g : Ambient ℂ) x := by
    change ((a.mul ℂ (g : Ambient ℂ) - (c : ℂ) • (g : Ambient ℂ) : Ambient ℂ) : Point → ℂ)
      =ᵐ[volume] _
    filter_upwards [Lp.coeFn_sub (a.mul ℂ (g : Ambient ℂ)) ((c : ℂ) • (g : Ambient ℂ)),
      a.coeFn_mul (g : Ambient ℂ), Lp.coeFn_smul (c : ℂ) (g : Ambient ℂ)] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h.bound hR)
    change ‖((weightOp U a g - (c : ℂ) • g : Physical U) : Ambient ℂ)‖ ≤ R * ‖(g : Ambient ℂ)‖
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h1, h.off, physical_ae_zero g] with x e1 e2 e3
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x ∈ closedBall x₀ s
    · by_cases hU : x ∈ (U : Set Point)
      · exact mul_le_mul_of_nonneg_right (ha x hx hU) (norm_nonneg _)
      · rw [e3 hU, norm_zero, mul_zero, mul_zero]
    · rw [e2 hx, norm_zero, mul_zero, mul_zero]
  · filter_upwards [h1, h.off] with x e1 e2 hx
    rw [e1, e2 hx, mul_zero]

theorem mul_full (h : VecClass x₀ s A g) (a : Weight) (hR : 0 ≤ R)
    (ha : ∀ x ∈ closedBall x₀ s, x ∈ U → |a x| ≤ R) :
    VecClass x₀ s (R * A) (weightOp U a g) := by
  have h1 := h.mul a 0 hR fun x hx hU => by simpa using ha x hx hU
  simpa using h1

end VecClass

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
