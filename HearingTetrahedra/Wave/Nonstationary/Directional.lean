import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Directional nonstationary phase

This module supplies the support and transport constructions for the method of nonstationary
phase.  The phase `φ` and amplitude `a` are smooth and `a` has compact support.  If the
directional derivative `q = ∂ᵥφ` is nonzero on the support of `a`, then `a/q` is globally
smooth, even at zeros of `q` outside that support.  Integration by parts transports the
amplitude to `−∂ᵥ(a/q)`, with no boundary term.
-/

noncomputable section

namespace HearingTetrahedra.Wave

open Set Function Filter MeasureTheory
open scoped BigOperators Topology ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Division cannot enlarge the support of the numerator. -/
theorem support_div_subset {a q : E → ℝ} : support (fun x => a x / q x) ⊆ support a := by
  intro x hx
  simp only [mem_support, Ne] at hx ⊢
  intro ha
  simp [ha] at hx

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The topological support of a quotient is contained in the numerator's
support. -/
theorem tsupport_div_subset {a q : E → ℝ} : tsupport (fun x => a x / q x) ⊆ tsupport a :=
  closure_mono support_div_subset

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A quotient by a smooth denominator which is nonzero on the numerator's
support is globally smooth. -/
theorem contDiff_div_of_support {a q : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (hq : ContDiff ℝ ∞ q) (hn : ∀ x ∈ tsupport a, q x ≠ 0) :
    ContDiff ℝ ∞ (fun x => a x / q x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport a
  · exact ha.contDiffAt.div hq.contDiffAt (hn x hx)
  · have hzero : (fun y => a y / q y) =ᶠ[𝓝 x] fun _ => 0 := by
      rw [notMem_tsupport_iff_eventuallyEq] at hx
      filter_upwards [hx] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The quotient of a compactly supported amplitude has compact support. -/
theorem hasCompactSupport_div_of {a q : E → ℝ} (ha : HasCompactSupport a) :
    HasCompactSupport (fun x => a x / q x) :=
  IsCompact.of_isClosed_subset ha isClosed_closure (closure_mono support_div_subset)

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth cutoff equal to one on a neighborhood of a prescribed compact
set. -/
theorem exists_smooth_cutoff {K : Set E} (hK : IsCompact K) :
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      ∀ᶠ x in 𝓝ˢ K, ρ x = 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨ρ, hone, hzero, _hrange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, E)) (n := ⊤) hK.isClosed (hR.trans Metric.ball_subset_interior_closedBall)
  have hs : support ρ ⊆ Metric.closedBall 0 R := by
    intro x hx
    by_contra hxR
    exact hx (hzero x hxR)
  have hc : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) isClosed_closure
      (closure_minimal hs Metric.isClosed_closedBall)
  exact ⟨ρ, ρ.contMDiff.contDiff, hc, hone⟩

/-- The derivative of the phase in one fixed direction. -/
def phaseDirection (φ : E → ℝ) (v : E) (x : E) : ℝ := fderiv ℝ φ x v

/-- The amplitude transported by one nonstationary-phase integration by parts. -/
def amplitudeTransport (q a : E → ℝ) (v : E) (x : E) : ℝ :=
  -fderiv ℝ (fun y => a y / q y) x v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The transported amplitude is smooth. -/
theorem contDiff_amplitudeTransport {q a : E → ℝ} (v : E)
    (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
    (hn : ∀ x ∈ tsupport a, q x ≠ 0) : ContDiff ℝ ∞ (amplitudeTransport q a v) := by
  exact ((contDiff_div_of_support ha hq hn).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiff_const |>.neg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The transported amplitude has compact support contained in the original
amplitude's support. -/
theorem tsupport_amplitudeTransport_subset {q a : E → ℝ} (v : E) :
    tsupport (amplitudeTransport q a v) ⊆ tsupport a := by
  change tsupport (-(fun x => fderiv ℝ (fun y => a y / q y) x v)) ⊆ tsupport a
  rw [tsupport_neg]
  exact (tsupport_fderiv_apply_subset ℝ (f := fun y => a y / q y) v).trans tsupport_div_subset

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The transported amplitude has compact support. -/
theorem hasCompactSupport_amplitudeTransport {q a : E → ℝ} (v : E)
    (hb : HasCompactSupport (fun x => a x / q x)) :
    HasCompactSupport (amplitudeTransport q a v) :=
  (hb.fderiv_apply ℝ v).neg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The directional derivative is nonzero on every transported support if it
was nonzero on the original support. -/
theorem phaseDirection_ne_zero_of_transport {q a : E → ℝ} (v : E)
    (hn : ∀ x ∈ tsupport a, q x ≠ 0) :
    ∀ x ∈ tsupport (amplitudeTransport q a v), q x ≠ 0 :=
  fun x hx => hn x (tsupport_amplitudeTransport_subset v hx)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A directional derivative cancels the quotient on the original support. -/
theorem phase_mul_div_of_support {q a : E → ℝ}
    (hn : ∀ x ∈ tsupport a, q x ≠ 0) (x : E) : q x * (a x / q x) = a x := by
  by_cases hx : q x = 0
  · have ha : a x = 0 := by
      by_contra hax
      exact (hn x (subset_tsupport a hax)) hx
    simp [hx, ha]
  · field_simp [hx]

/-- The real oscillatory integral of a smooth compactly supported amplitude. -/
def oscillatory (a φ : E → ℝ) (k : ℝ) : ℂ :=
  (∫ x, a x * Real.cos (k * φ x)) +
    Complex.I * (∫ x, a x * Real.sin (k * φ x))

/-- One integration by parts against a general oscillatory factor.  The
cutoff `ρ` supplies global Lipschitz regularity without changing the tested
integral on the amplitude support. -/
theorem integral_phase_mul_eq_transport {a q φ : E → ℝ} {w w' : ℝ → ℝ} (v : E) (k : ℝ)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hq : ContDiff ℝ ∞ q) (hn : ∀ x ∈ tsupport a, q x ≠ 0)
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w)
    (hderiv : ∀ x, fderiv ℝ (fun y => w (k * φ y)) x v =
      k * q x * w' (k * φ x)) :
    k * (∫ x, a x * w' (k * φ x)) =
      ∫ x, amplitudeTransport q a v x * w (k * φ x) := by
  let b : E → ℝ := fun x => a x / q x
  have hb : ContDiff ℝ ∞ b := contDiff_div_of_support ha hq hn
  have hbc : HasCompactSupport b := hasCompactSupport_div_of hac
  obtain ⟨ρ, hρ, hρc, hρone⟩ := exists_smooth_cutoff hbc
  let F : E → ℝ := fun x => ρ x * w (k * φ x)
  have hF : ContDiff ℝ ∞ F := hρ.mul (hw.comp (contDiff_const.mul hφ))
  have hFc : HasCompactSupport F := hρc.mul_right
  obtain ⟨CF, hCF⟩ := hF.lipschitzWith_of_hasCompactSupport hFc (by simp)
  obtain ⟨Cb, hCb⟩ := hb.lipschitzWith_of_hasCompactSupport hbc (by simp)
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq hCF hCb hbc v (μ := volume)
  have hleft : (∫ x, lineDeriv ℝ F x v * b x) = k * (∫ x, a x * w' (k * φ x)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport b
    · have hρx : ρ =ᶠ[𝓝 x] 1 := (mem_nhdsSet_iff_forall.mp hρone) x hx
      have hFder : lineDeriv ℝ F x v = k * q x * w' (k * φ x) := by
        rw [(hF.differentiable (by simp) x).lineDeriv_eq_fderiv]
        have he : F =ᶠ[𝓝 x] fun y => w (k * φ y) := by
          filter_upwards [hρx] with y hy
          simp [F, hy]
        rw [he.fderiv_eq, hderiv]
      rw [hFder]
      change k * q x * w' (k * φ x) * b x = k * (a x * w' (k * φ x))
      calc
        k * q x * w' (k * φ x) * b x = k * w' (k * φ x) * (q x * (a x / q x)) := by
          simp only [b]
          ring
        _ = k * w' (k * φ x) * a x := by rw [phase_mul_div_of_support hn x]
        _ = k * (a x * w' (k * φ x)) := by ring
    · have hb0 : b x = 0 := image_eq_zero_of_notMem_tsupport hx
      have ha0 : a x = 0 := by
        by_contra hax
        have hbne : b x ≠ 0 := div_ne_zero hax (hn x (subset_tsupport a hax))
        exact hbne hb0
      simp [hb0, ha0]
  have hright : (∫ x, lineDeriv ℝ b x (-v) * F x) =
      ∫ x, amplitudeTransport q a v x * w (k * φ x) := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport b
    · have hρx : ρ x = 1 := hρone.self_of_nhdsSet x hx
      rw [(hb.differentiable (by simp) x).lineDeriv_eq_fderiv]
      simp [F, hρx, amplitudeTransport, b, map_neg]
    · have hd0 : fderiv ℝ b x = 0 := fderiv_of_notMem_tsupport ℝ hx
      rw [(hb.differentiable (by simp) x).lineDeriv_eq_fderiv]
      simp [F, hd0, amplitudeTransport, b]
  rw [← hleft, ← hright]
  exact hibp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The directional derivative of the sine phase. -/
theorem fderiv_sin_phase {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E) (k : ℝ) (x : E) :
    fderiv ℝ (fun y => Real.sin (k * φ y)) x v =
      k * phaseDirection φ v x * Real.cos (k * φ x) := by
  have h := (hφ.differentiable (by simp) x).hasFDerivAt.const_mul k |>.sin
  rw [h.fderiv]
  simp [phaseDirection, mul_comm, mul_left_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The directional derivative of minus the cosine phase. -/
theorem fderiv_neg_cos_phase {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E) (k : ℝ) (x : E) :
    fderiv ℝ (fun y => -Real.cos (k * φ y)) x v =
      k * phaseDirection φ v x * Real.sin (k * φ x) := by
  have h := (hφ.differentiable (by simp) x).hasFDerivAt.const_mul k |>.cos.neg
  change (fderiv ℝ (-(fun y => Real.cos (k * φ y))) x) v = _
  rw [h.fderiv]
  simp [phaseDirection, mul_comm, mul_left_comm]

/-- One nonstationary-phase step for the real oscillatory integral. -/
theorem oscillatory_eq_transport {a φ : E → ℝ} (v : E) {k : ℝ} (hk : k ≠ 0)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hn : ∀ x ∈ tsupport a, phaseDirection φ v x ≠ 0) (hφ : ContDiff ℝ ∞ φ) :
    oscillatory a φ k = -(Complex.I / (k : ℂ)) *
      oscillatory (amplitudeTransport (phaseDirection φ v) a v) φ k := by
  have hq : ContDiff ℝ ∞ (phaseDirection φ v) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hc := integral_phase_mul_eq_transport (a := a) (q := phaseDirection φ v) (φ := φ)
    (w := fun x => Real.sin x) (w' := fun x => Real.cos x) v k ha hac hq hn hφ
      Real.contDiff_sin (fun x => fderiv_sin_phase hφ v k x)
  have hs := integral_phase_mul_eq_transport (a := a) (q := phaseDirection φ v) (φ := φ)
    (w := fun x => -Real.cos x) (w' := fun x => Real.sin x) v k ha hac hq hn hφ
      Real.contDiff_cos.neg (fun x => fderiv_neg_cos_phase hφ v k x)
  have hc' : (∫ x, a x * Real.cos (k * φ x)) = k⁻¹ *
      ∫ x, amplitudeTransport (phaseDirection φ v) a v x * Real.sin (k * φ x) := by
    apply mul_left_cancel₀ hk
    rw [hc]
    field_simp [hk]
  have hs' : (∫ x, a x * Real.sin (k * φ x)) = -(k⁻¹ *
      ∫ x, amplitudeTransport (phaseDirection φ v) a v x * Real.cos (k * φ x)) := by
    apply mul_left_cancel₀ hk
    rw [hs]
    simp only [mul_neg, integral_neg]
    field_simp [hk]
  unfold oscillatory
  rw [hc', hs']
  push_cast
  field_simp [hk]
  ring_nf
  simp [Complex.I_sq]

/-- A trigonometric integral is bounded by the integral of the amplitude's
absolute value. -/
theorem norm_integral_trig_le {a w : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (hw : ContDiff ℝ ∞ w)
    (hwbound : ∀ x, ‖w x‖ ≤ 1) :
    ‖∫ x, a x * w x‖ ≤ ∫ x, ‖a x‖ := by
  have h₁ : Integrable (fun x => a x * w x) :=
    (ha.mul hw).continuous.integrable_of_hasCompactSupport (hac.mul_right)
  have h₂ : Integrable (fun x => ‖a x‖) := ha.continuous.norm.integrable_of_hasCompactSupport hac.norm
  calc
    ‖∫ x, a x * w x‖ ≤ ∫ x, ‖a x * w x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖a x‖ := by
      apply integral_mono h₁.norm h₂
      intro x
      change ‖a x * w x‖ ≤ ‖a x‖
      rw [norm_mul]
      calc
        ‖a x‖ * ‖w x‖ ≤ ‖a x‖ * 1 := mul_le_mul_of_nonneg_left (hwbound x) (norm_nonneg _)
        _ = ‖a x‖ := mul_one _

/-- The zero-order bound for the real oscillatory integral. -/
theorem norm_oscillatory_le {a φ : E → ℝ} (k : ℝ) (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (hφ : ContDiff ℝ ∞ φ) :
    ‖oscillatory a φ k‖ ≤ 2 * ∫ x, ‖a x‖ := by
  have hc := norm_integral_trig_le (a := a) (w := fun x => Real.cos (k * φ x))
    ha hac (Real.contDiff_cos.comp (contDiff_const.mul hφ)) (fun x => Real.abs_cos_le_one _)
  have hs := norm_integral_trig_le (a := a) (w := fun x => Real.sin (k * φ x))
    ha hac (Real.contDiff_sin.comp (contDiff_const.mul hφ)) (fun x => Real.abs_sin_le_one _)
  calc
    ‖oscillatory a φ k‖ ≤ ‖∫ x, a x * Real.cos (k * φ x)‖ +
        ‖Complex.I * (∫ x, a x * Real.sin (k * φ x))‖ := by
      unfold oscillatory
      simpa only [Complex.norm_real] using
        (norm_add_le ((∫ x, a x * Real.cos (k * φ x) : ℝ) : ℂ)
          (Complex.I * ((∫ x, a x * Real.sin (k * φ x) : ℝ) : ℂ)))
    _ = ‖∫ x, a x * Real.cos (k * φ x)‖ + ‖∫ x, a x * Real.sin (k * φ x)‖ := by simp
    _ ≤ (∫ x, ‖a x‖) + ∫ x, ‖a x‖ := add_le_add hc hs
    _ = 2 * ∫ x, ‖a x‖ := by ring

end HearingTetrahedra.Wave
