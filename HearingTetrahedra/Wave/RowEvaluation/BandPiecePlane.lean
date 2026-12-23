import HearingTetrahedra.Wave.RowEvaluation.BandPieceAngle
import HearingTetrahedra.Wave.RowEvaluation.BandPieceMoment
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The integral over the frequencies of a band

The trace of a band is an integral over the frequencies in the plane of the band and over the normal
frequency. The normal frequency integrates out. In polar coordinates the radial integral is a
Fourier inversion, and the integral over the angle remains.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation (rapidDecay_of_eq)

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The tested frequency decays faster than every power of the distance to the frequency `k`. -/
theorem exists_timeTest_decay {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hc : HasCompactSupport γ) (P : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k q : ℝ, ‖timeTest γ k q‖ ≤ A * ((1 + (k - q) ^ 2) ^ P)⁻¹ := by
  obtain ⟨A, hA, h⟩ := exists_timeTransform_decay hγ hc (2 * P)
  refine ⟨A, hA, fun k q => ?_⟩
  rw [timeTest_eq]
  refine (h (q - k)).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hA
  rw [pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ P
  nlinarith [abs_nonneg (q - k), sq_abs (q - k)]

/-- The tested frequency is continuous. -/
theorem continuous_timeTest_frequency {γ : ℝ → ℂ} (hγ : Continuous γ) (hc : HasCompactSupport γ)
    (k : ℝ) : Continuous (timeTest γ k) := by
  have h : timeTest γ k = fun q => timeTransform γ (q - k) := funext (timeTest_eq γ k)
  rw [h]
  exact (continuous_timeTransform hγ hc).comp (by fun_prop)

/-- The integral over the normal frequency of a tested radius. -/
def normalTest (K γ : ℝ → ℂ) (k r : ℝ) : ℂ := ∫ x, K x * timeTest γ k (bandRadius r 1 x)

/-- A flat kernel is integrable against every power of the normal frequency. -/
theorem FlatKernel.integrable_weight {K : ℝ → ℂ} (hK : FlatKernel K) (P : ℕ) :
    Integrable fun x => ‖K x‖ * (1 + x ^ 2) ^ P := by
  have h0 := (hK.integrable 0).norm
  have h1 := (hK.integrable P).norm
  refine ((h0.add h1).const_mul (2 ^ P)).mono'
    ((hK.continuous.norm.mul (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply, mul_zero, pow_zero, mul_one, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  have h2 : (1 + x ^ 2) ^ P ≤ 2 ^ P * (1 + |x| ^ (2 * P)) := by
    rw [pow_mul, sq_abs]
    rcases le_total (x ^ 2) 1 with h | h
    · have h3 : (1 + x ^ 2) ^ P ≤ 2 ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
      nlinarith [pow_nonneg (sq_nonneg x) P, pow_pos (two_pos : (0 : ℝ) < 2) P]
    · have h3 : (1 + x ^ 2) ^ P ≤ (2 * x ^ 2) ^ P :=
        pow_le_pow_left₀ (by positivity) (by linarith) P
      rw [mul_pow] at h3
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]
  calc _ ≤ ‖K x‖ * (2 ^ P * (1 + |x| ^ (2 * P))) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

/-- The value at normal frequency zero, up to every power of the plane frequency. -/
theorem FlatKernel.exists_normalTest_sub {K : ℝ → ℂ} (hK : FlatKernel K) {γ : ℝ → ℂ}
    (hγ : Continuous γ) (hc : HasCompactSupport γ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ k r : ℝ, 1 ≤ r → ‖normalTest K γ k r - Real.pi * timeTest γ k r‖ ≤ C / r ^ n := by
  obtain ⟨S, hS⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨C, hC, h⟩ := hK.exists_normal_bound S n n 0 0 (by omega)
  have hi : Integrable γ := hγ.integrable_of_hasCompactSupport hc
  refine ⟨(∫ T, ‖γ T‖) * C, mul_nonneg (integral_nonneg fun _ => norm_nonneg _) hC,
    fun k r hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hK0 : Integrable K := by simpa using hK.integrable 0
  have hw : Continuous fun T => wave k T := (contDiff_wave k).continuous
  have e1 (s : ℝ) : timeTest γ k s = ∫ T, γ T * wave k T * radialWave 0 T s := by
    refine integral_congr_ae (ae_of_all _ fun T => ?_)
    simp only [radialWave, pow_zero, inv_one, mul_one, wave]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hcont : Continuous fun z : ℝ × ℝ => radialWave 0 z.2 (bandRadius r 1 z.1) := by
    unfold radialWave wave bandRadius
    simp only [pow_zero, inv_one, mul_one]
    fun_prop
  have hprod : Integrable (fun z : ℝ × ℝ => K z.1 * (γ z.2 * wave k z.2) *
      radialWave 0 z.2 (bandRadius r 1 z.1)) (volume.prod volume) := by
    refine (hK0.mul_prod (hi.mul_bdd (c := 1) hw.aestronglyMeasurable
      (ae_of_all _ fun T => (norm_wave k T).le))).mul_bdd (c := 1) hcont.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_radialWave 0 _ (hr0.trans_le (le_bandRadius 1 z.1))]
    simp
  have e2 : normalTest K γ k r = ∫ T, γ T * wave k T * normalIntegral K 0 0 T r 1 := by
    have e3 : normalTest K γ k r = ∫ x, ∫ T, K x * (γ T * wave k T) *
        radialWave 0 T (bandRadius r 1 x) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      beta_reduce
      rw [e1, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun T => ?_)
      beta_reduce
      ring
    rw [e3, integral_integral_swap hprod]
    refine integral_congr_ae (ae_of_all _ fun T => ?_)
    beta_reduce
    rw [normalIntegral, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    simp only [mul_zero, pow_zero, mul_one]
    ring
  have hb (T : ℝ) : ‖γ T * wave k T * (normalIntegral K 0 0 T r 1 -
      Real.pi * radialWave 0 T r)‖ ≤ ‖γ T‖ * (C / r ^ n) := by
    rw [norm_mul, norm_mul, norm_wave, mul_one]
    by_cases hT : T ∈ tsupport γ
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h3 := h T r 1 (by simpa [Real.dist_eq] using hS hT) hr ⟨zero_le_one, le_rfl⟩
      rwa [if_pos rfl] at h3
    · rw [image_eq_zero_of_notMem_tsupport hT]
      simp
  have i1 : Integrable fun T => γ T * wave k T * normalIntegral K 0 0 T r 1 := by
    refine hprod.integral_prod_right.congr (ae_of_all _ fun T => ?_)
    beta_reduce
    rw [normalIntegral, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    simp only [mul_zero, pow_zero, mul_one]
    ring
  have i2 : Integrable fun T => γ T * wave k T * (Real.pi * radialWave 0 T r) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_right.mul_right
    refine (hγ.mul hw).mul (continuous_const.mul ?_)
    unfold radialWave wave
    fun_prop
  have e4 : normalTest K γ k r - Real.pi * timeTest γ k r =
      ∫ T, γ T * wave k T * (normalIntegral K 0 0 T r 1 - Real.pi * radialWave 0 T r) := by
    rw [e2, e1, ← integral_const_mul, ← integral_sub i1 (by simpa only [mul_left_comm] using i2)]
    refine integral_congr_ae (ae_of_all _ fun T => ?_)
    beta_reduce
    ring
  rw [e4]
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const _) (ae_of_all _ hb)).trans_eq ?_
  rw [integral_mul_const]
  ring

/-- The integral over the normal frequency decays away from the frequency `k`. -/
theorem FlatKernel.exists_normalTest_bound {K : ℝ → ℂ} (hK : FlatKernel K) {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ ∞ γ) (hc : HasCompactSupport γ) (P : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ k r : ℝ, 0 ≤ r → ‖normalTest K γ k r‖ ≤ C * ((1 + (k - r) ^ 2) ^ P)⁻¹ := by
  obtain ⟨A, hA, h⟩ := exists_timeTest_decay hγ hc P
  have hi := hK.integrable_weight P
  refine ⟨(∫ x, ‖K x‖ * (1 + x ^ 2) ^ P) * (A * 2 ^ P), mul_nonneg
    (integral_nonneg fun _ => by positivity) (by positivity), fun k r hr => ?_⟩
  refine (norm_integral_le_of_norm_le (hi.mul_const (A * 2 ^ P * ((1 + (k - r) ^ 2) ^ P)⁻¹))
    (ae_of_all _ fun x => ?_)).trans_eq (by rw [integral_mul_const]; ring)
  let s := bandRadius r 1 x
  have h1 : r ≤ s := le_bandRadius 1 x
  have h2 : s ^ 2 = r ^ 2 + x ^ 2 := by
    simp only [s, bandRadius, one_mul]
    exact Real.sq_sqrt (by positivity)
  have h3 : (s - r) ^ 2 ≤ x ^ 2 := by nlinarith
  have h4 : 1 + (k - r) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + (k - s) ^ 2) := by
    nlinarith [sq_nonneg ((k - s) - (s - r)), sq_nonneg (x * (k - s))]
  have h5 : ((1 + (k - s) ^ 2) ^ P)⁻¹ ≤ (2 * (1 + x ^ 2)) ^ P * ((1 + (k - r) ^ 2) ^ P)⁻¹ := by
    have h6 := pow_le_pow_left₀ (by positivity) h4 P
    rw [mul_pow] at h6
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((h k s).trans ?_) (norm_nonneg _)
  calc _ ≤ A * ((2 * (1 + x ^ 2)) ^ P * ((1 + (k - r) ^ 2) ^ P)⁻¹) :=
        mul_le_mul_of_nonneg_left h5 hA
    _ = _ := by rw [mul_pow]; ring

/-- The error of the integration over the normal frequency, with decay in the plane frequency and
in the distance to `k`. -/
theorem FlatKernel.exists_normalTest_error {K : ℝ → ℂ} (hK : FlatKernel K) {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ ∞ γ) (hc : HasCompactSupport γ) (Q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ k r : ℝ, 0 ≤ r → ‖normalTest K γ k r - Real.pi * timeTest γ k r‖ ≤
        C * (((1 + r ^ 2) ^ Q)⁻¹ * ((1 + (k - r) ^ 2) ^ Q)⁻¹) := by
  obtain ⟨A, hA, h1⟩ := exists_timeTest_decay hγ hc (2 * Q)
  obtain ⟨B, hB, h2⟩ := hK.exists_normalTest_bound hγ hc (2 * Q)
  obtain ⟨D, hD, h3⟩ := hK.exists_normalTest_sub hγ.continuous hc (4 * Q)
  let C := B + Real.pi * A + D
  have hC : 0 ≤ C := by positivity
  have hpi := Real.pi_pos
  refine ⟨C * 2 ^ Q, by positivity, fun k r hr => ?_⟩
  let X := ‖normalTest K γ k r - Real.pi * timeTest γ k r‖
  have hX : 0 ≤ X := norm_nonneg _
  have b1 : X ≤ C * ((1 + (k - r) ^ 2) ^ (2 * Q))⁻¹ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    have := mul_le_mul_of_nonneg_left (h1 k r) hpi.le
    have h4 : 0 ≤ D * ((1 + (k - r) ^ 2) ^ (2 * Q))⁻¹ := by positivity
    calc _ ≤ B * ((1 + (k - r) ^ 2) ^ (2 * Q))⁻¹ +
          Real.pi * (A * ((1 + (k - r) ^ 2) ^ (2 * Q))⁻¹) := add_le_add (h2 k r hr) this
      _ ≤ _ := by simp only [C]; linarith
  have b2 : X ≤ C * 4 ^ Q * ((1 + r ^ 2) ^ (2 * Q))⁻¹ := by
    have h42 : (4 : ℝ) ^ Q = 2 ^ (2 * Q) := by rw [pow_mul]; norm_num
    rcases le_total 1 r with h | h
    · refine (h3 k r h).trans ?_
      have h5 : (1 + r ^ 2) ^ (2 * Q) ≤ 4 ^ Q * r ^ (4 * Q) := by
        have h6 : (1 + r ^ 2) ^ (2 * Q) ≤ (2 * r ^ 2) ^ (2 * Q) :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) _
        refine h6.trans_eq ?_
        rw [mul_pow, h42, ← pow_mul]
        congr 2
        ring
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ D * (4 ^ Q * r ^ (4 * Q)) := mul_le_mul_of_nonneg_left h5 hD
        _ = D * 4 ^ Q * r ^ (4 * Q) := by ring
        _ ≤ _ := by
          have : D ≤ C := by simp only [C]; nlinarith
          gcongr
    · have h5 : X ≤ C := b1.trans (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀
        (one_le_pow₀ (by nlinarith [sq_nonneg (k - r)]))))
      refine h5.trans ?_
      have h6 : (1 + r ^ 2) ^ (2 * Q) ≤ 4 ^ Q := by
        rw [h42]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
      rw [mul_assoc, ← div_eq_mul_inv]
      exact le_mul_of_one_le_right hC ((one_le_div (by positivity)).mpr h6)
  refine le_of_sq_le_sq ?_ (by positivity)
  calc X ^ 2 = X * X := sq X
    _ ≤ (C * ((1 + (k - r) ^ 2) ^ (2 * Q))⁻¹) * (C * 4 ^ Q * ((1 + r ^ 2) ^ (2 * Q))⁻¹) :=
      mul_le_mul b1 b2 hX (by positivity)
    _ = _ := by
      have h42 : (4 : ℝ) ^ Q = (2 ^ Q) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h42, mul_comm 2 Q, pow_mul, pow_mul, ← inv_pow, ← inv_pow]
      ring

/-- The radial integral over the whole line is a Fourier inversion. -/
theorem integral_radial {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (k a : ℝ) :
    ∫ r : ℝ, r * (wave r a * timeTest (fun T => (ρ T : ℂ)) k r) =
      2 * Real.pi * (wave k a * (k * ρ a - Complex.I * deriv ρ a)) := by
  let γ : ℝ → ℂ := fun T => (ρ T : ℂ)
  have hγ : ContDiff ℝ ∞ γ := Complex.ofRealCLM.contDiff.comp hρ
  have hγc : HasCompactSupport γ := hc.comp_left (g := Complex.ofReal) rfl
  have hγ' : ContDiff ℝ ∞ (deriv γ) := hγ.iterate_deriv 1
  have hd : deriv γ a = ((deriv ρ a : ℝ) : ℂ) :=
    ((hρ.differentiable (by simp) a).hasDerivAt.ofReal_comp).deriv
  have hint {δ : ℝ → ℂ} (hδ : ContDiff ℝ ∞ δ) (hδc : HasCompactSupport δ) :
      Integrable fun τ => timeTransform δ τ * wave τ a := by
    obtain ⟨A, hA, h⟩ := exists_timeTest_decay hδ hδc 1
    have hw : Continuous fun τ : ℝ => wave τ a := by
      unfold wave
      fun_prop
    refine (integrable_inv_one_add_sq.const_mul A).mono'
      ((continuous_timeTransform hδ.continuous hδc).mul hw).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h3 := h 0 x
    rw [timeTest_eq, sub_zero, zero_sub, neg_sq, pow_one] at h3
    rwa [norm_mul, norm_wave, mul_one]
  have e1 : ∫ r : ℝ, (r : ℂ) * (wave r a * timeTest γ k r) =
      ∫ τ : ℝ, ((τ + k : ℝ) : ℂ) * (wave (τ + k) a * timeTest γ k (τ + k)) :=
    (integral_add_right_eq_self (fun r : ℝ => (r : ℂ) * (wave r a * timeTest γ k r)) k).symm
  have e2 (τ : ℝ) : ((τ + k : ℝ) : ℂ) * (wave (τ + k) a * timeTest γ k (τ + k)) =
      wave k a * (k * (timeTransform γ τ * wave τ a)) -
        wave k a * (Complex.I * (timeTransform (deriv γ) τ * wave τ a)) := by
    have h1 : wave (τ + k) a = wave τ a * wave k a := by
      simp only [wave, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [timeTest_eq, add_sub_cancel_right, timeTransform_deriv hγ hγc, h1]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  change ∫ r : ℝ, (r : ℂ) * (wave r a * timeTest γ k r) = _
  rw [e1]
  simp only [e2]
  rw [integral_sub (((hint hγ hγc).const_mul _).const_mul _)
    (((hint hγ' hγc.deriv).const_mul _).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_timeTransform hγ hγc,
    integral_timeTransform hγ' hγc.deriv, hd]
  ring

private theorem integrable_line_weight : Integrable fun r : ℝ => |r| * ((1 + r ^ 2) ^ 2)⁻¹ := by
  refine integrable_inv_one_add_sq.mono' (Continuous.aestronglyMeasurable
    (continuous_abs.mul (Continuous.inv₀ (by fun_prop) fun x => by positivity)))
    (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (|r| - 1), sq_abs r, sq_nonneg r, mul_nonneg (sq_nonneg r) (abs_nonneg r)]

/-- The half line of negative radii contributes a rapidly decaying term. -/
theorem exists_radial_half {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k a : ℝ, 1 ≤ k →
      ‖(∫ r in Ioi (0 : ℝ), (r : ℂ) * (wave r a * timeTest (fun T => (ρ T : ℂ)) k r)) -
        2 * Real.pi * (wave k a * (k * ρ a - Complex.I * deriv ρ a))‖ ≤ C / k ^ N := by
  let γ : ℝ → ℂ := fun T => (ρ T : ℂ)
  have hγ : ContDiff ℝ ∞ γ := Complex.ofRealCLM.contDiff.comp hρ
  have hγc : HasCompactSupport γ := hc.comp_left (g := Complex.ofReal) rfl
  obtain ⟨A, hA, h⟩ := exists_timeTest_decay hγ hγc (N + 2)
  have hI := integrable_line_weight
  refine ⟨A * ∫ r : ℝ, |r| * ((1 + r ^ 2) ^ 2)⁻¹, mul_nonneg hA
    (integral_nonneg fun _ => by positivity), fun k a hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  let f : ℝ → ℂ := fun r => (r : ℂ) * (wave r a * timeTest γ k r)
  have hf : Continuous f := by
    have hw : Continuous fun τ : ℝ => wave τ a := by
      unfold wave
      fun_prop
    exact Complex.continuous_ofReal.mul (hw.mul (continuous_timeTest_frequency hγ.continuous hγc k))
  have hle (r : ℝ) : ‖f r‖ ≤ |r| * (A * ((1 + (k - r) ^ 2) ^ (N + 2))⁻¹) := by
    simp only [f]
    rw [norm_mul, norm_mul, norm_wave, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h k r) (abs_nonneg r)
  have hfi : Integrable f := by
    refine (hI.const_mul (A * (2 * (1 + k ^ 2)) ^ 2)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun r => (hle r).trans ?_)
    have h1 : 1 + r ^ 2 ≤ 2 * (1 + k ^ 2) * (1 + (k - r) ^ 2) := by
      nlinarith [sq_nonneg (r - 2 * k), sq_nonneg (k * (k - r)), sq_nonneg k]
    have h2 : ((1 + (k - r) ^ 2) ^ (N + 2))⁻¹ ≤ (2 * (1 + k ^ 2)) ^ 2 * ((1 + r ^ 2) ^ 2)⁻¹ := by
      have h3 : (1 + (k - r) ^ 2) ^ 2 ≤ (1 + (k - r) ^ 2) ^ (N + 2) :=
        pow_le_pow_right₀ (by nlinarith [sq_nonneg (k - r)]) (by omega)
      refine (inv_anti₀ (by positivity) h3).trans ?_
      have h4 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow] at h4
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc _ ≤ |r| * (A * ((2 * (1 + k ^ 2)) ^ 2 * ((1 + r ^ 2) ^ 2)⁻¹)) := by gcongr
      _ = _ := by ring
  have e1 : (∫ r in Ioi (0 : ℝ), f r) - 2 * Real.pi * (wave k a * (k * ρ a -
      Complex.I * deriv ρ a)) = -∫ r in Iic (0 : ℝ), f r := by
    rw [← integral_radial hρ hc k a]
    have h1 := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hfi
    rw [compl_Ioi] at h1
    change (∫ r in Ioi (0 : ℝ), f r) - ∫ r, f r = _
    rw [← h1]
    ring
  change ‖(∫ r in Ioi (0 : ℝ), f r) - _‖ ≤ _
  rw [e1, norm_neg]
  have h5 : ‖∫ r in Iic (0 : ℝ), f r‖ ≤
      ∫ r in Iic (0 : ℝ), A * (k ^ N)⁻¹ * (|r| * ((1 + r ^ 2) ^ 2)⁻¹) := by
    refine norm_integral_le_of_norm_le (hI.const_mul _).integrableOn
      ((ae_restrict_iff' measurableSet_Iic).mpr (ae_of_all _ fun r hr => (hle r).trans ?_))
    have hr' : r ≤ 0 := hr
    have h6 : k ^ N * (1 + r ^ 2) ^ 2 ≤ (1 + (k - r) ^ 2) ^ (N + 2) := by
      rw [pow_add]
      refine mul_le_mul (pow_le_pow_left₀ hk0.le ?_ N) (pow_le_pow_left₀ (by positivity) ?_ 2)
        (by positivity) (by positivity)
      · nlinarith [mul_nonneg hk0.le (neg_nonneg.mpr hr'), sq_nonneg r]
      · nlinarith [mul_nonneg hk0.le (neg_nonneg.mpr hr'), sq_nonneg k]
    calc _ ≤ |r| * (A * (k ^ N * (1 + r ^ 2) ^ 2)⁻¹) := by gcongr
      _ = _ := by rw [mul_inv]; ring
  refine h5.trans ?_
  rw [integral_const_mul]
  have h7 : ∫ r in Iic (0 : ℝ), |r| * ((1 + r ^ 2) ^ 2)⁻¹ ≤ ∫ r : ℝ, |r| * ((1 + r ^ 2) ^ 2)⁻¹ :=
    setIntegral_le_integral hI (ae_of_all _ fun _ => by positivity)
  calc _ ≤ A * (k ^ N)⁻¹ * ∫ r : ℝ, |r| * ((1 + r ^ 2) ^ 2)⁻¹ := by gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **The integral over the frequencies of a band.** -/
theorem FlatKernel.rapidDecay_plane {K : ℝ → ℂ} (hK : FlatKernel K) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (L : ℝ) :
    RapidDecay fun k => (∫ q : ℝ × ℝ, wave L q.1 *
      normalTest K (fun T => (ρ T : ℂ)) k (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))) -
        ((2 * Real.pi ^ 2 : ℝ) : ℂ) * ∫ x in (-Real.pi)..Real.pi, wave k (L * Real.cos x) *
          (k * ρ (L * Real.cos x) - Complex.I * deriv ρ (L * Real.cos x)) := by
  let γ : ℝ → ℂ := fun T => (ρ T : ℂ)
  have hpi := Real.pi_pos
  have hγ : ContDiff ℝ ∞ γ := Complex.ofRealCLM.contDiff.comp hρ
  have hγc : HasCompactSupport γ := hc.comp_left (g := Complex.ofReal) rfl
  intro N
  obtain ⟨C₁, hC₁, h₁⟩ := hK.exists_normalTest_error hγ hγc (N + 2)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_radial_half hρ hc N
  obtain ⟨A, hA, hdec⟩ := exists_timeTest_decay hγ hγc 2
  let J := ∫ r : ℝ, |r| * ((1 + r ^ 2) ^ 2)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  have hI := integrable_line_weight
  let A' : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
  have hfin : IsFiniteMeasure A' := ⟨by simp [A']⟩
  have hA' : A'.real univ = 2 * Real.pi := by
    simp only [A', measureReal_restrict_apply_univ, Real.volume_real_Ioo]
    rw [max_eq_left (by linarith)]
    ring
  refine ⟨2 * Real.pi * (C₁ * 2 ^ N * J + Real.pi * C₂), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  have hk0 : 0 < k := one_pos.trans_le hk
  let e : ℝ → ℂ := fun r => normalTest K γ k r - Real.pi * timeTest γ k r
  let g : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * (wave p.1 (L * Real.cos p.2) * timeTest γ k p.1)
  let d : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * (wave p.1 (L * Real.cos p.2) * e p.1)
  have hset : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hmeas : (volume : Measure (ℝ × ℝ)).restrict polarCoord.target =
      (volume.restrict (Ioi (0 : ℝ))).prod A' := by
    rw [hset, Measure.volume_eq_prod, Measure.prod_restrict]
  have e1 : ∫ q : ℝ × ℝ, wave L q.1 * normalTest K γ k (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) =
      ∫ p, (Real.pi * g p + d p) ∂((volume.restrict (Ioi (0 : ℝ))).prod A') := by
    rw [← integral_comp_polarCoord_symm, ← hmeas]
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have hp0 : 0 < p.1 := hp.1
    have h3 : Real.sqrt ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2) = p.1 := by
      have : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
      rw [this, Real.sqrt_sq hp0.le]
    have h4 : wave L (p.1 * Real.cos p.2) = wave p.1 (L * Real.cos p.2) := by
      simp only [wave]
      congr 2
      push_cast
      ring
    simp only [polarCoord_symm_apply, h3, h4, g, d, e, Complex.real_smul]
    ring
  have hwave : Continuous fun p : ℝ × ℝ => wave p.1 (L * Real.cos p.2) := by
    unfold wave
    fun_prop
  have hgc : Continuous g := (Complex.continuous_ofReal.comp continuous_fst).mul
    (hwave.mul ((continuous_timeTest_frequency hγ.continuous hγc k).comp continuous_fst))
  have hec : StronglyMeasurable e := by
    have hm : StronglyMeasurable fun r => normalTest K γ k r := by
      have h5 : Continuous fun z : ℝ × ℝ => K z.2 * timeTest γ k (bandRadius z.1 1 z.2) :=
        (hK.continuous.comp continuous_snd).mul
          ((continuous_timeTest_frequency hγ.continuous hγc k).comp (by
            unfold bandRadius
            fun_prop))
      exact h5.stronglyMeasurable.integral_prod_right'
    exact hm.sub ((continuous_const.mul
      (continuous_timeTest_frequency hγ.continuous hγc k)).stronglyMeasurable)
  have hdm : StronglyMeasurable d :=
    (Complex.continuous_ofReal.comp continuous_fst).stronglyMeasurable.mul
      (hwave.stronglyMeasurable.mul (hec.comp_measurable measurable_fst))
  have hdom : Integrable (fun p : ℝ × ℝ => |p.1| * ((1 + p.1 ^ 2) ^ 2)⁻¹)
      ((volume.restrict (Ioi (0 : ℝ))).prod A') :=
    (hI.restrict (s := Ioi 0)).comp_fst A'
  have hprodpos : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod A'), 0 < p.1 := by
    rw [← hmeas]
    exact (ae_restrict_iff' polarCoord.open_target.measurableSet).mpr (ae_of_all _ fun p hp => hp.1)
  have hdb : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod A'),
      ‖d p‖ ≤ C₁ * 2 ^ N * (k ^ N)⁻¹ * (|p.1| * ((1 + p.1 ^ 2) ^ 2)⁻¹) := by
    filter_upwards [hprodpos] with p hp
    simp only [d]
    rw [norm_mul, norm_mul, norm_wave, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h6 := h₁ k p.1 hp.le
    have h7 := centered_weights_le k p.1 N
    have h8 : ((1 + k ^ 2) ^ N)⁻¹ ≤ (k ^ N)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hk0.le (by nlinarith) N)
    have h9 : ((1 + p.1 ^ 2) ^ (N + 2))⁻¹ * ((1 + (k - p.1) ^ 2) ^ (N + 2))⁻¹ ≤
        2 ^ N * (k ^ N)⁻¹ * ((1 + p.1 ^ 2) ^ 2)⁻¹ := by
      rw [pow_add, pow_add, mul_inv, mul_inv]
      have h10 : ((1 + (k - p.1) ^ 2) ^ 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg (k - p.1)]))
      calc _ = (((1 + p.1 ^ 2) ^ N)⁻¹ * ((1 + (k - p.1) ^ 2) ^ N)⁻¹) * ((1 + p.1 ^ 2) ^ 2)⁻¹ *
            ((1 + (k - p.1) ^ 2) ^ 2)⁻¹ := by ring
        _ ≤ (2 ^ N * ((1 + k ^ 2) ^ N)⁻¹) * ((1 + p.1 ^ 2) ^ 2)⁻¹ * 1 := by gcongr
        _ ≤ (2 ^ N * (k ^ N)⁻¹) * ((1 + p.1 ^ 2) ^ 2)⁻¹ * 1 := by gcongr
        _ = _ := by ring
    calc _ ≤ |p.1| * (C₁ * (2 ^ N * (k ^ N)⁻¹ * ((1 + p.1 ^ 2) ^ 2)⁻¹)) := by
          gcongr
          exact h6.trans (by gcongr)
      _ = _ := by ring
  have hdi : Integrable d ((volume.restrict (Ioi (0 : ℝ))).prod A') :=
    (hdom.const_mul _).mono' hdm.aestronglyMeasurable hdb
  have hgi : Integrable g ((volume.restrict (Ioi (0 : ℝ))).prod A') := by
    refine (hdom.const_mul (A * (2 * (1 + k ^ 2)) ^ 2)).mono' hgc.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    simp only [g]
    rw [norm_mul, norm_mul, norm_wave, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 1 + p.1 ^ 2 ≤ 2 * (1 + k ^ 2) * (1 + (k - p.1) ^ 2) := by
      nlinarith [sq_nonneg (p.1 - 2 * k), sq_nonneg (k * (k - p.1)), sq_nonneg k]
    have h2 : ((1 + (k - p.1) ^ 2) ^ 2)⁻¹ ≤ (2 * (1 + k ^ 2)) ^ 2 * ((1 + p.1 ^ 2) ^ 2)⁻¹ := by
      have h4 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow] at h4
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc _ ≤ |p.1| * (A * ((2 * (1 + k ^ 2)) ^ 2 * ((1 + p.1 ^ 2) ^ 2)⁻¹)) := by
          gcongr
          exact (hdec k p.1).trans (by gcongr)
      _ = _ := by ring
  have hdbound : ‖∫ p, d p ∂((volume.restrict (Ioi (0 : ℝ))).prod A')‖ ≤
      C₁ * 2 ^ N * (k ^ N)⁻¹ * (J * (2 * Real.pi)) := by
    refine (norm_integral_le_of_norm_le (hdom.const_mul _) hdb).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h11 := integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ))) (ν := A')
      (fun r : ℝ => |r| * ((1 + r ^ 2) ^ 2)⁻¹) (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, smul_eq_mul] at h11
    rw [h11, hA']
    exact mul_le_mul_of_nonneg_right (setIntegral_le_integral hI
      (ae_of_all _ fun _ => by positivity))
      (by positivity)
  have e2 : ∫ p, g p ∂((volume.restrict (Ioi (0 : ℝ))).prod A') =
      ∫ x in Ioo (-Real.pi) Real.pi, ∫ r in Ioi (0 : ℝ), g (r, x) := integral_prod_symm _ hgi
  let h : ℝ → ℂ := fun x => 2 * Real.pi * (wave k (L * Real.cos x) *
    (k * ρ (L * Real.cos x) - Complex.I * deriv ρ (L * Real.cos x)))
  have hρ' : ContDiff ℝ ∞ (deriv ρ) := hρ.iterate_deriv 1
  have hh : Continuous h := by
    have h3 := hρ.continuous
    have h4 := hρ'.continuous
    have h5 := (contDiff_wave k).continuous
    simp only [h]
    fun_prop
  have hhi : IntegrableOn h (Ioo (-Real.pi) Real.pi) :=
    (hh.integrableOn_Icc (a := -Real.pi) (b := Real.pi)).mono_set Ioo_subset_Icc_self
  have e3 : ∫ x in (-Real.pi)..Real.pi, wave k (L * Real.cos x) *
      (k * ρ (L * Real.cos x) - Complex.I * deriv ρ (L * Real.cos x)) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ x in Ioo (-Real.pi) Real.pi, h x := by
    have h6 : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [h]
    rw [← mul_assoc, inv_mul_cancel₀ h6, one_mul]
  have hgb : ‖(∫ p, g p ∂((volume.restrict (Ioi (0 : ℝ))).prod A')) -
      ∫ x in Ioo (-Real.pi) Real.pi, h x‖ ≤ C₂ / k ^ N * (2 * Real.pi) := by
    rw [e2, ← integral_sub hgi.integral_prod_right hhi]
    refine (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun x => h₂ k (L * Real.cos x) hk)).trans ?_
    rw [hA']
  have h6 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have e4 : (∫ q : ℝ × ℝ, wave L q.1 * normalTest K γ k (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))) -
      ((2 * Real.pi ^ 2 : ℝ) : ℂ) * ∫ x in (-Real.pi)..Real.pi, wave k (L * Real.cos x) *
        (k * ρ (L * Real.cos x) - Complex.I * deriv ρ (L * Real.cos x)) =
      Real.pi * ((∫ p, g p ∂((volume.restrict (Ioi (0 : ℝ))).prod A')) -
        ∫ x in Ioo (-Real.pi) Real.pi, h x) +
          ∫ p, d p ∂((volume.restrict (Ioi (0 : ℝ))).prod A') := by
    rw [e1, e3, integral_add (hgi.const_mul _) hdi, integral_const_mul]
    push_cast
    field_simp
    ring
  change ‖(∫ q : ℝ × ℝ, wave L q.1 * normalTest K γ k (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))) - _‖ ≤ _
  rw [e4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
  calc _ ≤ Real.pi * (C₂ / k ^ N * (2 * Real.pi)) +
          C₁ * 2 ^ N * (k ^ N)⁻¹ * (J * (2 * Real.pi)) := by
        gcongr
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

end HearingTetrahedra.Wave.RowEvaluation
