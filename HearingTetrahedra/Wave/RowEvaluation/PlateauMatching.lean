import HearingTetrahedra.Wave.PeriodicTrace.PolynomialSymbol
import HearingTetrahedra.Wave.RowEvaluation.UniformNonstationary
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Matching on an aperture plateau

A section integral over positions `y` of a superposition of plane waves with frequency
differences `w` localizes at `w = 0`. If the aperture is one on a ball that contains all
stationary positions, the localization is exact to every order: there are no corrections from
the derivatives of the aperture or of the amplitude.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology FourierTransform SchwartzMap RealInnerProductSpace
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- Two oscillations of the same frequency multiply. -/
theorem wave_add (K s t : ℝ) : wave K (s + t) = wave K s * wave K t := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The superposition of plane waves with frequency differences `w` at the position `y`. -/
def planeSum (Φ : V × U → ℝ) (G : V × U → ℂ) (k : ℝ) (y : V) (u : U) : ℂ :=
  ∫ w : V, wave k (⟪y, w⟫ + Φ (w, u)) * G (w, u)

/-- Fourier inversion for a smooth compactly supported function, at frequency `k`. -/
theorem integral_planeWave {H : V → ℂ} (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) {k : ℝ}
    (hk : 0 < k) :
    Integrable (fun y : V => ∫ w : V, wave k ⟪y, w⟫ * H w) ∧
      ∫ y : V, ∫ w : V, wave k ⟪y, w⟫ * H w =
        ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V * H 0 := by
  let S : 𝓢(V, ℂ) := hc.toSchwartzMap hH
  let F : V → ℂ := (𝓕⁻ S : 𝓢(V, ℂ))
  have hπ := Real.pi_pos
  have hr : (0 : ℝ) < k / (2 * Real.pi) := by positivity
  have he (y : V) : ∫ w : V, wave k ⟪y, w⟫ * H w = F ((k / (2 * Real.pi)) • y) := by
    change _ = (𝓕⁻ S : 𝓢(V, ℂ)) ((k / (2 * Real.pi)) • y)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    change _ = _ * H w
    rw [wave, real_inner_smul_right, real_inner_comm]
    congr 2
    push_cast
    field_simp
  have hF : Integrable F := (𝓕⁻ S : 𝓢(V, ℂ)).integrable
  have h0 : ∫ x, F x = H 0 := by
    have h1 : (𝓕 (𝓕⁻ S) : 𝓢(V, ℂ)) 0 = S 0 := by rw [FourierTransform.fourier_fourierInv_eq]
    rw [SchwartzMap.fourier_coe, Real.fourier_eq] at h1
    have h2 : ∫ v : V, F v = S 0 := by simpa using h1
    exact h2
  simp only [he]
  refine ⟨hF.comp_smul hr.ne', ?_⟩
  rw [Measure.integral_comp_smul, h0, abs_of_nonneg (by positivity), Complex.real_smul]
  congr 1
  rw [← inv_pow, inv_div]
  push_cast
  rfl

/-- Integration over all positions gives the value at zero frequency difference. -/
theorem integral_planeSum {Φ : V × U → ℝ} {G : V × U → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) {k : ℝ} (hk : 0 < k) (u : U) :
    Integrable (fun y => planeSum Φ G k y u) ∧ ∫ y, planeSum Φ G k y u =
      ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V * (wave k (Φ (0, u)) * G (0, u)) := by
  have hs : ContDiff ℝ ∞ fun w : V => (w, u) := contDiff_id.prodMk contDiff_const
  have hcs : HasCompactSupport fun w : V => wave k (Φ (w, u)) * G (w, u) := by
    apply HasCompactSupport.intro (hc.isCompact.image continuous_fst)
    intro w hw
    rw [image_eq_zero_of_notMem_tsupport fun h => hw ⟨(w, u), h, rfl⟩, mul_zero]
  have h := integral_planeWave (((contDiff_wave k).comp (hΦ.comp hs)).mul (hG.comp hs)) hcs hk
  have he (y : V) : planeSum Φ G k y u =
      ∫ w : V, wave k ⟪y, w⟫ * (wave k (Φ (w, u)) * G (w, u)) :=
    integral_congr_ae (ae_of_all _ fun w => by simp only [wave_add, mul_assoc])
  simp only [he]
  exact h

omit [MeasurableSpace V] [BorelSpace V] in
/-- A smooth cutoff in the unit direction and the inverse distance, supported where the
phase is not stationary. -/
private theorem exists_direction_cutoff {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    ∃ κ : V × ℝ → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      (∀ z ∈ tsupport κ, |z.2| * r < ‖z.1‖) ∧
      ∀ e : V, ‖e‖ = 1 → ∀ s ∈ Icc 0 R⁻¹, κ (e, s) = 1 := by
  have hR0 : 0 < R := hr.trans_lt hR
  have hC : IsCompact (Metric.sphere (0 : V) 1 ×ˢ Icc (0 : ℝ) R⁻¹) :=
    (isCompact_sphere _ _).prod isCompact_Icc
  have hZ : IsClosed {z : V × ℝ | ‖z.1‖ ≤ |z.2| * r} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hd : Disjoint (Metric.sphere (0 : V) 1 ×ˢ Icc (0 : ℝ) R⁻¹)
      {z : V × ℝ | ‖z.1‖ ≤ |z.2| * r} := by
    rw [disjoint_left]
    rintro ⟨e, s⟩ ⟨he, hs⟩ hz
    have he' : ‖e‖ = 1 := by simpa using he
    have h1 : 1 ≤ |s| * r := by simpa [he'] using hz
    rw [abs_of_nonneg hs.1] at h1
    have h2 : s * r ≤ R⁻¹ * r := mul_le_mul_of_nonneg_right hs.2 hr
    have h3 : R⁻¹ * r < 1 := by rwa [inv_mul_lt_iff₀ hR0, mul_one]
    linarith
  obtain ⟨κ, h1, h2, h3, h4⟩ := exists_smooth_selector hC hZ hd
  refine ⟨κ, h1, h2, fun z hz => ?_, fun e he s hs => ?_⟩
  · by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (h4 z (not_lt.mp h)) hz
  · exact (h3 (e, s) ⟨by simpa using he, hs⟩).self_of_nhds

/-- Away from the stationary positions a superposition of plane waves decays faster than
every power of the frequency and of the distance. -/
theorem exists_planeSum_decay {Φ : V × U → ℝ} {G : V × U → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
    (hslope : ∀ z ∈ tsupport G, ∀ e : V, |fderiv ℝ Φ z (e, 0)| ≤ r * ‖e‖) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : V) (u : U), R ≤ ‖y‖ → ∀ k : ℝ, 0 < k →
      ‖planeSum Φ G k y u‖ ≤ C / (k * ‖y‖) ^ N := by
  obtain ⟨κ, h1, h2, h3, h4⟩ := exists_direction_cutoff (V := V) hr hR
  let ψ : ((V × ℝ) × U) × V → ℝ := fun z => ⟪z.1.1.1, z.2⟫ + z.1.1.2 * Φ (z.2, z.1.2)
  let g : ((V × ℝ) × U) × V → ℂ := fun z => (κ z.1.1 : ℂ) * G (z.2, z.1.2)
  let v : (V × ℝ) × U → V := fun p => p.1.1
  have hproj : ContDiff ℝ ∞ fun z : ((V × ℝ) × U) × V => (z.2, z.1.2) := by fun_prop
  have hv : ContDiff ℝ ∞ v := by fun_prop
  have hψ : ContDiff ℝ ∞ ψ :=
    (ContDiff.inner ℝ (by fun_prop) (by fun_prop)).add
      (ContDiff.mul (by fun_prop) (hΦ.comp hproj))
  have hg : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp (h1.comp (by fun_prop :
      ContDiff ℝ ∞ fun z : ((V × ℝ) × U) × V => z.1.1))).mul (hG.comp hproj)
  have hsupp : tsupport g ⊆ {z | z.1.1 ∈ tsupport κ ∧ (z.2, z.1.2) ∈ tsupport G} := by
    apply closure_minimal
    · intro z hz
      refine ⟨subset_tsupport κ fun h => hz ?_, subset_tsupport G fun h => hz ?_⟩
      · simp [g, h]
      · simp [g, h]
    · exact ((isClosed_tsupport κ).preimage (by fun_prop)).inter
        ((isClosed_tsupport G).preimage (by fun_prop))
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro
      ((h2.isCompact.prod (hc.isCompact.image continuous_snd)).prod
        (hc.isCompact.image continuous_fst))
    intro z hz
    by_contra h
    have h' := hsupp (subset_tsupport g h)
    exact hz ⟨⟨h'.1, ⟨_, h'.2, rfl⟩⟩, ⟨_, h'.2, rfl⟩⟩
  have hder (z : ((V × ℝ) × U) × V) : sliceDeriv v ψ z =
      ‖z.1.1.1‖ ^ 2 + z.1.1.2 * fderiv ℝ Φ (z.2, z.1.2) (z.1.1.1, 0) := by
    obtain ⟨⟨⟨e, s⟩, u⟩, w⟩ := z
    rw [← fderiv_slice v hψ ((e, s), u) w]
    have h5 : HasFDerivAt (fun w : V => Φ (w, u))
        ((fderiv ℝ Φ (w, u)).comp (ContinuousLinearMap.inl ℝ V U)) w :=
      ((hΦ.differentiable (by simp) (w, u)).hasFDerivAt).comp w
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) w u)
    have h6 : HasFDerivAt (fun w : V => ⟪e, w⟫) (innerSL ℝ e) w := (innerSL ℝ e).hasFDerivAt
    have h7 : fderiv ℝ (fun w : V => ψ (((e, s), u), w)) w = _ :=
      (h6.add (h5.const_mul s)).fderiv
    rw [h7]
    simp [v]
  have hn : ∀ z ∈ tsupport g, sliceDeriv v ψ z ≠ 0 := by
    intro z hz
    obtain ⟨ha, hb⟩ := hsupp hz
    have h5 := h3 _ ha
    have h6 := hslope _ hb z.1.1.1
    have h7 : 0 < ‖z.1.1.1‖ := (mul_nonneg (abs_nonneg _) hr).trans_lt h5
    rw [hder]
    have h8 : |z.1.1.2 * fderiv ℝ Φ (z.2, z.1.2) (z.1.1.1, 0)| < ‖z.1.1.1‖ ^ 2 := by
      rw [abs_mul]
      calc |z.1.1.2| * |fderiv ℝ Φ (z.2, z.1.2) (z.1.1.1, 0)|
          ≤ |z.1.1.2| * (r * ‖z.1.1.1‖) := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
        _ = (|z.1.1.2| * r) * ‖z.1.1.1‖ := by ring
        _ < ‖z.1.1.1‖ * ‖z.1.1.1‖ := mul_lt_mul_of_pos_right h5 h7
        _ = ‖z.1.1.1‖ ^ 2 := by ring
    have h9 := (abs_lt.mp h8).1
    linarith
  obtain ⟨C, hC, h⟩ := exists_uniform_decay (volume : Measure V) hψ hv N hg hgc hn
  refine ⟨C, hC, fun y u hy k hk => ?_⟩
  have hR0 : 0 < R := hr.trans_lt hR
  have hy0 : 0 < ‖y‖ := hR0.trans_le hy
  have h5 := h ((‖y‖⁻¹ • y, ‖y‖⁻¹), u) (k * ‖y‖) (mul_pos hk hy0)
  have h6 : κ (‖y‖⁻¹ • y, ‖y‖⁻¹) = 1 :=
    h4 _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']) _
      ⟨by positivity, inv_anti₀ hR0 hy⟩
  refine (congrArg norm (integral_congr_ae (ae_of_all _ fun w => ?_))).trans_le h5
  have h7 : k * (⟪y, w⟫ + Φ (w, u)) =
      k * ‖y‖ * (‖y‖⁻¹ * ⟪y, w⟫ + ‖y‖⁻¹ * Φ (w, u)) := by field_simp
  simp only [g, ψ, h6, Complex.ofReal_one, one_mul, wave, real_inner_smul_left, h7]

variable [FiniteDimensional ℝ U]

/-- The superposition of plane waves is continuous in the position and the parameter. -/
theorem continuous_planeSum {Φ : V × U → ℝ} {G : V × U → ℂ} (hΦ : Continuous Φ)
    (hG : Continuous G) (hc : HasCompactSupport G) (k : ℝ) :
    Continuous fun z : V × U => planeSum Φ G k z.1 z.2 := by
  have hS : IsCompact (Prod.fst '' tsupport G) := hc.isCompact.image continuous_fst
  have he : (fun z : V × U => planeSum Φ G k z.1 z.2) = fun z : V × U =>
      ∫ w in Prod.fst '' tsupport G, wave k (⟪z.1, w⟫ + Φ (w, z.2)) * G (w, z.2) := by
    funext z
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport fun h => hw ⟨(w, z.2), h, rfl⟩, mul_zero]
  rw [he]
  refine continuous_parametric_integral_of_continuous ?_ hS
  exact ((contDiff_wave k).continuous.comp ((Continuous.inner (by fun_prop) (by fun_prop)).add
    (hΦ.comp (by fun_prop)))).mul (hG.comp (by fun_prop))

/-- A negative power of the distance outside a ball is bounded by an integrable weight. -/
theorem inv_pow_le {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) (n : ℕ) :
    1 / t ^ n ≤ ((1 + R) / R) ^ n * (1 + t) ^ (-(n : ℝ)) := by
  have ht0 : 0 < t := hR.trans_le ht
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div, ← div_eq_mul_inv, ← div_pow,
    ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [inv_eq_one_div, div_div, div_le_div_iff₀ ht0 (by positivity)]
  nlinarith

/-- The error of the matching at one parameter, uniformly in the parameter. -/
theorem exists_matching_bound {Φ : V × U → ℝ} {G : V × U → ℂ} {a : V → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (ha : Continuous a) (hac : HasCompactSupport a) {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
    (hslope : ∀ z ∈ tsupport G, ∀ e : V, |fderiv ℝ Φ z (e, 0)| ≤ r * ‖e‖)
    (hone : ∀ y : V, ‖y‖ < R → a y = 1) (N : ℕ) :
    ∃ D : ℝ, ∀ (u : U) (k : ℝ), 1 ≤ k → ‖(∫ y, a y * planeSum Φ G k y u) -
      ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V * (wave k (Φ (0, u)) * G (0, u))‖ ≤ D / k ^ N := by
  obtain ⟨n, hnN, hnV⟩ : ∃ n : ℕ, N ≤ n ∧ finrank ℝ V < n :=
    ⟨N + finrank ℝ V + 1, by omega, by omega⟩
  obtain ⟨C, hC, hdecay⟩ := exists_planeSum_decay hΦ hG hc hr hR hslope n
  obtain ⟨A, hA⟩ := ha.bounded_above_of_compact_support hac
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hR0 : 0 < R := hr.trans_lt hR
  have hbr : Integrable (fun y : V => (1 + ‖y‖) ^ (-(n : ℝ))) :=
    integrable_one_add_norm (by exact_mod_cast hnV)
  refine ⟨(A + 1) * C * ((1 + R) / R) ^ n * ∫ y : V, (1 + ‖y‖) ^ (-(n : ℝ)),
    fun u k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  obtain ⟨hi, he⟩ := integral_planeSum hΦ hG hc hk0 u
  have hcu : Continuous fun y => planeSum Φ G k y u :=
    (continuous_planeSum hΦ.continuous hG.continuous hc k).comp
      (by fun_prop : Continuous fun y : V => (y, u))
  have hia : Integrable fun y => a y * planeSum Φ G k y u :=
    (ha.mul hcu).integrable_of_hasCompactSupport hac.mul_right
  rw [← he, ← integral_sub hia hi]
  have hle : ∀ y : V, ‖a y * planeSum Φ G k y u - planeSum Φ G k y u‖ ≤
      (A + 1) * C * ((1 + R) / R) ^ n / k ^ N * (1 + ‖y‖) ^ (-(n : ℝ)) := by
    intro y
    by_cases hy : ‖y‖ < R
    · rw [hone y hy, one_mul, sub_self, norm_zero]
      positivity
    have hy' : R ≤ ‖y‖ := not_lt.mp hy
    have h1 : ‖a y * planeSum Φ G k y u - planeSum Φ G k y u‖ ≤
        (A + 1) * (C / (k * ‖y‖) ^ n) := by
      rw [show a y * planeSum Φ G k y u - planeSum Φ G k y u =
        (a y - 1) * planeSum Φ G k y u by ring, norm_mul]
      refine mul_le_mul ?_ (hdecay y u hy' k hk0) (norm_nonneg _) (by positivity)
      exact (norm_sub_le _ _).trans (by simpa using hA y)
    refine h1.trans ?_
    have h2 := inv_pow_le hR0 hy' n
    have h3 : (1 : ℝ) / k ^ n ≤ 1 / k ^ N :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk hnN)
    rw [mul_pow]
    generalize (1 + ‖y‖) ^ (-(n : ℝ)) = q at h2 ⊢
    generalize ((1 + R) / R) ^ n = p at h2 ⊢
    calc (A + 1) * (C / (k ^ n * ‖y‖ ^ n))
        = (A + 1) * C * ((1 / k ^ n) * (1 / ‖y‖ ^ n)) := by
          rw [div_mul_div_comm, one_mul]
          ring
      _ ≤ (A + 1) * C * ((1 / k ^ N) * (p * q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (by positivity) (by positivity))
            (by positivity)
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (hbr.const_mul _) (ae_of_all _ hle)).trans_eq ?_
  rw [integral_const_mul]
  ring

variable [MeasurableSpace U] [BorelSpace U]
  (μ : Measure U) [IsFiniteMeasureOnCompacts μ]

/-- Exact matching on a plateau. The phase of the plane waves is `⟪y, w⟫ + Φ (w, u)`; the
stationary positions have norm at most `r`, and the aperture is one on a larger ball. -/
theorem rapidDecay_plateau_matching {Φ : V × U → ℝ} {G : V × U → ℂ} {a : V → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (ha : Continuous a) (hac : HasCompactSupport a) {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
    (hslope : ∀ z ∈ tsupport G, ∀ e : V, |fderiv ℝ Φ z (e, 0)| ≤ r * ‖e‖)
    (hone : ∀ y : V, ‖y‖ < R → a y = 1) :
    RapidDecay fun k => (∫ u, (∫ y, a y * planeSum Φ G k y u) ∂μ) -
      ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V * ∫ u, wave k (Φ (0, u)) * G (0, u) ∂μ := by
  intro N
  obtain ⟨D, hD⟩ := exists_matching_bound hΦ hG hc ha hac hr hR hslope hone N
  have hT : IsCompact (Prod.snd '' tsupport G) := hc.isCompact.image continuous_snd
  have hG0 (u : U) (hu : u ∉ Prod.snd '' tsupport G) (w : V) : G (w, u) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hu ⟨(w, u), h, rfl⟩
  have hM0 (k : ℝ) (u : U) (hu : u ∉ Prod.snd '' tsupport G) (y : V) :
      planeSum Φ G k y u = 0 := by
    simp [planeSum, hG0 u hu]
  refine ⟨D * μ.real (Prod.snd '' tsupport G), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  have hcont1 : Continuous fun u => ∫ y, a y * planeSum Φ G k y u := by
    have he : (fun u => ∫ y, a y * planeSum Φ G k y u) = fun u =>
        ∫ y in tsupport a, a y * planeSum Φ G k y u := by
      funext u
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [he]
    exact continuous_parametric_integral_of_continuous ((ha.comp continuous_snd).mul
      ((continuous_planeSum hΦ.continuous hG.continuous hc k).comp continuous_swap)) hac.isCompact
  have hcont2 : Continuous fun u => wave k (Φ (0, u)) * G (0, u) :=
    ((contDiff_wave k).continuous.comp (hΦ.continuous.comp (by fun_prop))).mul
      (hG.continuous.comp (by fun_prop))
  have hi1 : Integrable (fun u => ∫ y, a y * planeSum Φ G k y u) μ :=
    hcont1.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hT fun u hu => by simp [hM0 k u hu])
  have hi2 : Integrable (fun u => wave k (Φ (0, u)) * G (0, u)) μ :=
    hcont2.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hT fun u hu => by simp [hG0 u hu])
  rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul _),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Prod.snd '' tsupport G) fun u hu => by simp [hM0 k u hu, hG0 u hu]]
  refine (norm_setIntegral_le_of_norm_le_const hT.measure_lt_top fun u _ => hD u k hk).trans_eq ?_
  ring

end HearingTetrahedra.Wave.RowEvaluation
