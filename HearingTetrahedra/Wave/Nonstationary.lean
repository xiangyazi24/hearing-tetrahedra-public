import HearingTetrahedra.Wave.Nonstationary.Directional
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniform nonstationary-phase decay

Iteration of the directional integration-by-parts identity gives every inverse power of the
frequency, uniformly for `1 ≤ k`.  The phase gradient is then localized by a smooth partition of
unity: on each piece a single directional derivative is nonzero.  This estimate is used for the
free arcs.
-/

noncomputable section

namespace HearingTetrahedra.Wave

open Set Function Filter MeasureTheory
open scoped BigOperators Topology ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For every order there is a constant, depending on the amplitude and its
support, bounding the directional oscillatory integral by that inverse power
of the frequency. -/
theorem exists_oscillatory_decay_direction {φ : E → ℝ} (v : E)
    (hφ : ContDiff ℝ ∞ φ) (a : E → ℝ)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hn : ∀ x ∈ tsupport a, phaseDirection φ v x ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k → ‖oscillatory a φ k‖ ≤ C / k ^ N := by
  induction N generalizing a with
  | zero =>
      refine ⟨2 * ∫ x, ‖a x‖, by positivity, ?_⟩
      intro k hk
      simpa using norm_oscillatory_le k ha hac hφ
  | succ N ih =>
      have hq : ContDiff ℝ ∞ (phaseDirection φ v) :=
        (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      let b := amplitudeTransport (phaseDirection φ v) a v
      have hb : ContDiff ℝ ∞ b := contDiff_amplitudeTransport v ha hq hn
      have hbc : HasCompactSupport b := hasCompactSupport_amplitudeTransport v
        (hasCompactSupport_div_of hac)
      have hbn : ∀ x ∈ tsupport b, phaseDirection φ v x ≠ 0 :=
        phaseDirection_ne_zero_of_transport v hn
      obtain ⟨C, hC, hbound⟩ := ih b hb hbc hbn
      refine ⟨C, hC, ?_⟩
      intro k hk
      have hk0 : k ≠ 0 := ne_of_gt (zero_lt_one.trans_le hk)
      have hid := oscillatory_eq_transport v hk0 ha hac hn hφ
      have hkpos : 0 < k := zero_lt_one.trans_le hk
      calc
        ‖oscillatory a φ k‖ = (1 / k) * ‖oscillatory b φ k‖ := by
          rw [hid]
          change ‖-(Complex.I / (k : ℂ)) * oscillatory b φ k‖ = _
          rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
            Real.norm_of_nonneg hkpos.le]
        _ ≤ (1 / k) * (C / k ^ N) :=
          mul_le_mul_of_nonneg_left (hbound k hk) (by positivity)
        _ = C / k ^ (N + 1) := by
          field_simp [hk0, pow_succ]
          ring

/-- The Riesz representative of the Fréchet derivative of the phase. -/
def phaseGradient (φ : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The phase derivative in the gradient direction is the squared norm of the
covector. -/
theorem phaseDirection_gradient (φ : E → ℝ) (x : E) :
    phaseDirection φ (phaseGradient φ x) x = fderiv ℝ φ x (phaseGradient φ x) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- The phase gradient vanishes exactly where the derivative is nonstationary. -/
theorem phaseDirection_gradient_ne_zero {φ : E → ℝ} {x : E}
    (hx : fderiv ℝ φ x ≠ 0) : phaseDirection φ (phaseGradient φ x) x ≠ 0 := by
  have hv : phaseGradient φ x ≠ 0 := by
    intro h
    apply hx
    apply (InnerProductSpace.toDual ℝ E).symm.injective
    simpa [phaseGradient] using h
  rw [phaseDirection_gradient, ← InnerProductSpace.toDual_symm_apply]
  exact inner_self_ne_zero.mpr hv

/-- The open set where the phase derivative in the gradient direction at `i`
is nonzero. -/
def gradientOpen (φ : E → ℝ) (i : E) : Set E :=
  {x | phaseDirection φ (phaseGradient φ i) x ≠ 0}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every gradient-open set is open. -/
theorem isOpen_gradientOpen {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : E) :
    IsOpen (gradientOpen φ i) := by
  exact isOpen_ne_fun ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) continuous_const

/-- A finite sum of amplitudes gives the corresponding finite sum of real
oscillatory integrals. -/
theorem oscillatory_sum {ι : Type*} {T : Finset ι} {a : ι → E → ℝ} {φ : E → ℝ} (k : ℝ)
    (hc : ∀ i ∈ T, Integrable (fun x => a i x * Real.cos (k * φ x)))
    (hs : ∀ i ∈ T, Integrable (fun x => a i x * Real.sin (k * φ x))) :
    oscillatory (fun x => ∑ i ∈ T, a i x) φ k = ∑ i ∈ T, oscillatory (a i) φ k := by
  simp only [oscillatory, Finset.sum_mul, integral_finsetSum _ hc, integral_finsetSum _ hs,
    Finset.sum_add_distrib]
  push_cast
  rw [Finset.mul_sum]

/-- On a compact set with nowhere-zero phase gradient, the real oscillatory
integral decays faster than every inverse power, uniformly for `1 ≤ k`. -/
theorem exists_oscillatory_decay_of_gradient_ne_zero {φ a : E → ℝ} {K : Set E}
    (hK : IsCompact K) (haK : tsupport a ⊆ K)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (hφ : ContDiff ℝ ∞ φ)
    (hgrad : ∀ x ∈ K, fderiv ℝ φ x ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k → ‖oscillatory a φ k‖ ≤ C / k ^ N := by
  let ρspec := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, E)) hK.isClosed (gradientOpen φ) (isOpen_gradientOpen hφ)
    (fun x hx => Set.mem_iUnion.mpr ⟨x, phaseDirection_gradient_ne_zero (hgrad x hx)⟩)
  obtain ⟨ρ, hρ⟩ := ρspec
  have hterm (i : E) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℝ, 1 ≤ k → ‖oscillatory (fun x => ρ i x * a x) φ k‖ ≤ C / k ^ N := by
    have hai : ContDiff ℝ ∞ (fun x => ρ i x * a x) := (ρ i).contMDiff.contDiff.mul ha
    have haic : HasCompactSupport (fun x => ρ i x * a x) := hac.mul_left
    have hni : ∀ x ∈ tsupport (fun x => ρ i x * a x),
        phaseDirection φ (phaseGradient φ i) x ≠ 0 := by
      intro x hx
      exact hρ i (tsupport_mul_subset_left hx)
    exact exists_oscillatory_decay_direction (phaseGradient φ i) hφ
      (fun x => ρ i x * a x) hai haic hni N
  choose C hC hbound using hterm
  let S : Set E := {i | (support (ρ i) ∩ K).Nonempty}
  have hS : S.Finite := ρ.locallyFinite.finite_nonempty_inter_compact hK
  let T : Finset E := hS.toFinset
  have hsplit (x : E) : a x = ∑ i ∈ T, ρ i x * a x := by
    by_cases hx : x ∈ K
    · have hsub : ρ.finsupport x ⊆ T := by
        intro i hi
        rw [SmoothPartitionOfUnity.mem_finsupport] at hi
        exact hS.mem_toFinset.mpr ⟨x, hi, hx⟩
      have hsum := ρ.sum_finsupport' x hx hsub
      rw [← Finset.sum_mul, hsum, one_mul]
    · have ha0 : a x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (haK h))
      simp [ha0]
  have hosc (k : ℝ) : oscillatory a φ k = ∑ i ∈ T, oscillatory (fun x => ρ i x * a x) φ k := by
    have hc (i : E) : Integrable (fun x => (ρ i x * a x) * Real.cos (k * φ x)) :=
      (((ρ i).contMDiff.contDiff.mul ha).mul (Real.contDiff_cos.comp (contDiff_const.mul hφ))).continuous
        |>.integrable_of_hasCompactSupport (hac.mul_left.mul_right)
    have hs (i : E) : Integrable (fun x => (ρ i x * a x) * Real.sin (k * φ x)) :=
      (((ρ i).contMDiff.contDiff.mul ha).mul (Real.contDiff_sin.comp (contDiff_const.mul hφ))).continuous
        |>.integrable_of_hasCompactSupport (hac.mul_left.mul_right)
    have he := oscillatory_sum k (T := T) (a := fun i x => ρ i x * a x)
      (fun i _ => hc i) (fun i _ => hs i)
    rw [← he]
    congr 1
    funext x
    exact hsplit x
  refine ⟨∑ i ∈ T, C i, Finset.sum_nonneg fun i hi => hC i, ?_⟩
  intro k hk
  calc
    ‖oscillatory a φ k‖ = ‖∑ i ∈ T, oscillatory (fun x => ρ i x * a x) φ k‖ := by rw [hosc k]
    _ ≤ ∑ i ∈ T, ‖oscillatory (fun x => ρ i x * a x) φ k‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ T, C i / k ^ N := Finset.sum_le_sum fun i hi => hbound i k hk
    _ = (∑ i ∈ T, C i) / k ^ N := by rw [Finset.sum_div]

/-- The oscillatory integral with a complex-valued amplitude, decomposed into
real and imaginary parts. -/
def complexOscillatory (a : E → ℂ) (φ : E → ℝ) (k : ℝ) : ℂ :=
  oscillatory (fun x => (a x).re) φ k + Complex.I * oscillatory (fun x => (a x).im) φ k

/-- The complex oscillatory integral also has every inverse-power decay on a
compact set where the phase gradient does not vanish. -/
theorem exists_complexOscillatory_decay_of_gradient_ne_zero {φ : E → ℝ} {a : E → ℂ} {K : Set E}
    (hK : IsCompact K) (haK : tsupport a ⊆ K)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (hφ : ContDiff ℝ ∞ φ)
    (hgrad : ∀ x ∈ K, fderiv ℝ φ x ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k → ‖complexOscillatory a φ k‖ ≤ C / k ^ N := by
  have hreK : tsupport (fun x => (a x).re) ⊆ K :=
    (tsupport_comp_subset (g := Complex.reCLM) rfl a).trans haK
  have himK : tsupport (fun x => (a x).im) ⊆ K :=
    (tsupport_comp_subset (g := Complex.imCLM) rfl a).trans haK
  obtain ⟨Cr, hCr, hre⟩ := exists_oscillatory_decay_of_gradient_ne_zero hK hreK
    (Complex.reCLM.contDiff.comp ha) (hac.comp_left rfl) hφ hgrad N
  obtain ⟨Ci, hCi, him⟩ := exists_oscillatory_decay_of_gradient_ne_zero hK himK
    (Complex.imCLM.contDiff.comp ha) (hac.comp_left rfl) hφ hgrad N
  refine ⟨Cr + Ci, add_nonneg hCr hCi, ?_⟩
  intro k hk
  calc
    ‖complexOscillatory a φ k‖ ≤ ‖oscillatory (fun x => (a x).re) φ k‖ +
        ‖Complex.I * oscillatory (fun x => (a x).im) φ k‖ := norm_add_le _ _
    _ = ‖oscillatory (fun x => (a x).re) φ k‖ + ‖oscillatory (fun x => (a x).im) φ k‖ := by simp
    _ ≤ Cr / k ^ N + Ci / k ^ N := add_le_add (hre k hk) (him k hk)
    _ = (Cr + Ci) / k ^ N := by rw [add_div]

/-- The real/imaginary decomposition is exactly the Bochner integral of the
complex exponential phase. -/
theorem complexOscillatory_eq_integral {a : E → ℂ} (φ : E → ℝ) (k : ℝ)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (hφ : ContDiff ℝ ∞ φ) :
    complexOscillatory a φ k = ∫ x, a x * Complex.exp (Complex.I * (k : ℂ) * (φ x : ℂ)) := by
  let A : E → ℝ := fun x => (a x).re * Real.cos (k * φ x) - (a x).im * Real.sin (k * φ x)
  let B : E → ℝ := fun x => (a x).re * Real.sin (k * φ x) + (a x).im * Real.cos (k * φ x)
  have hAr : ContDiff ℝ ∞ (fun x => (a x).re) := Complex.reCLM.contDiff.comp ha
  have hAi : ContDiff ℝ ∞ (fun x => (a x).im) := Complex.imCLM.contDiff.comp ha
  have hc : ContDiff ℝ ∞ (fun x => Real.cos (k * φ x)) := Real.contDiff_cos.comp (contDiff_const.mul hφ)
  have hs : ContDiff ℝ ∞ (fun x => Real.sin (k * φ x)) := Real.contDiff_sin.comp (contDiff_const.mul hφ)
  have hrec : HasCompactSupport (fun x => (a x).re) := hac.comp_left (g := Complex.reCLM) rfl
  have himc : HasCompactSupport (fun x => (a x).im) := hac.comp_left (g := Complex.imCLM) rfl
  have hcr : Integrable (fun x => (a x).re * Real.cos (k * φ x)) :=
    (hAr.mul hc).continuous.integrable_of_hasCompactSupport hrec.mul_right
  have hsi : Integrable (fun x => (a x).im * Real.sin (k * φ x)) :=
    (hAi.mul hs).continuous.integrable_of_hasCompactSupport himc.mul_right
  have hsr : Integrable (fun x => (a x).re * Real.sin (k * φ x)) :=
    (hAr.mul hs).continuous.integrable_of_hasCompactSupport hrec.mul_right
  have hci : Integrable (fun x => (a x).im * Real.cos (k * φ x)) :=
    (hAi.mul hc).continuous.integrable_of_hasCompactSupport himc.mul_right
  have hA : Integrable A := by
    exact ((hAr.mul hc).sub (hAi.mul hs)).continuous.integrable_of_hasCompactSupport
      (hrec.mul_right.sub himc.mul_right)
  have hB : Integrable B := by
    exact ((hAr.mul hs).add (hAi.mul hc)).continuous.integrable_of_hasCompactSupport
      (hrec.mul_right.add himc.mul_right)
  have hpoint (x : E) : a x * Complex.exp (Complex.I * (k : ℂ) * (φ x : ℂ)) =
      (A x : ℂ) + Complex.I * (B x : ℂ) := by
    rw [show Complex.I * (k : ℂ) * (φ x : ℂ) = ((k * φ x : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    rw [Complex.exp_mul_I]
    apply Complex.ext <;> simp [A, B] <;> ring
  calc
    complexOscillatory a φ k = ((∫ x, A x : ℝ) : ℂ) + Complex.I * ((∫ x, B x : ℝ) : ℂ) := by
      simp only [complexOscillatory, oscillatory, A, B]
      rw [integral_sub hcr hsi, integral_add hsr hci]
      push_cast
      ring_nf
      simp [Complex.I_sq, sub_eq_add_neg]
    _ = (∫ x, (A x : ℂ)) + Complex.I * (∫ x, (B x : ℂ)) := by
      rw [← integral_complex_ofReal (f := A) (μ := volume),
        ← integral_complex_ofReal (f := B) (μ := volume)]
    _ = (∫ x, (A x : ℂ) + Complex.I * (B x : ℂ)) := by
      rw [← integral_const_mul]
      exact (integral_add hA.ofReal (hB.ofReal.const_mul Complex.I)).symm
    _ = ∫ x, a x * Complex.exp (Complex.I * (k : ℂ) * (φ x : ℂ)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (hpoint x).symm

end HearingTetrahedra.Wave
