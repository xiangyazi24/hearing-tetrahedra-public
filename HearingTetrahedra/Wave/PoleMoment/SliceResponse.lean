import HearingTetrahedra.Wave.PoleMoment.BaseMarks
import HearingTetrahedra.Wave.PoleMoment.ResponseBounds
import HearingTetrahedra.Wave.PoleMoment.SliceFlux

/-!
# The base integral for one value of the circle coordinate

The base integral of a plane wave is integrated over the transverse frequencies of a chart of
the directions, for one small value of the circle coordinate. Up to every power of the frequency
only the closed direction remains, and the law of the short time enters through its first
moment.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

variable {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} {ν : Dir → Point}
  {M : Point × Dir → ℝ} {χ : Plane × ℝ → Dir} {Ψ ζ : Plane × ℝ → ℝ}

/-- The kernel of the short gap in a direction where the phase is affine in the position. -/
theorem kernelResponse_chart (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {a : Plane → ℝ}
    (ha : Continuous a) {l : ℝ → ℝ} (hl : Continuous l) {C : Point → ℂ} (hC : Continuous C)
    (hCc : HasCompactSupport C)
    {f : ℝ → ℝ} (hf : Continuous f) {b : Point → ℂ} (hb : Continuous b)
    (hbc : HasCompactSupport b) {κ : ℝ → ℂ} (hκ : Continuous κ) (hκc : HasCompactSupport κ)
    (hc₀c : HasCompactSupport (frameAperture o p₀ a l)) (k : ℝ) (x : Plane × ℝ)
    (hphase : ∀ y t, dirPhase ν M (framePoint o p₀ (y, t)) (framePoint o p₀ (y, t)) (χ x) =
      ⟪y, x.1⟫ + t * ζ x + Ψ x) :
    kernelResponse (frameAperture o p₀ a l) C f p₀ (o 0) b ν M κ k (χ x) =
      ∫ s, κ s * (wave k s * (wave k (Ψ x) * cutAmplitude (fun y => (a y : ℂ))
        (fun t => (l t : ℂ)) C f (o 0) b ζ (fun x => ν (χ x)) s k x)) := by
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  have hfr : Continuous (frameCoord o p₀) := (contDiff_frameCoord o p₀).continuous
  have hc₀ : Continuous (frameAperture o p₀ a l) := (ha.comp (continuous_fst.comp hfr)).mul
    (hl.comp (continuous_snd.comp hfr))
  let G : Point × ℝ → ℂ := fun q => (frameAperture o p₀ a l q.1 : ℂ) * (κ q.2 *
    (wave k (dirPhase ν M q.1 q.1 (χ x) + q.2) *
      stepKernel C f (o 0) b q.2 k (frameCoord o p₀ q.1).2 (ν (χ x))))
  have hG : Continuous G := by
    have h1 : Continuous fun q : Point × ℝ => dirPhase ν M q.1 q.1 (χ x) :=
      continuous_dirPhase_comp hν hM continuous_fst continuous_fst continuous_const
    have h2 : Continuous fun q : Point × ℝ =>
        stepKernel C f (o 0) b q.2 k (frameCoord o p₀ q.1).2 (ν (χ x)) :=
      continuous_stepKernel_comp hC hCc hf (o 0) hb hbc k continuous_const continuous_snd
        (continuous_snd.comp (hfr.comp continuous_fst))
    exact (Complex.continuous_ofReal.comp (hc₀.comp continuous_fst)).mul
      ((hκ.comp continuous_snd).mul ((hw.comp (h1.add continuous_snd)).mul h2))
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.intro (hc₀c.isCompact.prod hκc.isCompact) fun q hq => ?_
    by_contra h0
    exact hq ⟨subset_tsupport _ fun h => h0 (by simp [G, h]),
      subset_tsupport κ fun h => h0 (by simp [G, h])⟩
  have hi : Integrable G ((volume : Measure Point).prod volume) :=
    hG.integrable_of_hasCompactSupport hGc
  have h1 : kernelResponse (frameAperture o p₀ a l) C f p₀ (o 0) b ν M κ k (χ x) =
      ∫ z, ∫ s, G (z, s) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [G, integral_const_mul]
    rfl
  rw [h1, integral_integral_swap (f := fun (z : Point) (s : ℝ) => G (z, s)) hi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  beta_reduce
  have h2 : HasCompactSupport fun z => G (z, s) := by
    refine HasCompactSupport.intro hc₀c.isCompact fun z hz => ?_
    simp [G, image_eq_zero_of_notMem_tsupport hz]
  rw [integral_framePoint o p₀ (F := fun z => G (z, s)) (hG.comp (by fun_prop)) h2, cutAmplitude,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [G, frameAperture, frameCoord_framePoint, hphase y t, wave_add, stepKernel]
  push_cast
  ring

/-- The kernel of the short gap is continuous in the direction. -/
theorem continuous_kernelResponse {c₀ : Point → ℝ} (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {C : Point → ℂ}
    (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f) (p₀ p : Point)
    {b : Point → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b) {κ : ℝ → ℂ}
    (hκ : Continuous κ) (hκc : HasCompactSupport κ) (k : ℝ) :
    Continuous (kernelResponse c₀ C f p₀ p b ν M κ k) := by
  have he : kernelResponse c₀ C f p₀ p b ν M κ k = fun d => ∫ z in tsupport c₀, (c₀ z : ℂ) *
      ∫ s, κ s * (wave k (dirPhase ν M z z d + s) * stepKernel C f p b s k ⟪z - p₀, p⟫ (ν d)) := by
    funext d
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul]
  rw [he]
  refine continuous_parametric_integral_of_continuous (f := fun (d : Dir) (z : Point) =>
    (c₀ z : ℂ) * ∫ s, κ s * (wave k (dirPhase ν M z z d + s) *
      stepKernel C f p b s k ⟪z - p₀, p⟫ (ν d))) ?_ hc₀c.isCompact
  have h1 := (continuous_timeKernel hν hM hC hCc hf p₀ p hb hbc hκ hκc k).comp
    (continuous_swap : Continuous (Prod.swap : Dir × Point → Point × Dir))
  exact (Complex.continuous_ofReal.comp (hc₀.comp continuous_snd)).mul h1

/-- The amplitude of the first mark is continuous in the time and in the direction. -/
theorem continuous_cutAmplitude {a : Plane → ℂ} {l' : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (hl : Continuous l') (hlc : HasCompactSupport l') {C : Point → ℂ}
    (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f) (p : Point)
    {b : Point → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b) (hζ : Continuous ζ)
    {n : Plane × ℝ → Point} (hn : Continuous n) (k : ℝ) :
    Continuous fun z : ℝ × (Plane × ℝ) => cutAmplitude a l' C f p b ζ n z.1 k z.2 := by
  have h3 : (fun z : ℝ × (Plane × ℝ) => cutAmplitude a l' C f p b ζ n z.1 k z.2) = fun z =>
      apertureTransform a k z.2.1 * innerAmplitude l' C f p b ζ n z.1 k z.2 :=
    funext fun z => cutAmplitude_eq hl hlc hC hCc hf p hb hbc _ ζ _ z.1 k z.2
  rw [h3]
  exact ((continuous_apertureTransform ha.continuous hac k).comp
    (continuous_fst.comp continuous_snd)).mul
      (continuous_innerAmplitude_joint hl hlc hC hCc hf p hb hbc hζ hn k)

/-- The integral over the short time is taken after the integral over a compact slice. -/
theorem integral_time_slice {E : ℝ → Plane → ℂ} (hE : Continuous fun z : ℝ × Plane => E z.1 z.2)
    {S : Set Plane} (hS : IsCompact S) (hE0 : ∀ s, ∀ w ∉ S, E s w = 0) {κ : ℝ → ℂ}
    (hκ : Continuous κ) (hκc : HasCompactSupport κ) (k : ℝ) :
    (Continuous fun s => ∫ w, E s w) ∧
      ∫ w, ∫ s, κ s * (wave k s * E s w) = ∫ s, κ s * (wave k s * ∫ w, E s w) := by
  constructor
  · have h3 : (fun s => ∫ w, E s w) = fun s => ∫ w in S, E s w := by
      funext s
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => hE0 s w hw).symm
    rw [h3]
    exact continuous_parametric_integral_of_continuous hE hS
  · let F : Plane × ℝ → ℂ := fun z => κ z.2 * (wave k z.2 * E z.2 z.1)
    have hF : Continuous F := (hκ.comp continuous_snd).mul
      (((contDiff_wave k).continuous.comp continuous_snd).mul (hE.comp continuous_swap))
    have hFc : HasCompactSupport F := by
      refine HasCompactSupport.intro (hS.prod hκc.isCompact) fun z hz => ?_
      by_cases h5 : z.1 ∈ S
      · have h6 : z.2 ∉ tsupport κ := fun h6 => hz ⟨h5, h6⟩
        simp [F, image_eq_zero_of_notMem_tsupport h6]
      · simp [F, hE0 _ z.1 h5]
    have h5 := integral_integral_swap (μ := (volume : Measure Plane)) (ν := (volume : Measure ℝ))
      (f := fun (w : Plane) (s : ℝ) => F (w, s)) (hF.integrable_of_hasCompactSupport hFc)
    simpa only [F, integral_const_mul] using h5

/-- Two functions of the direction that are close where the density does not vanish have close
integrals over a compact slice. -/
theorem norm_slice_sub_le {H : Plane × ℝ → ℂ} (hH : Continuous H) {S : Set Plane}
    (hS : IsCompact S) (hSz : ∀ w ∉ S, ∀ u, H (w, u) = 0) {B : ℝ} (hB : ∀ x, ‖H x‖ ≤ B)
    (hχ : Continuous χ) {P K : Dir → ℂ} (hP : Continuous P) (hK : Continuous K) {q : ℂ} {E u : ℝ}
    (hE : 0 ≤ E) (h : ∀ w, H (w, u) ≠ 0 → ‖P (χ (w, u)) - q * K (χ (w, u))‖ ≤ E) :
    ‖(∫ w, H (w, u) * P (χ (w, u))) - ∫ w, q * (H (w, u) * K (χ (w, u)))‖ ≤
      B * E * volume.real S := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hj : Continuous fun w : Plane => (w, u) := by fun_prop
  have hHu : HasCompactSupport fun w => H (w, u) :=
    HasCompactSupport.intro hS fun w hw => hSz w hw u
  have hPi : Integrable fun w => H (w, u) * P (χ (w, u)) := ((hH.comp hj).mul
    (hP.comp (hχ.comp hj))).integrable_of_hasCompactSupport hHu.mul_right
  have hKi : Integrable fun w => q * (H (w, u) * K (χ (w, u))) := (((hH.comp hj).mul
    (hK.comp (hχ.comp hj))).integrable_of_hasCompactSupport hHu.mul_right).const_mul q
  rw [← integral_sub hPi hKi, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    fun w hw => by simp [hSz w hw u]]
  refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun w _ => ?_
  by_cases h0 : H (w, u) = 0
  · simp only [h0, zero_mul, mul_zero, sub_zero, norm_zero]
    positivity
  have h3 : H (w, u) * P (χ (w, u)) - q * (H (w, u) * K (χ (w, u))) =
      H (w, u) * (P (χ (w, u)) - q * K (χ (w, u))) := by ring
  rw [h3, norm_mul]
  exact mul_le_mul (hB _) (h w h0) (norm_nonneg _) hB0

/-- The density of the flux of the marks over a slice of the chart, at the short time `s`. -/
def sliceTerm (o : OrthonormalBasis (Fin 3) ℝ Point) (a : Plane → ℝ) (l : ℝ → ℝ) (C b : Point → ℝ)
    (f : ℝ → ℝ) (ν : Dir → Point) (χ : Plane × ℝ → Dir) (Ψ ζ : Plane × ℝ → ℝ) (H : Plane × ℝ → ℂ)
    (k u s : ℝ) (w : Plane) : ℂ :=
  wave k (Ψ (w, u)) * H (w, u) * cutAmplitude (fun y => (a y : ℂ)) (fun t => (l t : ℂ))
    (fun r => (C r : ℂ)) f (o 0) (fun w => (b w : ℂ)) ζ (fun x => ν (χ x)) s k (w, u)

/-- The density of the flux is continuous in the time and in the transverse frequency. -/
theorem continuous_sliceTerm (hν : ContDiff ℝ ∞ ν) (hχ : ContDiff ℝ ∞ χ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hζ : ContDiff ℝ ∞ ζ) {c : Point → ℂ} {σ : ℝ} {a : Plane → ℝ} {l : ℝ → ℝ} {C b : Point → ℝ}
    (hm : BaseMarks c p₀ σ a l C b) {f : ℝ → ℝ} (hf : Continuous f) {H : Plane × ℝ → ℂ}
    (hH : Continuous H) (k u : ℝ) :
    Continuous fun z : ℝ × Plane => sliceTerm o a l C b f ν χ Ψ ζ H k u z.1 z.2 := by
  obtain ⟨ha', hac', _⟩ := complex_cutoff hm.plane_smooth hm.plane_support
  obtain ⟨hl', hlc', _⟩ := complex_cutoff hm.line_smooth hm.line_support
  obtain ⟨hC', hCc', _⟩ := complex_cutoff hm.shift_smooth hm.shift_support
  obtain ⟨hb', hbc', _⟩ := complex_cutoff hm.freq_smooth hm.freq_support
  have hj : Continuous fun z : ℝ × Plane => (z.2, u) := by fun_prop
  have h1 := (continuous_cutAmplitude ha' hac' hl'.continuous hlc' hC'.continuous hCc' hf
    (o 0) hb'.continuous hbc' hζ.continuous (hν.continuous.comp hχ.continuous) k).comp
      (continuous_fst.prodMk hj)
  exact (((contDiff_wave k).continuous.comp (hΨ.continuous.comp hj)).mul (hH.comp hj)).mul h1

/-- The kernel of the short gap integrated over a slice of the chart: the integral over the time
is taken last. -/
theorem integral_slice_kernel (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) (hχ : ContDiff ℝ ∞ χ)
    (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ) {c : Point → ℂ} {σ : ℝ} {a : Plane → ℝ}
    {l : ℝ → ℝ} {C b : Point → ℝ} (hm : BaseMarks c p₀ σ a l C b) {f : ℝ → ℝ} (hf : Continuous f)
    {H : Plane × ℝ → ℂ} (hH : Continuous H) {S : Set Plane} (hS : IsCompact S)
    (hSz : ∀ w ∉ S, ∀ u, H (w, u) = 0)
    (hx : ∀ x, H x ≠ 0 → ∀ y t, dirPhase ν M (framePoint o p₀ (y, t))
      (framePoint o p₀ (y, t)) (χ x) = ⟪y, x.1⟫ + t * ζ x + Ψ x)
    {κ : ℝ → ℂ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) (k u : ℝ) :
    (Continuous fun s => ∫ w, sliceTerm o a l C b f ν χ Ψ ζ H k u s w) ∧
    ∫ w, H (w, u) * kernelResponse (frameAperture o p₀ a l) (fun r => (C r : ℂ)) f p₀ (o 0)
        (fun w => (b w : ℂ)) ν M κ k (χ (w, u)) =
      ∫ s, κ s * (wave k s * ∫ w, sliceTerm o a l C b f ν χ Ψ ζ H k u s w) := by
  obtain ⟨hC', hCc', _⟩ := complex_cutoff hm.shift_smooth hm.shift_support
  obtain ⟨hb', hbc', _⟩ := complex_cutoff hm.freq_smooth hm.freq_support
  obtain ⟨h1, h2⟩ := integral_time_slice
    (continuous_sliceTerm (o := o) hν hχ hΨ hζ hm hf hH k u) hS
      (fun s w hw => by simp [sliceTerm, hSz w hw u]) hκ hκc k
  refine ⟨h1, ?_⟩
  rw [← h2]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce
  by_cases h0 : H (w, u) = 0
  · simp [sliceTerm, h0]
  rw [kernelResponse_chart (Ψ := Ψ) (ζ := ζ) hν hM hm.plane_smooth.continuous
    hm.line_smooth.continuous hC'.continuous hCc' hf hb'.continuous hbc' hκ hκc (hm.first o).2.1 k
    (w, u) (hx _ h0), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [sliceTerm]
  ring

/-- **The base integral for one small value of the circle coordinate.** -/
theorem exists_slice_response (e : Point ≃ᵃⁱ[ℝ] Point) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    (hχ : ContDiff ℝ ∞ χ) (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ)
    (hΨ0 : ∀ e : Plane, fderiv ℝ Ψ 0 (e, 0) = 0) (hζ0 : ∀ e : Plane, fderiv ℝ ζ 0 (e, 0) = 0)
    {ε : ℝ} (hε : 0 < ε) (hν1 : ∀ x, ‖x‖ < ε → ‖ν (χ x)‖ = 1) (hζ1 : ∀ u, |u| < ε → ζ (0, u) = 0)
    {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c) {σ : ℝ} {a : Plane → ℝ}
    {l : ℝ → ℝ} {C b : Point → ℝ} (hm : BaseMarks c p₀ σ a l C b) {r₁ : ℝ} (hr₁ : r₁ < σ / 32)
    {f : ℝ → ℝ} (hf : StepFunction r₁ f) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∀ H : Plane × ℝ → ℂ, ContDiff ℝ ∞ H → HasCompactSupport H →
      (∀ x, H x ≠ 0 → ‖ν (χ x)‖ = 1 ∧ ∀ y t, dirPhase ν M (framePoint o p₀ (y, t))
        (framePoint o p₀ (y, t)) (χ x) = ⟪y, x.1⟫ + t * ζ x + Ψ x) →
      ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ κ : ℝ → ℂ, Continuous κ → tsupport κ ⊆ Icc (-η) η →
        ∀ k : ℝ, 1 ≤ k → ∀ u : ℝ, |u| ≤ δ →
          ‖(∫ w, H (w, u) * planeResponse e (frameAperture o p₀ a l) c f p₀ (o 0) ν M κ k
              (χ (w, u))) - ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * ((∫ s : ℝ, (s : ℂ) * κ s) *
                (wave k (Ψ (0, u)) * (H (0, u) * ((⟪ν (χ (0, u)), o 0⟫ : ℝ) : ℂ))))‖ ≤
                  D / k ^ N * ∫ s, ‖κ s‖ := by
  have hσ := hm.pos
  obtain ⟨hc₀, hc₀c, _, _⟩ := hm.first o
  obtain ⟨ha', hac', _⟩ := complex_cutoff hm.plane_smooth hm.plane_support
  obtain ⟨hl', hlc', _⟩ := complex_cutoff hm.line_smooth hm.line_support
  obtain ⟨hC', hCc', hCs'⟩ := complex_cutoff hm.shift_smooth hm.shift_support
  obtain ⟨hb', hbc', _⟩ := complex_cutoff hm.freq_smooth hm.freq_support
  obtain ⟨δ, hδ, η₁, hη₁, hflux⟩ := exists_slice_flux hΨ hζ (hν.comp hχ) hΨ0 hζ0 hε hν1 hζ1
    (R := σ / 16) (by positivity) hl' hlc' hC' hCc' (ρ₀ := σ / 64) (by positivity)
    (fun r hr => by rw [hm.shift_one r hr.le, Complex.ofReal_one]) hf.smooth (r₁ := r₁)
    (ρ := σ / 32) hf.zero hf.one (fun z hz => by
      rw [hm.line_one z (by rw [Real.norm_eq_abs]; linarith), Complex.ofReal_one])
    (o.norm_eq_one 0) hCs'
  obtain ⟨η₂, hη₂, hker⟩ := exists_response_kernel e hc₀.continuous hc₀c hc hcc hf.smooth p₀ (o 0)
    (ρ := σ / 64) (by positivity) (hm.second_one o) hC'.continuous hCc'
    (fun r hr => by rw [hm.shift_one r hr.le, Complex.ofReal_one]) hν hM
  refine ⟨δ, hδ, min η₁ η₂, lt_min hη₁ hη₂, fun H hH hHc hx N => ?_⟩
  obtain ⟨D₁, hD₁, h₁⟩ := hflux (fun w => (b w : ℂ)) hb' hm.freq_ball hm.freq_eventually H hH hHc
    (fun y => (a y : ℂ)) ha' hac' (fun y hy => by
      rw [hm.plane_one y hy.le, Complex.ofReal_one]) (N + 3)
  obtain ⟨D₂, hD₂, h₂⟩ := hker (fun w => (b w : ℂ)) hb' hm.freq_ball (1 / 16) (by norm_num)
    (fun w hw => by rw [hm.freq_one w hw.le, Complex.ofReal_one]) hm.freq_bound N
  obtain ⟨B, hB⟩ := hH.continuous.bounded_above_of_compact_support hHc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let S : Set Plane := Prod.fst '' tsupport H
  have hS : IsCompact S := hHc.isCompact.image continuous_fst
  have hSz (w : Plane) (hw : w ∉ S) (u : ℝ) : H (w, u) = 0 := by
    by_contra h
    exact hw ⟨(w, u), subset_tsupport H h, rfl⟩
  refine ⟨B * D₂ * volume.real S + D₁, by positivity, fun κ hκ hκs k hk u hu => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  have hκ₁ : tsupport κ ⊆ Icc (-η₁) η₁ :=
    hκs.trans (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hκ₂ : tsupport κ ⊆ Icc (-η₂) η₂ :=
    hκs.trans (Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  let m := ∫ s, ‖κ s‖
  have hm0 : 0 ≤ m := integral_nonneg fun s => norm_nonneg _
  have e₁ := norm_slice_sub_le (q := ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3) (u := u)
    (E := D₂ / k ^ N * m) hH.continuous hS hSz hB hχ.continuous
    (continuous_planeResponse e hc₀.continuous hc₀c hc hcc hf.smooth p₀ (o 0) hν hM hκ hκc hk)
    (continuous_kernelResponse hc₀.continuous hc₀c hν hM hC'.continuous hCc' hf.smooth.continuous
      p₀ (o 0) hb'.continuous hbc' hκ hκc k) (by positivity)
    fun w h0 => h₂ κ hκ hκ₂ k hk _ (hx _ h0).1
  obtain ⟨hEi, h4⟩ := integral_slice_kernel (o := o) hν hM hχ hΨ hζ hm hf.smooth.continuous
    hH.continuous hS hSz (fun x h0 => (hx x h0).2) hκ hκc k u
  have e₂ := moment_bound hEi hk0 (N := N) (G := wave k (Ψ (0, u)) *
    (H (0, u) * ((⟪ν (χ (0, u)), o 0⟫ : ℝ) : ℂ))) (fun s hs => by
      have h6 := h₁ s hs k hk u hu
      simpa only [finrank_euclideanSpace_fin, Nat.reduceAdd, mul_assoc, sliceTerm, comp_def]
        using h6) hκ hκ₁
  rw [integral_const_mul, h4] at e₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add e₁ e₂).trans_eq ?_)
  simp only [m]
  ring

end HearingTetrahedra.Wave.PoleMoment
