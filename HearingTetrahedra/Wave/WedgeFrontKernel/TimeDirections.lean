import HearingTetrahedra.Wave.WedgeFrontKernel.DirectionDecay

/-!
# The circular paths as integrals over directions

The integral over the circular paths near the straight one is an integral over broken lines and
directions, with a cutoff in the time variable and a smooth cutoff in the angles that is one
where the time cutoff does not vanish.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The iterated form of an integral over directions. -/
theorem integral_direction {D : Direction → ℂ} (hD : Continuous D) (hc : HasCompactSupport D) :
    ∫ q, D q = ∫ v : ℝ, ∫ θ : ℝ, ∫ α : ℝ, D (v, θ, α) := by
  have h1 : ∫ q, D q = ∫ v : ℝ, ∫ w : ℝ × ℝ, D (v, w) :=
    integral_prod D (hD.integrable_of_hasCompactSupport hc)
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have h2 : Continuous fun w : ℝ × ℝ => D (v, w) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have h3 : HasCompactSupport fun w : ℝ × ℝ => D (v, w) := hasCompactSupport_slice hc v
  exact integral_prod (fun w : ℝ × ℝ => D (v, w)) (h2.integrable_of_hasCompactSupport h3)

/-- An integral over the line of a function that vanishes off an interval. -/
theorem integral_eq_interval {h : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ x, x ∉ Ioc a b → h x = 0) : ∫ x, h x = ∫ x in a..b, h x := by
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_eq_integral_of_forall_compl_eq_zero h0]

/-- The conditions on a parameter near `p₀` for the passage to directions. -/
def TimeRegular (κ : Direction → ℝ) (χ ρ : ℝ → ℝ) (p : FrontParam) : Prop :=
  (∀ q ∈ directionBox, directionPhase p q ∈ tsupport ρ → κ q = 1) ∧
    ∀ v ∈ tsupport χ, 0 < lengthSquare p (Real.cos v)

/-- The second derivative of the time test vanishes off the support of the cutoff. -/
theorem deriv_deriv_timeTest_eq_zero {ρ : ℝ → ℝ} (K : ℝ) {t : ℝ} (ht : t ∉ tsupport ρ) :
    deriv (deriv (timeTest ρ K)) t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => ht
    (tsupport_timeTest_subset ρ K (tsupport_deriv_subset (tsupport_deriv_subset h)))

/-- For one angle of the broken line, the integral over directions is the free kernel. -/
theorem integral_directions_eq {κ : Direction → ℝ} {χ ρ : ℝ → ℝ}
    {p : FrontParam} (hreg : TimeRegular κ χ ρ p) (hρ : ContDiff ℝ ∞ ρ)
    (h0 : tsupport ρ ⊆ Ioi 0) (hχ : tsupport χ ⊆ Icc (-1) 1)
    (hκ : ∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1) {v : ℝ} (hv : v ∈ tsupport χ)
    (K : ℝ) :
    ∫ θ : ℝ, ∫ α : ℝ, (κ (v, θ, α) : ℂ) * ((Real.cos θ : ℂ) *
      deriv (deriv (timeTest ρ K)) (directionPhase p (v, θ, α))) =
        -(4 * Real.pi ^ 2) *
          rayKernel (timeTest ρ K) (Real.sqrt (lengthSquare p (Real.cos v))) := by
  have hπ := Real.pi_gt_three
  have hφs : tsupport (timeTest ρ K) ⊆ Ioi 0 := (tsupport_timeTest_subset ρ K).trans h0
  rw [← rayKernel_sphere (contDiff_timeTest hρ K) hφs p (hreg.2 v hv)]
  have hz (θ α : ℝ) (h : ¬(|θ| < Real.pi / 2 ∧ |α| < 1)) : κ (v, θ, α) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hq => h (hκ _ hq)
  rw [integral_eq_interval (a := -(Real.pi / 2)) (b := Real.pi / 2) (by linarith) fun θ hθ => ?_]
  · refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by linarith)] at hθ
    rw [integral_eq_interval (a := -Real.pi) (b := Real.pi) (by linarith) fun α hα => ?_]
    · refine intervalIntegral.integral_congr fun α hα => ?_
      rw [uIcc_of_le (by linarith)] at hα
      by_cases hs : directionPhase p (v, θ, α) ∈ tsupport ρ
      · rw [hreg.1 (v, θ, α) ⟨hχ hv, hθ, hα⟩ hs, Complex.ofReal_one, one_mul]
      · rw [deriv_deriv_timeTest_eq_zero K hs, mul_zero, mul_zero]
    · have h1 : κ (v, θ, α) = 0 := hz θ α fun h => hα (by
        have := abs_lt.mp h.2
        exact ⟨by linarith, by linarith⟩)
      rw [h1, Complex.ofReal_zero, zero_mul]
  · have h1 (α : ℝ) : κ (v, θ, α) = 0 := hz θ α fun h => hθ (by
      have := abs_lt.mp h.1
      exact ⟨by linarith, by linarith⟩)
    simp only [h1, Complex.ofReal_zero, zero_mul, integral_zero]

/-- The integral of a linear combination of three functions. -/
theorem integral_combination {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (a b : ℂ) :
    ∫ q, (f q + a * g q - b * h q) ∂μ = ∫ q, f q ∂μ + a * ∫ q, g q ∂μ - b * ∫ q, h q ∂μ := by
  have h1 : Integrable (fun q => a * g q) μ := hg.const_mul a
  have h2 : Integrable (fun q => b * h q) μ := hh.const_mul b
  have h3 : Integrable (fun q => f q + a * g q) μ := hf.add h1
  rw [integral_sub h3 h2, integral_add hf h1, integral_const_mul, integral_const_mul]

/-- The integral over the circular paths is an integral over directions. -/
theorem circularSide_eq {ν : ℝ} {p₀ : FrontParam} {m₀ : ℝ × ℝ} {κ : Direction → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (hs : tsupport κ ⊆ cutoffRegion ν p₀)
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : tsupport ρ ⊆ Ioi 0) (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Icc (-1) 1) (hreg : ∀ᶠ p in 𝓝 p₀, TimeRegular κ χ ρ p) :
    ∀ᶠ z in 𝓝 (p₀, m₀), ∀ K : ℝ, -(4 * Real.pi ^ 2) * circularSide ν ρ χ z.1 K =
      timePiece ν κ χ (deriv (deriv ρ)) z K + 2 * (Complex.I * K) * timePiece ν κ χ (deriv ρ) z K -
        (K : ℂ) ^ 2 * timePiece ν κ χ ρ z K := by
  have d1 : ContDiff ℝ ∞ (deriv ρ) := by simpa using hρ.iterate_deriv 1
  have d2 : ContDiff ℝ ∞ (deriv (deriv ρ)) := by simpa using d1.iterate_deriv 1
  have hfst : Tendsto (Prod.fst : DirectionParam → FrontParam) (𝓝 (p₀, m₀)) (𝓝 p₀) :=
    continuousAt_fst
  filter_upwards [eventually_integrable_piece (m₀ := m₀) hκ hc hs, hfst.eventually hreg]
    with z hz hzr K
  have hline : Continuous fun q : Direction => linePhase (z, q) :=
    contDiff_linePhase.continuous.comp (continuous_const.prodMk continuous_id)
  have hH (σ : ℝ → ℝ) (hσ : Continuous σ) :
      Continuous fun q : Direction => χ q.1 * σ (linePhase (z, q)) :=
    (hχ.continuous.comp continuous_fst).mul (hσ.comp hline)
  obtain ⟨-, i0⟩ := hz K _ (hH ρ hρ.continuous)
  obtain ⟨-, i1⟩ := hz K _ (hH _ d1.continuous)
  obtain ⟨-, i2⟩ := hz K _ (hH _ d2.continuous)
  let D : Direction → ℂ := fun q => ((cutDensity ν κ z.1 q * χ q.1 : ℝ) : ℂ) *
    deriv (deriv (timeTest ρ K)) (linePhase (z, q))
  have hDeq (q : Direction) : D q = wave K (linePhase (z, q)) *
      ((cutDensity ν κ z.1 q * (χ q.1 * deriv (deriv ρ) (linePhase (z, q))) : ℝ) : ℂ) +
        2 * (Complex.I * K) * (wave K (linePhase (z, q)) *
          ((cutDensity ν κ z.1 q * (χ q.1 * deriv ρ (linePhase (z, q))) : ℝ) : ℂ)) -
            (K : ℂ) ^ 2 * (wave K (linePhase (z, q)) *
              ((cutDensity ν κ z.1 q * (χ q.1 * ρ (linePhase (z, q))) : ℝ) : ℂ)) := by
    simp only [D]
    rw [deriv_deriv_timeTest hρ]
    push_cast
    ring
  have hsum : ∫ q, D q = timePiece ν κ χ (deriv (deriv ρ)) z K +
      2 * (Complex.I * K) * timePiece ν κ χ (deriv ρ) z K -
        (K : ℂ) ^ 2 * timePiece ν κ χ ρ z K := by
    simp only [hDeq]
    exact integral_combination i2 i1 i0 _ _
  rw [← hsum]
  have hDc : Continuous D := by
    have c0 := (hz 0 _ (hχ.continuous.comp continuous_fst)).1
    have c1 : Continuous fun q : Direction => ((cutDensity ν κ z.1 q * χ q.1 : ℝ) : ℂ) := by
      refine c0.congr fun q => ?_
      simp [wave]
    have c2 : Continuous (deriv (deriv (timeTest ρ K))) := by
      have e1 : ContDiff ℝ ∞ (deriv (timeTest ρ K)) := by
        simpa using (contDiff_timeTest hρ K).iterate_deriv 1
      exact e1.continuous_deriv (by simp)
    exact c1.mul (c2.comp hline)
  have hDs : HasCompactSupport D := HasCompactSupport.intro hc.isCompact fun q hq => by
    simp only [D]
    rw [cutDensity, image_eq_zero_of_notMem_tsupport hq, zero_mul, zero_mul, Complex.ofReal_zero,
      zero_mul]
  rw [integral_direction hDc hDs, circularSide, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  beta_reduce
  by_cases hv : v ∈ tsupport χ
  · have h1 := integral_directions_eq hzr hρ h0 hχs
      (fun q hq => ⟨(hs hq).1, (hs hq).2.1⟩) hv K
    have h2 (θ α : ℝ) : D (v, θ, α) = ((χ v * angularKernel ν (z.1.2.2.2 + v) : ℝ) : ℂ) *
        ((κ (v, θ, α) : ℂ) * ((Real.cos θ : ℂ) *
          deriv (deriv (timeTest ρ K)) (directionPhase z.1 (v, θ, α)))) := by
      simp only [D, cutDensity, linePhase]
      push_cast
      ring
    simp only [h2, integral_const_mul]
    rw [h1]
    push_cast
    ring
  · have h1 : χ v = 0 := image_eq_zero_of_notMem_tsupport hv
    simp only [D, h1, mul_zero, zero_mul, Complex.ofReal_zero, integral_zero]

end HearingTetrahedra.Wave.WedgeFrontKernel
