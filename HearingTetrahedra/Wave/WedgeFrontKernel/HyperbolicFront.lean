import HearingTetrahedra.Wave.WedgeFrontKernel.WedgeWave

/-!
# The exact kernel over the hyperbolic paths

The regular wedge function of a complex hyperbolic angle, and the exact formula for the
time-tested cosine kernel of a wedge when the time test vanishes on every direct and reflected
ray.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The regular wedge function at azimuth `s` and complex hyperbolic angle `w`. -/
def hyperKernel (ν s : ℝ) (w : ℂ) : ℂ :=
  -(ν / (4 * Real.pi)) * (Real.sin (ν * (Real.pi + s)) /
      (Complex.cosh (ν * w) - Real.cos (ν * (Real.pi + s))) +
    Real.sin (ν * (Real.pi - s)) /
      (Complex.cosh (ν * w) - Real.cos (ν * (Real.pi - s))))

/-- The sine sum at an exponential ratio. -/
theorem sinSum_exp {u x : ℝ} (hx : 0 < 1 - Real.cos x) :
    sinSum (Real.exp (-u)) x = Real.sin x / (2 * (Real.cosh u - Real.cos x)) := by
  have h1 : 0 < Real.cosh u - Real.cos x := by linarith [Real.one_le_cosh u]
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : sumDenominator (Real.exp (-u)) x =
      Real.exp (-u) * (2 * (Real.cosh u - Real.cos x)) := by
    rw [sumDenominator, Real.cosh_eq]
    linear_combination -h2
  rw [sinSum, h3, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- The Abel density of the hyperbolic paths is the signed regular wedge function. -/
theorem abelWeight_eq_hyperKernel {ν s s' u : ℝ} (hu : 0 < u)
    (h : ∀ y ∈ ({Real.pi + s, Real.pi - s, Real.pi + s', Real.pi - s'} : Set ℝ),
      0 < 1 - Real.cos (ν * y)) :
    ((ν / Real.pi * abelWeight ν s s' 1 u : ℝ) : ℂ) = hyperKernel ν s u - hyperKernel ν s' u := by
  have hπ := Real.pi_pos
  rw [abelWeight, if_neg (not_le.mpr hu), one_mul, neg_mul,
    sinSum_exp (h (Real.pi + s) (by simp)), sinSum_exp (h (Real.pi - s) (by simp)),
    sinSum_exp (h (Real.pi + s') (by simp)), sinSum_exp (h (Real.pi - s') (by simp))]
  unfold hyperKernel
  have hπ' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
  have hd (y : ℝ) (hy : y ∈ ({Real.pi + s, Real.pi - s, Real.pi + s', Real.pi - s'} : Set ℝ)) :
      Complex.cosh (ν * u) - (Real.cos (ν * y) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith [h y hy, Real.one_le_cosh (ν * u)])
  have h1 := hd (Real.pi + s) (by simp)
  have h2 := hd (Real.pi - s) (by simp)
  have h3 := hd (Real.pi + s') (by simp)
  have h4 := hd (Real.pi - s') (by simp)
  generalize ν * (Real.pi + s) = a1 at *
  generalize ν * (Real.pi - s) = a2 at *
  generalize ν * (Real.pi + s') = a3 at *
  generalize ν * (Real.pi - s') = a4 at *
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_cosh, Complex.ofReal_ofNat]
  generalize Complex.cosh ((ν : ℂ) * u) = c at *
  field_simp
  ring

/-- The free kernel of a time test supported in positive times is smooth. -/
theorem contDiff_rayKernel {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioi 0) :
    ContDiff ℝ ∞ (rayKernel φ) := by
  rw [contDiff_iff_contDiffAt]
  intro R
  by_cases hR : R ∈ tsupport φ
  · have hR0 : 0 < R := hs hR
    have h1 : ContDiff ℝ ∞ (deriv φ) := by
      have h2 := hφ.iterate_deriv 1
      simpa using h2
    have hπ : (2 * (Real.pi : ℂ) * (R : ℂ)) ≠ 0 := by
      have := Real.pi_pos
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this.ne'))
        (Complex.ofReal_ne_zero.mpr hR0.ne')
    have h3 : ContDiff ℝ ∞ fun R : ℝ => 2 * (Real.pi : ℂ) * (R : ℂ) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    unfold rayKernel
    simp only [div_eq_mul_inv]
    exact h1.contDiffAt.neg.mul (h3.contDiffAt.inv hπ)
  · have h0 : rayKernel φ =ᶠ[𝓝 R] fun _ => 0 := by
      have h1 := (notMem_tsupport_iff_eventuallyEq.mp hR).deriv
      filter_upwards [h1] with r hr
      rw [rayKernel, hr]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- The free kernel vanishes off the support of the time test. -/
theorem rayKernel_eq_zero {φ : ℝ → ℂ} {R : ℝ} (hR : R ∉ tsupport φ) : rayKernel φ R = 0 := by
  have h1 := (notMem_tsupport_iff_eventuallyEq.mp hR).deriv_eq
  rw [rayKernel, h1]
  simp

/-- The free kernel of a time test is bounded. -/
theorem exists_rayKernel_bound {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) : ∃ M : ℝ, ∀ R, ‖rayKernel φ R‖ ≤ M :=
  (contDiff_rayKernel hφ hs).continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro hc.isCompact fun _ hR => rayKernel_eq_zero hR)

/-- The time-tested cosine kernel of a wedge is an integral over the hyperbolic paths, if
the time test vanishes on the direct and the reflected rays. -/
theorem wedge_front_exact {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) {x y : Point} (hx : x ∈ wedgeSet β)
    (hy : y ∈ wedgeSet β) (hrx : 0 < ‖planePart x‖) (hry : 0 < ‖planePart y‖) {s s' A B : ℝ}
    (hsd : s = Complex.arg (planePart x) - Complex.arg (planePart y))
    (hss : s' = Complex.arg (planePart x) + Complex.arg (planePart y))
    (hA : A = ‖planePart x‖ ^ 2 + ‖planePart y‖ ^ 2 + (x 2 - y 2) ^ 2)
    (hB : B = 2 * (‖planePart x‖ * ‖planePart y‖)) {c : ℝ} (hc0 : 0 < c)
    (hcirc : ∀ p ∈ Ioc (-Real.pi) 0, rayKernel φ (Real.sqrt (A - B * Real.cos p)) ≠ 0 →
      ∀ y ∈ ({s + p, s - p, s' + p, s' - p} : Set ℝ), c ≤ 1 - Real.cos (Real.pi / β * y))
    (hhyp : ∀ y ∈ ({Real.pi + s, Real.pi - s, Real.pi + s', Real.pi - s'} : Set ℝ),
      c ≤ 1 - Real.cos (Real.pi / β * y)) :
    ∫ a, cosineTransform φ (axialFrequency a) * (wedgeMode β a x * conj (wedgeMode β a y))
        ∂radialMeasure univ =
      ∫ u in Ioi (0 : ℝ), 2 * ((hyperKernel (Real.pi / β) s u - hyperKernel (Real.pi / β) s' u) *
        rayKernel φ (Real.sqrt (A + B * Real.cosh u))) := by
  have hπ := Real.pi_pos
  have hν : 1 < Real.pi / β := (one_lt_div hβ.1).mpr hβ.2
  have hμ (j : ℕ) : 1 < ((j : ℝ) + 1) * (Real.pi / β) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨C, -, hC⟩ := cosineTransform_decay hφ hc 5
  have hk : Continuous (cosineTransform φ) :=
    (continuous_timeTransform hφ hc).add ((continuous_timeTransform hφ hc).comp continuous_neg)
  obtain ⟨K, -, hK⟩ := exists_wedge_spectral hβ hk hC (max ‖planePart x‖ ‖planePart y‖)
  obtain ⟨-, -, hsum, hval⟩ := hK x hx y hy hrx (le_max_left _ _) hry (le_max_right _ _)
  obtain ⟨M, hM⟩ := exists_rayKernel_bound hφ hc hs
  rw [← hsd, ← hss] at hsum hval
  let G : ℝ → ℂ := fun p => rayKernel φ (rayLength A B p)
  have hG : AEStronglyMeasurable G (volume.restrict (Ioi (-Real.pi))) :=
    ((contDiff_rayKernel hφ hs).continuous.measurable.comp
      (measurable_rayLength A B)).aestronglyMeasurable
  have hmode (j : ℕ) : ∫ p, cosineTransform φ (modeFrequency p) *
      modeDensity (((j : ℝ) + 1) * (Real.pi / β)) ‖planePart x‖ ‖planePart y‖ (x 2 - y 2) p
        ∂modeMeasure = ((4 * Real.pi : ℝ) : ℂ) * ∫ p in Ioi (-Real.pi),
          (rayWeight (((j : ℝ) + 1) * (Real.pi / β)) p : ℂ) * G p := by
    rw [mode_wave hφ hc hs (hμ j) hrx hry, ← hA, ← hB, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [G]
    push_cast
    ring
  simp only [hmode, mul_left_comm _ ((4 * Real.pi : ℝ) : ℂ)] at hsum hval
  have h4 : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h5 := abel_front (M := M) hν.le hG (fun p => hM _) hc0
    (fun p hp hp0 => hcirc p hp (by simpa only [G, rayLength, if_pos hp.2] using hp0)) hhyp
    ((summable_mul_left_iff h4).mp hsum)
  rw [hval, tsum_mul_left, h5, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : ¬u ≤ 0 := not_le.mpr hu
  rw [← abelWeight_eq_hyperKernel hu fun y hy => hc0.trans_le (hhyp y hy)]
  simp only [G, rayLength, if_neg hu0]
  have h6 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
  push_cast
  field_simp
  ring

end HearingTetrahedra.Wave.WedgeFrontKernel
