import HearingTetrahedra.Wave.WedgeFrontKernel.SpectralSum

/-!
# The wave kernel of a wedge at two points

For the cosine transform of a time test supported after every direct and reflected ray, the
spectral integral of the wedge modes at two points is an integral of free kernels over the
hyperbolic paths through the edge.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The norm integral of a decaying function of the frequency against an angular mode,
uniformly for bounded radii. -/
theorem exists_mode_norm_bound {k : ℝ → ℂ} {C : ℝ}
    (hC : ∀ x, ‖k x‖ ≤ C / (1 + x ^ 2) ^ 5) (S : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ μ r r' Z : ℝ, 1 < μ → 0 < r → r ≤ S → 0 < r' → r' ≤ S →
      ∫ p, ‖k (modeFrequency p) * modeDensity μ r r' Z p‖ ∂modeMeasure ≤ D / μ ^ 2 := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  obtain ⟨D, hD0, hD⟩ := exists_mode_bound S
  refine ⟨C * D, by positivity, fun μ r r' Z hμ hr hrS hr' hrS' => ?_⟩
  have h := hD μ r r' Z hμ hr hrS hr' hrS'
  let g : ℝ × ℝ → ℝ := fun p => ‖modeDensity μ r r' Z p‖ * (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 5)
  have hg0 (p : ℝ × ℝ) : 0 ≤ g p := by positivity
  have hgm : Measurable g := by
    have h1 := measurable_modeDensity (μ := μ) (by linarith) hr.le hr'.le Z
    fun_prop
  have hgi : Integrable g modeMeasure := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have h2 : ∫ p, g p ∂modeMeasure ≤ D / μ ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hgm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  calc _ ≤ ∫ p, C * g p ∂modeMeasure := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => norm_nonneg _) (hgi.const_mul C)
          (ae_of_all _ fun p => ?_)
        beta_reduce
        have h3 := hC (modeFrequency p)
        rw [modeFrequency_sq, ← add_assoc] at h3
        rw [norm_mul]
        calc _ ≤ C / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 5 * ‖modeDensity μ r r' Z p‖ :=
              mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
          _ = _ := by
              simp only [g]
              ring
    _ = C * ∫ p, g p ∂modeMeasure := integral_const_mul _ _
    _ ≤ C * (D / μ ^ 2) := mul_le_mul_of_nonneg_left h2 hC0
    _ = _ := by ring

/-- The density of one angular order in the product of two wedge modes, without the radial
weight. -/
def orderDensity (β : ℝ) (x y : Point) (j : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((Real.pi / β / (2 * Real.pi ^ 2) * orderWeight (Real.pi / β)
      (Complex.arg (planePart x) - Complex.arg (planePart y))
      (Complex.arg (planePart x) + Complex.arg (planePart y)) j *
    (besselJ (((j : ℝ) + 1) * (Real.pi / β)) (|p.1| * ‖planePart x‖) *
      besselJ (((j : ℝ) + 1) * (Real.pi / β)) (|p.1| * ‖planePart y‖)) : ℝ) : ℂ) *
    Complex.exp ((p.2 * (x 2 - y 2) : ℝ) * Complex.I)

/-- The product of two wedge modes. -/
theorem wedgeMode_mul_conj {β : ℝ} (hβ : 0 < β) {x y : Point} (hx : x ∈ wedgeSet β)
    (hy : y ∈ wedgeSet β) (a : ModeIndex) :
    wedgeMode β a x * conj (wedgeMode β a y) = orderDensity β x y a.2 (a.1 0, a.1 1) := by
  have hπ := Real.pi_pos
  have h1 : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  have h2 : Real.sqrt (2 / β) * Real.sqrt (2 / β) = 2 / β := Real.mul_self_sqrt (by positivity)
  have h3 : Complex.exp (Complex.I * ((a.1 1 * x 2 : ℝ) : ℂ)) *
      conj (Complex.exp (Complex.I * ((a.1 1 * y 2 : ℝ) : ℂ))) =
        Complex.exp ((a.1 1 * (x 2 - y 2) : ℝ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h4 : wedgeFactor β a x * wedgeFactor β a y = 1 / β * orderWeight (Real.pi / β)
      (Complex.arg (planePart x) - Complex.arg (planePart y))
      (Complex.arg (planePart x) + Complex.arg (planePart y)) a.2 *
        (besselJ (((a.2 : ℝ) + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart x‖) *
          besselJ (((a.2 : ℝ) + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart y‖)) := by
    unfold wedgeFactor orderWeight
    rw [mul_sub (((a.2 : ℝ) + 1) * (Real.pi / β)), mul_add (((a.2 : ℝ) + 1) * (Real.pi / β)),
      Real.cos_sub, Real.cos_add]
    linear_combination (besselJ (((a.2 : ℝ) + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart x‖) *
      Real.sin (((a.2 : ℝ) + 1) * (Real.pi / β) * Complex.arg (planePart x)) *
      besselJ (((a.2 : ℝ) + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart y‖) *
      Real.sin (((a.2 : ℝ) + 1) * (Real.pi / β) * Complex.arg (planePart y))) * h2
  rw [wedgeMode, indicator_of_mem hx, indicator_of_mem hy]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal]
  calc _ = (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)) *
        ((wedgeFactor β a x * wedgeFactor β a y : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((a.1 1 * x 2 : ℝ) : ℂ)) *
            conj (Complex.exp (Complex.I * ((a.1 1 * y 2 : ℝ) : ℂ)))) := by
        push_cast
        ring
    _ = _ := by
        rw [h1, h3, h4, orderDensity, ← Complex.ofReal_mul]
        congr 2
        field_simp

/-- The radial weight turns the density of an angular order into the mode density. -/
theorem radial_mul_orderDensity (β : ℝ) (x y : Point) (j : ℕ) (p : ℝ × ℝ) :
    (p.1 : ℂ) * orderDensity β x y j p =
      ((Real.pi / β / (2 * Real.pi ^ 2) * orderWeight (Real.pi / β)
        (Complex.arg (planePart x) - Complex.arg (planePart y))
        (Complex.arg (planePart x) + Complex.arg (planePart y)) j : ℝ) : ℂ) *
        modeDensity (((j : ℝ) + 1) * (Real.pi / β)) ‖planePart x‖ ‖planePart y‖
          (x 2 - y 2) p := by
  unfold orderDensity modeDensity modeRadial
  push_cast
  ring

/-- The densities of the angular orders are measurable. -/
theorem measurable_orderDensity {β : ℝ} (hβ : 0 < β) (x y : Point) (j : ℕ) :
    Measurable (orderDensity β x y j) := by
  have hπ := Real.pi_pos
  have hμ : 0 ≤ ((j : ℝ) + 1) * (Real.pi / β) := by positivity
  have h1 := measurable_besselJ hμ ‖planePart x‖ (norm_nonneg _)
  have h2 := measurable_besselJ hμ ‖planePart y‖ (norm_nonneg _)
  have h3 : Measurable fun p : ℝ × ℝ =>
      besselJ (((j : ℝ) + 1) * (Real.pi / β)) (|p.1| * ‖planePart x‖) := h1.comp measurable_fst
  have h4 : Measurable fun p : ℝ × ℝ =>
      besselJ (((j : ℝ) + 1) * (Real.pi / β)) (|p.1| * ‖planePart y‖) := h2.comp measurable_fst
  unfold orderDensity
  fun_prop

/-- The spectral integral of a decaying function of the frequency at two points of a wedge:
absolute convergence with a uniform bound, and the sum over the angular orders. -/
theorem exists_wedge_spectral {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {k : ℝ → ℂ} (hk : Continuous k)
    {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C / (1 + x ^ 2) ^ 5) (S : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ wedgeSet β, ∀ y ∈ wedgeSet β, 0 < ‖planePart x‖ → ‖planePart x‖ ≤ S →
      0 < ‖planePart y‖ → ‖planePart y‖ ≤ S →
      Integrable (fun a => k (axialFrequency a) * (wedgeMode β a x * conj (wedgeMode β a y)))
          (radialMeasure univ) ∧
        ∫ a, ‖k (axialFrequency a) * (wedgeMode β a x * conj (wedgeMode β a y))‖
          ∂radialMeasure univ ≤ K ∧
        (Summable fun j : ℕ => (orderWeight (Real.pi / β)
          (Complex.arg (planePart x) - Complex.arg (planePart y))
          (Complex.arg (planePart x) + Complex.arg (planePart y)) j : ℂ) *
            ∫ p, k (modeFrequency p) * modeDensity (((j : ℝ) + 1) * (Real.pi / β))
              ‖planePart x‖ ‖planePart y‖ (x 2 - y 2) p ∂modeMeasure) ∧
        ∫ a, k (axialFrequency a) * (wedgeMode β a x * conj (wedgeMode β a y))
          ∂radialMeasure univ = ((Real.pi / β / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
            ∑' j : ℕ, (orderWeight (Real.pi / β)
              (Complex.arg (planePart x) - Complex.arg (planePart y))
              (Complex.arg (planePart x) + Complex.arg (planePart y)) j : ℂ) *
                ∫ p, k (modeFrequency p) * modeDensity (((j : ℝ) + 1) * (Real.pi / β))
                  ‖planePart x‖ ‖planePart y‖ (x 2 - y 2) p ∂modeMeasure := by
  have hπ := Real.pi_pos
  have hν : 1 < Real.pi / β := (one_lt_div hβ.1).mpr hβ.2
  have hμ (j : ℕ) : 1 < ((j : ℝ) + 1) * (Real.pi / β) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨D, hD0, hD⟩ := exists_mode_norm_bound hC S
  let e : ℕ → ℝ := fun j => 2 * (D / (((j : ℝ) + 1) * (Real.pi / β)) ^ 2)
  have he : Summable e := by
    have h1 := ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left
        (2 * (D / (Real.pi / β) ^ 2))
    refine h1.congr fun j => ?_
    simp only [e]
    push_cast
    field_simp
  have he0 (j : ℕ) : 0 ≤ e j := by positivity
  let c := Real.pi / β / (2 * Real.pi ^ 2)
  have hc0 : 0 ≤ c := by
    have := hβ.1
    positivity
  refine ⟨∑' j, c * e j, tsum_nonneg fun j => mul_nonneg hc0 (he0 j),
    fun x hx y hy hrx hrxS hry hryS => ?_⟩
  let w : ℕ → ℝ := orderWeight (Real.pi / β)
    (Complex.arg (planePart x) - Complex.arg (planePart y))
    (Complex.arg (planePart x) + Complex.arg (planePart y))
  let m : ℕ → ℝ × ℝ → ℂ := fun j p => k (modeFrequency p) *
    modeDensity (((j : ℝ) + 1) * (Real.pi / β)) ‖planePart x‖ ‖planePart y‖ (x 2 - y 2) p
  have hmi (j : ℕ) : Integrable (m j) modeMeasure := integrable_modeDensity hk hC (hμ j) hrx hry _
  have hmn (j : ℕ) : ∫ p, ‖m j p‖ ∂modeMeasure ≤ D / (((j : ℝ) + 1) * (Real.pi / β)) ^ 2 :=
    hD _ _ _ _ (hμ j) hrx hrxS hry hryS
  let f : ℕ → ℝ × ℝ → ℂ := fun j p => k (modeFrequency p) * orderDensity β x y j p
  have hf (j : ℕ) (p : ℝ × ℝ) : (p.1 : ℂ) * f j p = ((c * w j : ℝ) : ℂ) * m j p := by
    simp only [f, m, c, w]
    rw [mul_left_comm, radial_mul_orderDensity]
    ring
  have hwb (j : ℕ) : |w j| ≤ 2 := abs_orderWeight_le _ _ _ j
  have h := integral_radialMeasure (f := f) (b := fun j => c * e j)
    (fun j => (hk.measurable.comp measurable_modeFrequency).mul
      (measurable_orderDensity hβ.1 x y j))
    (fun j => by simpa only [hf] using (hmi j).const_mul _)
    (fun j => by
      simp only [hf, norm_mul (((c * w j : ℝ) : ℂ))]
      rw [integral_const_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0,
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      exact mul_le_mul (hwb j) (hmn j) (integral_nonneg fun p => norm_nonneg _) zero_le_two)
    (he.mul_left c)
  have hfa (a : ModeIndex) : f a.2 (a.1 0, a.1 1) =
      k (axialFrequency a) * (wedgeMode β a x * conj (wedgeMode β a y)) := by
    rw [wedgeMode_mul_conj hβ.1 hx hy]
    rfl
  simp only [hfa, hf] at h
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · refine Summable.of_norm_bounded (g := e) he fun j => ?_
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hwb j) ((norm_integral_le_integral_norm _).trans (hmn j)) (norm_nonneg _)
      zero_le_two
  · rw [h.2.2, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [integral_const_mul]
    change ((c * w j : ℝ) : ℂ) * ∫ p, m j p ∂modeMeasure =
      (c : ℂ) * ((w j : ℂ) * ∫ p, m j p ∂modeMeasure)
    rw [Complex.ofReal_mul, mul_assoc]

end HearingTetrahedra.Wave.WedgeFrontKernel
