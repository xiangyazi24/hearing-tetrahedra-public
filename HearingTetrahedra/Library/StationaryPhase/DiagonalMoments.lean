import HearingTetrahedra.Library.StationaryPhase.ImaginaryTaylor
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-! # Uniform differentiated oscillatory moments in finite dimension

With a real quadratic phase Q, the Taylor expansion in the parameter t of the rth **derivative** has coefficients equal to moment (r+j) / j!. For every pair r,N one constant works
on the entire compact Schwartz family, for all real t, including zero. No Fourier transform,
nonsingularity, choice of square root, or large-frequency restriction is used here. These are
the differentiated moment bounds. -/

noncomputable section
open Complex MeasureTheory Filter Real
open scoped ContDiff Topology BigOperators SchwartzMap FourierTransform
namespace HearingTetrahedra.StationaryPhase.DiagonalMoments

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Diagonal real quadratic form; its coefficients may have either sign. -/
def quad (d : ι → ℝ) (x : E) : ℝ := ∑ i, d i * (x i) ^ 2

/-- A diagonal quadratic form is continuous. -/
private theorem quad_continuous (d : ι → ℝ) : Continuous (quad d) := by
  unfold quad
  fun_prop

/-- A diagonal quadratic form is bounded by the squared Euclidean norm. -/
private theorem quad_bound (d : ι → ℝ) (x : E) :
    |quad d x| ≤ (∑ i, |d i|) * ‖x‖ ^ 2 := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i, ‖d i * (x i)^2‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_pow, Real.norm_eq_abs (d i)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) 2) (abs_nonneg _)

/-- The imaginary quadratic factor inserted by frequency differentiation. -/
private def speed (Q : E → ℝ) (x : E) : ℂ := I * (Q x : ℂ)

/-- Oscillatory pairing before Fresnel normalization. -/
def pair (Q : E → ℝ) (a : SchwartzMap E ℂ) (t : ℝ) : ℂ :=
  ∫ x : E, Complex.exp ((t : ℂ) * speed Q x) * a x

/-- The raw jth derivative moment at the origin; factorials are not included. -/
def rawMoment (Q : E → ℝ) (a : SchwartzMap E ℂ) (j : ℕ) : ℂ :=
  ∫ x : E, speed Q x ^ j * a x

/-- The oscillatory integrand after a fixed number of derivatives. -/
private def marked (Q : E → ℝ) (a : SchwartzMap E ℂ) (r : ℕ) (t : ℝ) (x : E) : ℂ :=
  Complex.exp ((t : ℂ) * speed Q x) * (speed Q x ^ r * a x)

omit [Fintype ι] in
/-- The real exponential of an imaginary quadratic phase has zero real exponent. -/
private theorem pure_re (Q : E → ℝ) (t : ℝ) (x : E) :
    ((t : ℂ) * speed Q x).re = 0 := by
  simp [speed, Complex.mul_re, Complex.mul_im]

omit [Fintype ι] in
/-- The norm of the imaginary quadratic factor is the absolute phase. -/
private theorem speed_norm (Q : E → ℝ) (x : E) : ‖speed Q x‖ = |Q x| := by
  simp [speed, Complex.norm_real, Real.norm_eq_abs]

/-- A phase monomial times a Schwartz function has an integrable polynomial bound. -/
private theorem monomial_bound {Q : E → ℝ} {A : ℝ}
    (hA : ∀ x, |Q x| ≤ A * ‖x‖ ^ 2) (a : SchwartzMap E ℂ) (r : ℕ) (x : E) :
    ‖speed Q x ^ r * a x‖ ≤ A ^ r * (‖x‖ ^ (2*r) * ‖a x‖) := by
  rw [norm_mul, norm_pow, speed_norm]
  calc
    _ ≤ (A * ‖x‖^2)^r * ‖a x‖ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hA x) r) (norm_nonneg _)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- A phase monomial times a Schwartz function is integrable. -/
private theorem monomial_integrable {Q : E → ℝ} (hQ : Continuous Q) {A : ℝ}
    (hA : ∀ x, |Q x| ≤ A * ‖x‖ ^ 2) (a : SchwartzMap E ℂ) (r : ℕ) :
    Integrable (fun x => speed Q x ^ r * a x) := by
  apply ((a.integrable_pow_mul volume (2*r)).const_mul (A^r)).mono'
  · have hs : Continuous (speed Q) := continuous_const.mul (Complex.continuous_ofReal.comp hQ)
    exact ((hs.pow r).mul a.continuous).aestronglyMeasurable
  · exact .of_forall fun x => monomial_bound hA a r x

/-- The oscillatory factor does not change the norm of a marked integrand. -/
private theorem marked_norm (Q : E → ℝ) (a : SchwartzMap E ℂ) (r : ℕ) (t : ℝ) (x : E) :
    ‖marked Q a r t x‖ = ‖speed Q x ^ r * a x‖ := by
  rw [marked, norm_mul, Complex.norm_exp, pure_re, Real.exp_zero, one_mul]

/-- Marked quadratic integrands are continuous in the spatial variable. -/
private theorem marked_cont {Q : E → ℝ} (hQ : Continuous Q) (a : SchwartzMap E ℂ)
    (r : ℕ) (t : ℝ) : Continuous (marked Q a r t) := by
  unfold marked speed
  fun_prop

/-- Marked quadratic integrands are integrable. -/
private theorem marked_integrable {Q : E → ℝ} (hQ : Continuous Q) {A : ℝ}
    (hA : ∀ x, |Q x| ≤ A * ‖x‖ ^ 2) (a : SchwartzMap E ℂ) (r : ℕ) (t : ℝ) :
    Integrable (marked Q a r t) :=
  (monomial_integrable hQ hA a r).norm.mono' (marked_cont hQ a r t).aestronglyMeasurable
    (.of_forall fun x => (marked_norm Q a r t x).le)

/-- Frequency differentiation increments the phase-marking order. -/
private theorem marked_deriv (Q : E → ℝ) (a : SchwartzMap E ℂ)
    (r : ℕ) (t : ℝ) (x : E) :
    HasDerivAt (fun u => marked Q a r u x) (marked Q a (r+1) t x) t := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  apply (((h.mul_const (speed Q x)).cexp).mul_const (speed Q x ^ r * a x)).congr_deriv
  simp only [marked, pow_succ]
  ring

/-- Dominated differentiation of a marked quadratic integral. -/
private theorem integral_deriv {Q : E → ℝ} (hQ : Continuous Q) {A : ℝ}
    (hA : ∀ x, |Q x| ≤ A * ‖x‖ ^ 2) (a : SchwartzMap E ℂ) (r : ℕ) (t : ℝ) :
    HasDerivAt (fun u => ∫ x : E, marked Q a r u x) (∫ x : E, marked Q a (r+1) t x) t := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := marked Q a r) (F' := marked Q a (r+1)) (s := Set.univ)
    (bound := fun x : E => ‖speed Q x ^ (r+1) * a x‖) (μ := volume) (x₀ := t)
    Filter.univ_mem (.of_forall fun u => (marked_cont hQ a r u).aestronglyMeasurable)
    (marked_integrable hQ hA a r t) (marked_cont hQ a (r+1) t).aestronglyMeasurable
    (.of_forall fun x u _ => (marked_norm Q a (r+1) u x).le)
    (monomial_integrable hQ hA a (r+1)).norm
    (.of_forall fun x u _ => marked_deriv Q a r u x)).2

/-- Differentiating the pairing inserts one factor of iQ for each derivative. -/
theorem iterated_pair {Q : E → ℝ} (hQ : Continuous Q) {A : ℝ}
    (hA : ∀ x, |Q x| ≤ A * ‖x‖ ^ 2) (a : SchwartzMap E ℂ) (r : ℕ) :
    iteratedDeriv r (pair Q a) =
      fun t : ℝ => ∫ x : E, Complex.exp ((t : ℂ) * (I * (Q x : ℂ))) *
        ((I * (Q x : ℂ)) ^ r * a x) := by
  change iteratedDeriv r (pair Q a) = fun t => ∫ x : E, marked Q a r t x
  induction r with
  | zero =>
    funext t
    simp only [iteratedDeriv_zero, pair, marked, pow_zero, one_mul]
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (integral_deriv hQ hA a r t).deriv

/-- The diagonal case does not require the caller to supply a growth bound. -/
theorem iterated_diag_pair (d : ι → ℝ) (a : SchwartzMap E ℂ) (r : ℕ) :
    iteratedDeriv r (pair (quad d) a) = fun t : ℝ => ∫ x : E,
      Complex.exp ((t : ℂ) * (I * (quad d x : ℂ))) * ((I * (quad d x : ℂ))^r * a x) :=
  iterated_pair (quad_continuous d) (quad_bound d) a r

/-- The weighted L1 mass controlling a Taylor remainder. -/
private def tailMass (n : ℕ) (g : SchwartzMap E ℂ) : ℝ := ∫ x : E, ‖x‖ ^ (2*n) * ‖g x‖

/-- Schwartz seminorms bound the weighted L1 mass. -/
private theorem mass_bound (n : ℕ) (g : SchwartzMap E ℂ) :
    tailMass n g ≤
      (2 : ℝ) ^ (volume : Measure E).integrablePower *
      (∫ x : E, (1 + ‖x‖)^(-((volume : Measure E).integrablePower : ℝ))) *
      (SchwartzMap.seminorm ℝ 0 0 g +
        SchwartzMap.seminorm ℝ (2*n + (volume : Measure E).integrablePower) 0 g) := by
  simpa [tailMass] using g.integral_pow_mul_iteratedFDeriv_le ℝ (volume : Measure E) (2*n) 0

/-- Compact continuous Schwartz families have uniformly bounded weighted masses. -/
private theorem uniform_mass {P : Type*} [TopologicalSpace P] {S : Set P} (hS : IsCompact S)
    {g : P → SchwartzMap E ℂ} (hg : ContinuousOn g S) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S, tailMass n (g p) ≤ B := by
  let m := (volume : Measure E).integrablePower
  let A : ℝ := (2 : ℝ)^m * (∫ x : E, (1 + ‖x‖)^(-(m : ℝ)))
  let h := fun p => A * (SchwartzMap.seminorm ℝ 0 0 (g p) +
      SchwartzMap.seminorm ℝ (2*n+m) 0 (g p))
  have cs (i : ℕ) : ContinuousOn (fun p => SchwartzMap.seminorm ℝ i 0 (g p)) S :=
    ((schwartz_withSeminorms ℝ E ℂ).continuous_seminorm (i,0)).comp_continuousOn hg
  have ch : ContinuousOn h S := continuousOn_const.mul ((cs 0).add (cs _))
  obtain ⟨B, hB⟩ := hS.bddAbove_image ch
  refine ⟨max 0 B, le_max_left _ _, fun p hp => ?_⟩
  exact (mass_bound n (g p)).trans ((hB ⟨p, hp, rfl⟩).trans (le_max_right _ _))


/-- The truncated exponential polynomial used for moment expansions. -/
private def tpoly (n : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range n, z^j / (j.factorial : ℂ)

/-- The differentiated quadratic pairing has an integrable Taylor remainder. -/
private theorem integral_taylor {Q : E → ℝ} (hQ : Continuous Q) {A : ℝ} (ha : 0 ≤ A)
    (hA : ∀ x, |Q x| ≤ A * ‖x‖ ^ 2) (r n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (g : SchwartzMap E ℂ) (t : ℝ),
      ‖iteratedDeriv r (pair Q g) t - ∑ j ∈ Finset.range n,
        ((t : ℂ)^j / (j.factorial : ℂ)) * rawMoment Q g (j+r)‖ ≤
        D * tailMass (n+r) g * |t|^n := by
  obtain ⟨C, hc, hR⟩ := StationaryPhase.imaginary_taylor_bound n
  change ∀ z : ℂ, z.re = 0 → ‖z.exp - tpoly n z‖ ≤ C * ‖z‖^n at hR
  refine ⟨C * A^(n+r), by positivity, ?_⟩
  intro g t
  let B (j : ℕ) (x : E) : ℂ :=
    ((t : ℂ)^j / (j.factorial : ℂ)) * (speed Q x ^ (j+r) * g x)
  have hB j : Integrable (B j) := (monomial_integrable hQ hA g (j+r)).const_mul _
  have hP x : tpoly n ((t : ℂ) * speed Q x) * (speed Q x ^ r * g x) =
      ∑ j ∈ Finset.range n, B j x := by
    simp only [tpoly, Finset.sum_mul, mul_pow, B, pow_add]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi : (∫ x : E, ∑ j ∈ Finset.range n, B j x) =
      ∑ j ∈ Finset.range n, ((t : ℂ)^j / (j.factorial : ℂ)) * rawMoment Q g (j+r) := by
    rw [integral_finsetSum _ (fun j _ => hB j)]
    simp only [B, rawMoment, integral_const_mul]
  rw [iterated_pair hQ hA, ← hi]
  change ‖(∫ x : E, marked Q g r t x) - _‖ ≤ _
  rw [← integral_sub (marked_integrable hQ hA g r t)
    (integrable_finsetSum _ fun j _ => hB j)]
  let W (x : E) : ℝ := ‖x‖^(2*(n+r))*‖g x‖
  have hW : Integrable W := g.integrable_pow_mul volume (2*(n+r))
  calc
    _ ≤ ∫ x : E, ((C * |t| ^ n) * A^(n+r)) * W x := by
      apply norm_integral_le_of_norm_le (hW.const_mul _)
      exact .of_forall fun x => by
        rw [← hP x, marked, ← sub_mul, norm_mul]
        calc
          _ ≤ (C * ‖(t : ℂ) * speed Q x‖ ^ n) * ‖speed Q x ^ r * g x‖ :=
            mul_le_mul_of_nonneg_right (hR _ (pure_re Q t x)) (norm_nonneg _)
          _ = (C * |t|^n) * ‖speed Q x ^ (n+r) * g x‖ := by
            simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_add, mul_pow]
            ring
          _ ≤ (C * |t|^n) * (A^(n+r) * W x) := mul_le_mul_of_nonneg_left
            (monomial_bound hA g (n+r) x) (by positivity)
          _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; unfold tailMass; dsimp [W]; ring

/-- A uniform Taylor estimate after an arbitrary fixed number of frequency derivatives.
In particular setting n=0 bounds the rth derivative on the entire real line. -/
theorem uniform_diag_taylor (d : ι → ℝ) {P : Type*} [TopologicalSpace P]
    {S : Set P} (hS : IsCompact S) {g : P → SchwartzMap E ℂ} (hg : ContinuousOn g S)
    (r n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ t : ℝ,
      ‖iteratedDeriv r (pair (quad d) (g p)) t -
        ∑ j ∈ Finset.range n, ((t : ℂ)^j / (j.factorial : ℂ)) *
          rawMoment (quad d) (g p) (j+r)‖ ≤ C * |t|^n := by
  obtain ⟨D,hd,hr⟩ := integral_taylor (quad_continuous d)
    (A := ∑ i, |d i|) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (quad_bound d) r n
  obtain ⟨B,hb,hsup⟩ := uniform_mass hS hg (n+r)
  exact ⟨D*B, mul_nonneg hd hb, fun p hp t => (hr (g p) t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsup p hp) hd) (by positivity))⟩

/-- The moment order convention is characterized by evaluation of physical derivatives
at zero, independently of the truncation order and of the chosen diagonal coordinates. -/
theorem deriv_at_zero (d : ι → ℝ) (a : SchwartzMap E ℂ) (r : ℕ) :
    iteratedDeriv r (pair (quad d) a) 0 = rawMoment (quad d) a r := by
  rw [iterated_pair (quad_continuous d) (quad_bound d)]
  simp [rawMoment, speed]

/-- The zeroth dual moment is the original amplitude at zero, by Fourier inversion. -/
theorem rawMoment_zero (Q : E → ℝ) (a : SchwartzMap E ℂ) :
    rawMoment Q (𝓕⁻ a) 0 = a 0 := by
  let g : SchwartzMap E ℂ := 𝓕⁻ a
  have hg : (𝓕 g : SchwartzMap E ℂ) = a := FourierTransform.fourier_fourierInv_eq a
  have h0 : (∫ x : E, g x) = (𝓕 g : SchwartzMap E ℂ) 0 := by
    change _ = (𝓕 (g : E → ℂ) : E → ℂ) 0
    rw [Real.fourier_eq']
    simp
  have hm : rawMoment Q g 0 = ∫ x : E, g x := by
    simp [rawMoment, speed]
  exact hm.trans (h0.trans (congrArg (fun u : SchwartzMap E ℂ => u 0) hg))

end HearingTetrahedra.StationaryPhase.DiagonalMoments
