import HearingTetrahedra.Wave.RowEvaluation.PoleLayers

/-!
# The part of a front near its pole

The paired density of the principal value is bounded, with a constant of the size of the
frequency. Hence the part within the distance `ε` of the pole is of the size `ε` times the
frequency.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {τ : ℝ} {ν : Dir → Point} {M : Point × Dir → ℝ} {n : Dir → ℂ} {a : Dir} {ρ : ℝ}

/-- A smooth function is Lipschitz on a compact convex set. -/
theorem exists_lipschitz_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) {S : Set E}
    (hS : IsCompact S) (hc : Convex ℝ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ y ∈ S, ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx y hy => ?_⟩
  exact hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hf.differentiable (by simp)) z) (fun z hz => (hC z hz).trans (le_max_left _ _))
      hx hy

/-- The oscillation is Lipschitz with the frequency as constant. -/
theorem norm_wave_sub_le {k : ℝ} (hk : 0 ≤ k) (s t : ℝ) : ‖wave k t - wave k s‖ ≤ k * |t - s| := by
  have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := wave k)
    (f' := fun t => Complex.I * k * wave k t) (C := k) (x := s) (y := t)
    (fun u _ => (hasDerivAt_wave k u).hasDerivWithinAt) (fun u _ => by
      rw [norm_mul, norm_mul, norm_wave, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hk, one_mul, mul_one]) (mem_univ s) (mem_univ t)
  simpa [Real.norm_eq_abs] using h1

/-- The reflection at the pole moves a direction by the distance from the hyperplane. -/
theorem norm_sub_reflection {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (d : Dir) :
    ‖d - poleReflection τ d‖ ≤ |poleCoord τ d| := by
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  fin_cases i
  · simp [poleReflection]
  · simp [poleReflection, poleCoord]
  · rcases hτ with rfl | rfl
    · change |d 2 - 1 * d 1| ≤ |d 1 - 1 * d 2|
      rw [one_mul, one_mul, abs_sub_comm]
    · change |d 2 - -1 * d 1| ≤ |d 1 - -1 * d 2|
      refine le_of_eq ?_
      congr 1
      ring

/-- The reflection at the pole maps a ball about a point of the hyperplane to itself. -/
theorem reflection_mem {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (ha : poleCoord τ a = 0) {d : Dir}
    (hd : poleReflection τ d ∈ Metric.closedBall a ρ) : d ∈ Metric.closedBall a ρ := by
  rw [Metric.mem_closedBall] at hd ⊢
  have hρ : 0 ≤ ρ := dist_nonneg.trans hd
  have h1 (i : Fin 3) := (dist_le_pi_dist (poleReflection τ d) a i).trans hd
  have h2 := h1 0
  have h3 := h1 1
  have h4 := h1 2
  simp only [Real.dist_eq, poleReflection, Matrix.cons_val, abs_le] at h2 h3 h4
  rw [dist_pi_le_iff hρ]
  intro i
  rw [Real.dist_eq, abs_le]
  rcases hτ with rfl | rfl <;> simp only [poleCoord] at ha <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;> linarith [h2.1, h2.2,
      h3.1, h3.2, h4.1, h4.2]

/-- The coordinate across the hyperplane on the ball. -/
theorem poleCoord_le {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (ha : poleCoord τ a = 0) {d : Dir}
    (hd : d ∈ Metric.closedBall a ρ) : |poleCoord τ d| ≤ 2 * ρ := by
  rw [Metric.mem_closedBall] at hd
  have h1 (i : Fin 3) := (dist_le_pi_dist d a i).trans hd
  have h3 := h1 1
  have h4 := h1 2
  simp only [Real.dist_eq, abs_le] at h3 h4
  rw [abs_le]
  rcases hτ with rfl | rfl <;> simp only [poleCoord] at ha ⊢ <;> constructor <;> linarith [h3.1,
    h3.2, h4.1, h4.2]

/-- The density without the pole vanishes outside the ball. -/
theorem numer_eq_zero (hs : tsupport n ⊆ Metric.closedBall a ρ) {d : Dir}
    (hd : d ∉ Metric.closedBall a ρ) : n d = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hd (hs h)

/-- **The paired density is bounded.** -/
theorem exists_pair_bound (hτ : τ = 1 ∨ τ = -1) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    (hn : ContDiff ℝ ∞ n) (ha : poleCoord τ a = 0) (hs : tsupport n ⊆ Metric.closedBall a ρ)
    (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k → ∀ z y : Point, ‖z‖ ≤ B → ‖y‖ ≤ B → ∀ d,
      ‖poleTerm τ ν M n k z y d + poleTerm τ ν M n k z y (poleReflection τ d)‖ ≤ C * k := by
  let K : Set Dir := Metric.closedBall a ρ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKc : Convex ℝ K := convex_closedBall _ _
  let S : Set ((Point × Point) × Dir) := Metric.closedBall 0 B ×ˢ K
  obtain ⟨C₁, hC₁, h1⟩ := exists_lipschitz_bound (contDiff_dirPhase hν hM) (S := S)
    ((isCompact_closedBall _ _).prod hK) ((convex_closedBall _ _).prod hKc)
  obtain ⟨C₂, hC₂, h2⟩ := exists_lipschitz_bound hn hK hKc
  obtain ⟨C₃, hC₃⟩ := hn.continuous.bounded_above_of_compact_support
    ((isCompact_closedBall a ρ).of_isClosed_subset (isClosed_tsupport _) hs)
  have hC₃0 : 0 ≤ C₃ := (norm_nonneg _).trans (hC₃ 0)
  refine ⟨C₁ * C₃ + C₂, by positivity, fun k hk z y hz hy d => ?_⟩
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  let w := poleCoord τ d
  let d' := poleReflection τ d
  let u : Dir → ℂ := fun d => wave k (dirPhase ν M y z d) * n d
  have h3 : poleTerm τ ν M n k z y d + poleTerm τ ν M n k z y d' = (u d - u d') / (w : ℂ) := by
    simp only [poleTerm, d', poleCoord_reflection hτ, u, w]
    push_cast
    ring
  have hinv : poleReflection τ d' = d := by
    funext i
    rcases hτ with rfl | rfl <;> fin_cases i <;> simp [d', poleReflection]
  have hu : ‖u d - u d'‖ ≤ (C₁ * C₃ + C₂) * k * |w| := by
    by_cases hd : d ∈ K
    · have hd' : d' ∈ K := reflection_mem hτ ha (by rw [hinv]; exact hd)
      have h4 : ‖d - d'‖ ≤ |w| := norm_sub_reflection hτ d
      have hp : (y, z) ∈ Metric.closedBall (0 : Point × Point) B := by
        rw [mem_closedBall_zero_iff, Prod.norm_def]
        exact max_le hy hz
      have h5 := h1 ((y, z), d') ⟨hp, hd'⟩ ((y, z), d) ⟨hp, hd⟩
      have h6 : ‖((y, z), d) - ((y, z), d')‖ = ‖d - d'‖ := by
        rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      rw [h6, Real.norm_eq_abs] at h5
      have h7 := norm_wave_sub_le hk0 (dirPhase ν M y z d') (dirPhase ν M y z d)
      have h8 : u d - u d' = (wave k (dirPhase ν M y z d) - wave k (dirPhase ν M y z d')) * n d +
          wave k (dirPhase ν M y z d') * (n d - n d') := by
        simp only [u]
        ring
      rw [h8]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_wave, one_mul]
      have h9 : ‖wave k (dirPhase ν M y z d) - wave k (dirPhase ν M y z d')‖ ≤ k * (C₁ * |w|) :=
        h7.trans (mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h4 hC₁)) hk0)
      have h10 : ‖n d - n d'‖ ≤ C₂ * |w| * k := (h2 d' hd' d hd).trans
        ((mul_le_mul_of_nonneg_left h4 hC₂).trans (le_mul_of_one_le_right (by positivity) hk))
      refine (add_le_add (mul_le_mul h9 (hC₃ d) (norm_nonneg _) (by positivity)) h10).trans_eq ?_
      ring
    · have hd' : d' ∉ K := fun h => hd (reflection_mem hτ ha h)
      simp only [u, numer_eq_zero hs hd, numer_eq_zero hs hd', mul_zero, sub_zero, norm_zero]
      positivity
  rw [h3, norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_of_le_mul₀ (abs_nonneg _) (by positivity) hu

/-- The part of a front with a pole within the distance `ε` of the hyperplane. -/
def nearPole (τ : ℝ) (ν : Dir → Point) (M : Point × Dir → ℝ) (n : Dir → ℂ) (χ : ℝ → ℝ)
    (ε k : ℝ) (z y : Point) : ℂ :=
  ∫ d, (poleTerm τ ν M n k z y d + poleTerm τ ν M n k z y (poleReflection τ d)) / 2 *
    (χ (poleCoord τ d / ε) : ℂ)

/-- The paired density vanishes outside the ball. -/
theorem pair_eq_zero (hτ : τ = 1 ∨ τ = -1) (ha : poleCoord τ a = 0)
    (hs : tsupport n ⊆ Metric.closedBall a ρ) (k : ℝ) (z y : Point) {d : Dir}
    (hd : d ∉ Metric.closedBall a ρ) :
    poleTerm τ ν M n k z y d + poleTerm τ ν M n k z y (poleReflection τ d) = 0 := by
  have h1 := numer_eq_zero hs hd
  have h2 := numer_eq_zero hs fun h => hd (reflection_mem hτ ha h)
  simp [poleTerm, h1, h2]

/-- **The part near the pole is small.** -/
theorem exists_nearPole_bound (hτ : τ = 1 ∨ τ = -1) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    (hn : ContDiff ℝ ∞ n) (ha : poleCoord τ a = 0) (hs : tsupport n ⊆ Metric.closedBall a ρ)
    {χ : ℝ → ℝ} (hχ : LineCutoff χ) (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ε : ℝ, 1 ≤ k → 0 < ε →
      ∀ z y : Point, ‖z‖ ≤ B → ‖y‖ ≤ B → ‖nearPole τ ν M n χ ε k z y‖ ≤ C * k * ε := by
  obtain ⟨C, hC, h1⟩ := exists_pair_bound hτ hν hM hn ha hs B
  refine ⟨C * volume.real (poleBox a ρ), by positivity, fun k ε hk hε z y hz hy => ?_⟩
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  let F : Dir → ℂ := fun d => (poleTerm τ ν M n k z y d +
    poleTerm τ ν M n k z y (poleReflection τ d)) / 2 * (χ (poleCoord τ d / ε) : ℂ)
  have h2 (d : Dir) : ‖F d‖ ≤ C * k := by
    simp only [F]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ.bound _).1,
      Complex.norm_ofNat]
    have h3 := h1 k hk z y hz hy d
    have h4 := (hχ.bound (poleCoord τ d / ε)).2
    have h5 := (hχ.bound (poleCoord τ d / ε)).1
    calc _ ≤ C * k / 2 * 1 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hC hk0]
  have h3 (d : Dir) (hd : d ∉ poleBox a ρ) : F (poleChart τ ε d) = 0 := by
    by_cases h4 : poleChart τ ε d ∈ Metric.closedBall a ρ
    · rw [Metric.mem_closedBall] at h4
      have h5 (i : Fin 3) := (dist_le_pi_dist (poleChart τ ε d) a i).trans h4
      have h6 : 4 < |d 2| := not_le.mp fun h => hd ⟨h5 0, h5 1, h⟩
      simp only [F]
      rw [poleCoord_chart hτ, mul_div_cancel_left₀ _ hε.ne', hχ.zero _ (by linarith),
        Complex.ofReal_zero, mul_zero]
    · simp only [F]
      rw [pair_eq_zero hτ ha hs k z y h4, zero_div, zero_mul]
  change ‖∫ d, F d‖ ≤ _
  rw [integral_poleChart hτ hε, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h3]
  have h4 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := poleBox a ρ)
    (f := fun d => F (poleChart τ ε d)) (C := C * k) (isCompact_poleBox a ρ).measure_lt_top
      fun d _ => h2 _
  refine (mul_le_mul_of_nonneg_left h4 hε.le).trans_eq ?_
  ring

end HearingTetrahedra.Wave.RowEvaluation
