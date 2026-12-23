import HearingTetrahedra.Wave.WedgeFrontKernel.SineCoordinates

/-!
# The two sheets of the front kernel over broken lines

The two longitudes of a pair of directions are replaced by the angle of a broken line and one
longitude relative to the first point. The front kernel becomes the difference of two integrals
over directions with the angular density.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The parameters of the broken line through two points for a sign `σ`: the radii, the
difference of the heights, the signed difference of the azimuths, and the azimuths
relative to the reference azimuths. -/
def pairParam (ψ φ σ : ℝ) (x y : Point) : DirectionParam :=
  ((‖planePart x‖, ‖planePart y‖, x 2 - y 2,
    Complex.arg (planePart x) - σ * Complex.arg (planePart y)),
      (Complex.arg (planePart x) - ψ, Complex.arg (planePart y) - φ))

/-- The direction cutoff in the coordinates of a broken line. -/
def pairCutoff (σ : ℝ) (b : (Fin 3 → ℝ) → ℝ) (z : DirectionParam × Direction) : ℝ :=
  b (sinePoint z.2.2.1 (z.1.2.1 + z.2.2.2) (z.1.2.2 + σ * (z.2.2.2 - z.2.1)))

/-- The pair of directions depends smoothly on its coordinates. -/
theorem contDiff_sinePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun z => sinePoint (f z) (g z) (h z) := by
  have c1 := Real.contDiff_sin.comp hf
  have c2 := Real.contDiff_cos.comp hf
  have c3 := Real.contDiff_sin.comp hg
  have c4 := Real.contDiff_sin.comp hh
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact c1
  · exact c2.mul c3
  · exact c2.mul c4

/-- The direction cutoff is smooth in the coordinates of a broken line. -/
theorem contDiff_pairCutoff (σ : ℝ) {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (pairCutoff σ b) := by
  have h1 : ContDiff ℝ ∞ fun z : DirectionParam × Direction => z.2.2.1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun z : DirectionParam × Direction => z.1.2.1 + z.2.2.2 := by fun_prop
  have h3 : ContDiff ℝ ∞ fun z : DirectionParam × Direction =>
      z.1.2.2 + σ * (z.2.2.2 - z.2.1) := by fun_prop
  have h := hb.comp (contDiff_sinePoint h1 h2 h3)
  exact h

/-- Integration over the angle of the broken line first. -/
theorem integral_direction_angle {D : Direction → ℂ} (hD : Continuous D)
    (hc : HasCompactSupport D) : ∫ q, D q = ∫ θ : ℝ, ∫ α : ℝ, ∫ v : ℝ, D (v, θ, α) := by
  have hi : Integrable D := hD.integrable_of_hasCompactSupport hc
  have h1 : ∫ q, D q = ∫ w : ℝ × ℝ, ∫ v : ℝ, D (v, w) := integral_prod_symm D hi
  have h2 : Integrable fun w : ℝ × ℝ => ∫ v : ℝ, D (v, w) := hi.integral_prod_right
  rw [h1]
  exact integral_prod (fun w : ℝ × ℝ => ∫ v : ℝ, D (v, w)) h2

/-- Translation and reflection in the second longitude. -/
theorem integral_longitude {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (g : ℝ → ℂ) (a α : ℝ) :
    ∫ v : ℝ, g (a + σ * (α - v)) = ∫ t, g t := by
  rcases hσ with rfl | rfl
  · rw [← integral_sub_left_eq_self g volume (a + α)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    congr 1
    ring
  · rw [← integral_add_left_eq_self g (a - α)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    congr 1
    ring

/-- An integral over the line of a function that vanishes off an open interval. -/
theorem integral_eq_Ioo {h : ℝ → ℂ} {a b : ℝ} (h0 : ∀ x, x ∉ Ioo a b → h x = 0) :
    ∫ x, h x = ∫ x in Ioo a b, h x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm

/-- The integrand over directions in the coordinates of a pair of longitudes. -/
def sheetIntegrand (ν ψ φ σ : ℝ) (κ : Direction → ℝ) (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point)
    (θ α α' : ℝ) : ℂ :=
  (κ ((α - (Complex.arg (planePart x) - ψ)) - σ * (α' - (Complex.arg (planePart y) - φ)), θ,
    α - (Complex.arg (planePart x) - ψ)) : ℂ) * frontSheet ν ψ φ σ b K x y θ α α'

/-- The integrand over directions agrees with a sheet after the change of coordinates. -/
theorem directionIntegrand_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ν ψ φ : ℝ) (κ : Direction → ℝ)
    (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point) (v θ α : ℝ) :
    wave K (linePhase (pairParam ψ φ σ x y, (v, θ, α))) *
      ((cutDensity ν κ (pairParam ψ φ σ x y).1 (v, θ, α) *
        pairCutoff σ b (pairParam ψ φ σ x y, (v, θ, α)) : ℝ) : ℂ) =
      sheetIntegrand ν ψ φ σ κ b K x y θ ((Complex.arg (planePart x) - ψ) + α)
        ((Complex.arg (planePart y) - φ) + σ * (α - v)) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e1 : (Complex.arg (planePart x) - ψ) + α - (Complex.arg (planePart x) - ψ) = α := by ring
  have e2 : (Complex.arg (planePart y) - φ) + σ * (α - v) - (Complex.arg (planePart y) - φ) =
      σ * (α - v) := by ring
  have e3 : α - σ * (σ * (α - v)) = v := by linear_combination -(α - v) * hσ2
  have e4 : Real.cos (σ * (α - v)) = Real.cos (α - v) := by
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have e5 : ψ + (Complex.arg (planePart x) - ψ + α) -
      σ * (φ + (Complex.arg (planePart y) - φ + σ * (α - v))) =
        Complex.arg (planePart x) - σ * Complex.arg (planePart y) + v := by
    linear_combination -(α - v) * hσ2
  rw [sheetIntegrand, frontSheet, e1, e2, e3, e4, e5]
  simp only [linePhase, directionPhase, cutDensity, pairCutoff, pairParam]
  push_cast
  ring

/-- The conditions on two points for the passage to the coordinates of a broken line. -/
structure SheetRegular (ψ φ σ : ℝ) (κ : Direction → ℝ) (b : (Fin 3 → ℝ) → ℝ) (x y : Point) :
    Prop where
  /-- The first azimuth is close to its reference value. -/
  first : |Complex.arg (planePart x) - ψ| < 1 / 2
  /-- The second azimuth is close to its reference value. -/
  second : |Complex.arg (planePart y) - φ| < 1 / 2
  /-- The angle cutoff is one where the direction cutoff does not vanish. -/
  one : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
    ∀ α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), b (sinePoint θ α α') ≠ 0 →
      κ ((α - (Complex.arg (planePart x) - ψ)) - σ * (α' - (Complex.arg (planePart y) - φ)), θ,
        α - (Complex.arg (planePart x) - ψ)) = 1

/-- The integrand over directions in the coordinates of a broken line. -/
def lineIntegrand (ν ψ φ σ : ℝ) (κ : Direction → ℝ) (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point)
    (q : Direction) : ℂ :=
  wave K (linePhase (pairParam ψ φ σ x y, q)) *
    ((cutDensity ν κ (pairParam ψ φ σ x y).1 q *
      pairCutoff σ b (pairParam ψ φ σ x y, q) : ℝ) : ℂ)

/-- The support of the integrand in the angles. -/
theorem sheetIntegrand_eq_zero {ν ψ φ σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {κ : Direction → ℝ}
    (hκ : ∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1)
    {b : (Fin 3 → ℝ) → ℝ} {K : ℝ} {x y : Point} (hreg : SheetRegular ψ φ σ κ b x y) (θ α α' : ℝ)
    (h : ¬(θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))) :
    sheetIntegrand ν ψ φ σ κ b K x y θ α α' = 0 := by
  have hπ := Real.pi_gt_three
  suffices hk : κ ((α - (Complex.arg (planePart x) - ψ)) -
      σ * (α' - (Complex.arg (planePart y) - φ)), θ, α - (Complex.arg (planePart x) - ψ)) = 0 by
    rw [sheetIntegrand, hk, Complex.ofReal_zero, zero_mul]
  refine image_eq_zero_of_notMem_tsupport fun hq => ?_
  apply h
  obtain ⟨k1, k2, k3⟩ := hκ _ hq
  have a1 := abs_lt.mp hreg.first
  have a2 := abs_lt.mp hreg.second
  have a3 := abs_lt.mp k2
  have a4 : |α' - (Complex.arg (planePart y) - φ)| < 1 := by
    have e : α - (Complex.arg (planePart x) - ψ) - (α - (Complex.arg (planePart x) - ψ) -
        σ * (α' - (Complex.arg (planePart y) - φ))) =
          σ * (α' - (Complex.arg (planePart y) - φ)) := by ring
    have k4 : |σ * (α' - (Complex.arg (planePart y) - φ))| < 1 := by
      rw [← e]
      exact k3
    rw [abs_mul] at k4
    rcases hσ with rfl | rfl
    · rwa [abs_one, one_mul] at k4
    · rwa [abs_neg, abs_one, one_mul] at k4
  have a5 := abs_lt.mp a4
  obtain ⟨b1, b2⟩ := a1
  obtain ⟨b3, b4⟩ := a2
  obtain ⟨b5, b6⟩ := a3
  obtain ⟨b7, b8⟩ := a5
  exact ⟨abs_lt.mp k1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- In the range of the angles the integrand is the sheet of the front kernel. -/
theorem sheetIntegrand_eq_sheet {ν ψ φ σ : ℝ} {κ : Direction → ℝ} {b : (Fin 3 → ℝ) → ℝ} {K : ℝ}
    {x y : Point} (hreg : SheetRegular ψ φ σ κ b x y) {θ α α' : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hα' : α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    frontSheet ν ψ φ σ b K x y θ α α' = sheetIntegrand ν ψ φ σ κ b K x y θ α α' := by
  by_cases hb : b (sinePoint θ α α') = 0
  · rw [sheetIntegrand, frontSheet, hb]
    simp
  · rw [sheetIntegrand, hreg.one θ hθ α hα α' hα' hb, Complex.ofReal_one, one_mul]

/-- The integral of a sheet over the angles. The integrand is continuous with compact
support. -/
theorem integral_sheet {ν ψ φ σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {κ : Direction → ℝ}
    (hc : HasCompactSupport κ) {b : (Fin 3 → ℝ) → ℝ} {K : ℝ} {x y : Point}
    (hcont : Continuous (lineIntegrand ν ψ φ σ κ b K x y)) :
    Continuous (fun q : Direction => sheetIntegrand ν ψ φ σ κ b K x y q.1 q.2.1 q.2.2) ∧
    HasCompactSupport (fun q : Direction => sheetIntegrand ν ψ φ σ κ b K x y q.1 q.2.1 q.2.2) ∧
    directionPiece ν κ (pairCutoff σ b) (pairParam ψ φ σ x y) K =
      ∫ q : Direction, sheetIntegrand ν ψ φ σ κ b K x y q.1 q.2.1 q.2.2 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let a := Complex.arg (planePart x) - ψ
  let a' := Complex.arg (planePart y) - φ
  have hzero : ∀ q, q ∉ tsupport κ → lineIntegrand ν ψ φ σ κ b K x y q = 0 := fun q hq => by
    rw [lineIntegrand, cutDensity, image_eq_zero_of_notMem_tsupport hq, zero_mul, zero_mul,
      Complex.ofReal_zero, mul_zero]
  have hsupp : HasCompactSupport (lineIntegrand ν ψ φ σ κ b K x y) :=
    HasCompactSupport.intro hc.isCompact hzero
  let m : Direction → Direction := fun q => ((q.2.1 - a) - σ * (q.2.2 - a'), q.1, q.2.1 - a)
  let n : Direction → Direction := fun q => (q.2.1, a + q.2.2, a' + σ * (q.2.2 - q.1))
  have hm : Continuous m := by fun_prop
  have hn : Continuous n := by fun_prop
  have hnm (q : Direction) : n (m q) = q := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [n, m]
      ring
    · simp only [n, m]
      linear_combination (q.2.2 - a') * hσ2
  have heq (q : Direction) : lineIntegrand ν ψ φ σ κ b K x y q =
      sheetIntegrand ν ψ φ σ κ b K x y (n q).1 (n q).2.1 (n q).2.2 :=
    directionIntegrand_eq hσ ν ψ φ κ b K x y q.1 q.2.1 q.2.2
  have heq' (q : Direction) : sheetIntegrand ν ψ φ σ κ b K x y q.1 q.2.1 q.2.2 =
      lineIntegrand ν ψ φ σ κ b K x y (m q) := by rw [heq, hnm]
  have h1 : Continuous fun q : Direction =>
      sheetIntegrand ν ψ φ σ κ b K x y q.1 q.2.1 q.2.2 := by
    simp only [heq']
    exact hcont.comp hm
  have h2 : HasCompactSupport fun q : Direction =>
      sheetIntegrand ν ψ φ σ κ b K x y q.1 q.2.1 q.2.2 := by
    refine HasCompactSupport.intro (hc.isCompact.image hn) fun q hq => ?_
    rw [heq']
    exact hzero _ fun h => hq ⟨m q, h, hnm q⟩
  refine ⟨h1, h2, ?_⟩
  change ∫ q, lineIntegrand ν ψ φ σ κ b K x y q = _
  rw [integral_direction_angle hcont hsupp, integral_direction h1 h2]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  beta_reduce
  rw [← integral_add_left_eq_self (fun α => ∫ α' : ℝ, sheetIntegrand ν ψ φ σ κ b K x y θ α α') a]
  refine integral_congr_ae (ae_of_all _ fun α => ?_)
  beta_reduce
  simp only [heq]
  exact integral_longitude hσ (fun t => sheetIntegrand ν ψ φ σ κ b K x y θ (a + α) t) a' α

/-- The front kernel as a difference of two integrals over broken lines and directions. -/
theorem frontKernel_eq {ν ψ φ : ℝ} {κ κ' : Direction → ℝ}
    (hκ : ∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1)
    (hκ' : ∀ q ∈ tsupport κ', |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1)
    (hc : HasCompactSupport κ) (hc' : HasCompactSupport κ') {b : (Fin 3 → ℝ) → ℝ}
    (hb : Continuous b) (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ frontRegion ν ψ φ) {K : ℝ}
    {x y : Point} (hreg : SheetRegular ψ φ 1 κ b x y) (hreg' : SheetRegular ψ φ (-1) κ' b x y)
    (hcont : Continuous (lineIntegrand ν ψ φ 1 κ b K x y))
    (hcont' : Continuous (lineIntegrand ν ψ φ (-1) κ' b K x y)) :
    frontKernel ν ψ φ b K x y = Complex.I * ((K ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
      (directionPiece ν κ (pairCutoff 1 b) (pairParam ψ φ 1 x y) K -
        directionPiece ν κ' (pairCutoff (-1) b) (pairParam ψ φ (-1) x y) K) := by
  obtain ⟨c1, s1, e1⟩ := integral_sheet (Or.inl rfl) hc hcont
  obtain ⟨c2, s2, e2⟩ := integral_sheet (Or.inr rfl) hc' hcont'
  let S : ℝ → ℝ → ℝ → ℂ := fun θ α α' => Complex.I * (sheetIntegrand ν ψ φ 1 κ b K x y θ α α' -
    sheetIntegrand ν ψ φ (-1) κ' b K x y θ α α')
  have hz (θ α α' : ℝ) (h : ¬(θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))) :
      S θ α α' = 0 := by
    simp only [S]
    rw [sheetIntegrand_eq_zero (Or.inl rfl) hκ hreg θ α α' h,
      sheetIntegrand_eq_zero (Or.inr rfl) hκ' hreg' θ α α' h, sub_zero, mul_zero]
  have hS : ∫ q : Direction, S q.1 q.2.1 q.2.2 = Complex.I *
      (directionPiece ν κ (pairCutoff 1 b) (pairParam ψ φ 1 x y) K -
        directionPiece ν κ' (pairCutoff (-1) b) (pairParam ψ φ (-1) x y) K) := by
    rw [e1, e2, ← integral_sub (c1.integrable_of_hasCompactSupport s1)
      (c2.integrable_of_hasCompactSupport s2), ← integral_const_mul]
  have hSc : Continuous fun q : Direction => S q.1 q.2.1 q.2.2 := continuous_const.mul (c1.sub c2)
  have hSs : HasCompactSupport fun q : Direction => S q.1 q.2.1 q.2.2 :=
    HasCompactSupport.intro (s1.isCompact.union s2.isCompact) fun q hq => by
      have h1 := image_eq_zero_of_notMem_tsupport fun h => hq (Or.inl h)
      have h2 := image_eq_zero_of_notMem_tsupport fun h => hq (Or.inr h)
      simp only [S]
      rw [h1, h2, sub_zero, mul_zero]
  have hmain : ∫ d, frontPiece ν ψ φ b K x y d = ∫ q : Direction, S q.1 q.2.1 q.2.2 := by
    rw [integral_frontPiece hb hbc hbs, integral_direction hSc hSs,
      integral_eq_Ioo (a := -(Real.pi / 2)) (b := Real.pi / 2) fun θ hθ => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      rw [integral_eq_Ioo (a := -(Real.pi / 2)) (b := Real.pi / 2) fun α hα => ?_]
      · refine setIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
        rw [integral_eq_Ioo fun α' hα' => hz θ α α' fun h => hα' h.2.2]
        refine setIntegral_congr_fun measurableSet_Ioo fun α' hα' => ?_
        rw [frontPiece_sine b K x y hθ hα hα', sheetIntegrand_eq_sheet hreg hθ hα hα',
          sheetIntegrand_eq_sheet hreg' hθ hα hα']
      · have h2 (α' : ℝ) : S θ α α' = 0 := hz θ α α' fun h => hα h.2.1
        simp only [h2, integral_zero]
    · have h2 (α α' : ℝ) : S θ α α' = 0 := hz θ α α' fun h => hθ h.1
      simp only [h2, integral_zero]
  change ((K ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ d, frontPiece ν ψ φ b K x y d = _
  rw [hmain, hS]
  ring

end HearingTetrahedra.Wave.WedgeFrontKernel
