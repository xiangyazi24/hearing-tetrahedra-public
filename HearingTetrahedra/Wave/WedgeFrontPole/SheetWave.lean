import HearingTetrahedra.Wave.WedgeFrontPole.PoleIntegral
import HearingTetrahedra.Wave.WedgeFrontPole.OrderComparison

/-!
# The optical sheet in the coordinates of a pair of longitudes

The angle of a broken line and one longitude are replaced by the two longitudes of a pair of
directions. The sum over the angular orders of the optical sheet is one half of its value on the
hyperplane of the pole, plus the principal value.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The angles of a broken line as a function of a pair of directions. -/
def lineAngles (ψ φ σ : ℝ) (x y : Point) (p : Direction) : Direction :=
  ((p.2.1 - (Complex.arg (planePart x) - ψ)) - σ * (p.2.2 - (Complex.arg (planePart y) - φ)), p.1,
    p.2.1 - (Complex.arg (planePart x) - ψ))

/-- The plane waves with the cutoffs in the coordinates of a pair of longitudes, without the
angular kernel. -/
def sheetWave (ψ φ σ : ℝ) (κ : Direction → ℝ) (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point)
    (p : Direction) : ℂ :=
  (κ (lineAngles ψ φ σ x y p) : ℂ) * (wave K (Real.cos p.1 *
    (‖planePart x‖ * Real.cos (p.2.1 - (Complex.arg (planePart x) - ψ)) +
      ‖planePart y‖ * Real.cos (p.2.2 - (Complex.arg (planePart y) - φ))) +
        (x 2 - y 2) * Real.sin p.1) *
          ((Real.cos p.1 * b (sinePoint p.1 p.2.1 p.2.2) : ℝ) : ℂ))

/-- The integrand over directions is the angular kernel times the plane waves. -/
theorem sheetIntegrand_eq_mul (ν ψ φ σ : ℝ) (κ : Direction → ℝ) (b : (Fin 3 → ℝ) → ℝ) (K : ℝ)
    (x y : Point) (θ α α' : ℝ) : sheetIntegrand ν ψ φ σ κ b K x y θ α α' =
      (angularKernel ν (ψ + α - σ * (φ + α')) : ℂ) * sheetWave ψ φ σ κ b K x y (θ, α, α') := by
  rw [sheetIntegrand, frontSheet, sheetWave, lineAngles]
  push_cast
  ring

/-- The oscillation over the directions in the coordinates of a pair of longitudes. -/
theorem phaseSlice_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ψ φ : ℝ) (κ : Direction → ℝ)
    (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point) (v θ α : ℝ) :
    phaseSlice κ (pairCutoff σ b) (pairParam ψ φ σ x y) K (v, θ, α) =
      sheetWave ψ φ σ κ b K x y (θ, (Complex.arg (planePart x) - ψ) + α,
        (Complex.arg (planePart y) - φ) + σ * (α - v)) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e1 : (Complex.arg (planePart x) - ψ) + α - (Complex.arg (planePart x) - ψ) = α := by ring
  have e2 : (Complex.arg (planePart y) - φ) + σ * (α - v) - (Complex.arg (planePart y) - φ) =
      σ * (α - v) := by ring
  have e3 : α - σ * (σ * (α - v)) = v := by linear_combination -(α - v) * hσ2
  have e4 : Real.cos (σ * (α - v)) = Real.cos (α - v) := by
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  simp only [sheetWave, lineAngles]
  rw [e1, e2, e3, e4]
  simp only [phaseSlice, linePhase, directionPhase, pairCutoff, pairParam]
  push_cast
  ring

/-- The plane waves with the cutoffs are smooth with compact support. -/
theorem contDiff_sheetWave {ψ φ σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {κ : Direction → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (K : ℝ) (x y : Point) :
    ContDiff ℝ ∞ (sheetWave ψ φ σ κ b K x y) ∧ HasCompactSupport (sheetWave ψ φ σ κ b K x y) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let n : Direction → Direction := fun q => (q.2.1, (Complex.arg (planePart x) - ψ) + q.2.2,
    (Complex.arg (planePart y) - φ) + σ * (q.2.2 - q.1))
  have hn : Continuous n := by fun_prop
  have hm : ContDiff ℝ ∞ (lineAngles ψ φ σ x y) := by
    unfold lineAngles
    fun_prop
  have hnm (p : Direction) : n (lineAngles ψ φ σ x y p) = p := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [n, lineAngles]
      ring
    · simp only [n, lineAngles]
      linear_combination (p.2.2 - (Complex.arg (planePart y) - φ)) * hσ2
  have h1 (p : Direction) : sheetWave ψ φ σ κ b K x y p =
      phaseSlice κ (pairCutoff σ b) (pairParam ψ φ σ x y) K (lineAngles ψ φ σ x y p) := by
    have h2 := phaseSlice_eq hσ ψ φ κ b K x y (lineAngles ψ φ σ x y p).1
      (lineAngles ψ φ σ x y p).2.1 (lineAngles ψ φ σ x y p).2.2
    refine Eq.trans ?_ h2.symm
    exact congrArg _ (hnm p).symm
  obtain ⟨a1, -⟩ := contDiff_phaseSlice hκ hc (contDiff_pairCutoff σ hb) (pairParam ψ φ σ x y) K
  constructor
  · rw [funext h1]
    exact a1.comp hm
  · refine HasCompactSupport.intro (hc.isCompact.image hn) fun p hp => ?_
    rw [sheetWave, image_eq_zero_of_notMem_tsupport fun h => hp ⟨_, h, hnm p⟩,
      Complex.ofReal_zero, zero_mul]

/-- The plane waves with the cutoffs vanish away from the hyperplane of the pole. -/
theorem sheetWave_eq_zero {ψ φ τ : ℝ} {κ : Direction → ℝ} {e₀ ℓ : ℝ}
    (hs : tsupport κ ⊆ opticalRegion e₀) {x y : Point}
    (hz : |(ψ - τ * φ) - (pairParam ψ φ τ x y).1.2.2.2| ≤ ℓ - e₀) (b : (Fin 3 → ℝ) → ℝ) (K : ℝ)
    {p : Direction} (hp : ℓ < |p.2.1 - τ * p.2.2|) : sheetWave ψ φ τ κ b K x y p = 0 := by
  suffices hk : κ (lineAngles ψ φ τ x y p) = 0 by
    rw [sheetWave, hk, Complex.ofReal_zero, zero_mul]
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h1 : |(lineAngles ψ φ τ x y p).1| < e₀ := (hs h).2.2.2
  have h2 : p.2.1 - τ * p.2.2 = (lineAngles ψ φ τ x y p).1 -
      ((ψ - τ * φ) - (pairParam ψ φ τ x y).1.2.2.2) := by
    simp only [lineAngles, pairParam]
    ring
  rw [h2] at hp
  have h3 := abs_sub (lineAngles ψ φ τ x y p).1 ((ψ - τ * φ) - (pairParam ψ φ τ x y).1.2.2.2)
  linarith

/-- The sum over the angular orders of the optical sheet. -/
theorem orderSum_sheet {ν ψ φ τ ℓ e₀ : ℝ} (hν : 0 < ν) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (hopt : IsolatedOptical ν (ψ - τ * φ) ℓ) (hτ : τ = 1 ∨ τ = -1) {κ : Direction → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (hs : tsupport κ ⊆ opticalRegion e₀)
    {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b) (K : ℝ) {x y : Point}
    (hz : |(ψ - τ * φ) - (pairParam ψ φ τ x y).1.2.2.2| ≤ ℓ - e₀) :
    orderSum ν (pairParam ψ φ τ x y).1.2.2.2
      (fiberIntegral (phaseSlice κ (pairCutoff τ b) (pairParam ψ φ τ x y) K)) =
        1 / 2 * (∫ w : ℝ × ℝ, sheetWave ψ φ τ κ b K x y (w.1, w.2, τ * w.2)) +
          ∫ p, polePiece ν (ψ - τ * φ) τ (sheetWave ψ φ τ κ b K x y) p := by
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨a1, b1⟩ := contDiff_phaseSlice hκ hc (contDiff_pairCutoff τ hb)
    (pairParam ψ φ τ x y) K
  obtain ⟨a2, b2⟩ := contDiff_fiberIntegral a1 b1
  obtain ⟨a3, b3⟩ := contDiff_sheetWave (ψ := ψ) (φ := φ) hτ hκ hc hb K x y
  have h0 : ∀ p : Direction, ℓ < |p.2.1 - τ * p.2.2| → sheetWave ψ φ τ κ b K x y p = 0 :=
    fun p hp => sheetWave_eq_zero hs hz b K hp
  have hf (q : ℝ) : fiberIntegral (phaseSlice κ (pairCutoff τ b) (pairParam ψ φ τ x y) K)
      ((ψ - τ * φ) - (pairParam ψ φ τ x y).1.2.2.2 + q) =
        ∫ w : ℝ × ℝ, sheetWave ψ φ τ κ b K x y (w.1, w.2, τ * (w.2 - q)) := by
    rw [fiberIntegral, ← integral_add_right_eq_self
      (fun w : ℝ × ℝ => sheetWave ψ φ τ κ b K x y (w.1, w.2, τ * (w.2 - q)))
        ((0 : ℝ), Complex.arg (planePart x) - ψ)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have h1 := phaseSlice_eq hτ ψ φ κ b K x y
      ((ψ - τ * φ) - (pairParam ψ φ τ x y).1.2.2.2 + q) w.1 w.2
    refine h1.trans (congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact (add_zero _).symm
    · exact add_comm _ _
    · simp only [pairParam, Prod.snd_add]
      linear_combination -(Complex.arg (planePart y) - φ) * hτ2
  have h1 := hopt.orderSum_eq hν hsin (pairParam ψ φ τ x y).1.2.2.2 a2 b2 fun q hq => by
    rw [hf]
    have h2 (w : ℝ × ℝ) : sheetWave ψ φ τ κ b K x y (w.1, w.2, τ * (w.2 - q)) = 0 := by
      refine h0 _ ?_
      have e : w.2 - τ * (τ * (w.2 - q)) = q := by linear_combination -(w.2 - q) * hτ2
      simp only
      rwa [e]
    simp only [h2, integral_zero]
  have h3 := hf 0
  simp only [add_zero, sub_zero] at h3
  simp only [hf] at h1
  rw [h1, h3, integral_pole hν hsin hopt hτ a3 b3 h0]

/-- The plane waves with the cutoffs vanish unless all angles are acute. -/
theorem sheetWave_support {ψ φ σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {κ : Direction → ℝ}
    (hκ : ∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1)
    {b : (Fin 3 → ℝ) → ℝ} {K : ℝ} {x y : Point} (hreg : SheetRegular ψ φ σ κ b x y) (θ α α' : ℝ)
    (h : ¬(θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))) : sheetWave ψ φ σ κ b K x y (θ, α, α') = 0 := by
  have hπ := Real.pi_gt_three
  suffices hk : κ (lineAngles ψ φ σ x y (θ, α, α')) = 0 by
    rw [sheetWave, hk, Complex.ofReal_zero, zero_mul]
  refine image_eq_zero_of_notMem_tsupport fun hq => ?_
  apply h
  obtain ⟨k1, k2, k3⟩ := hκ _ hq
  simp only [lineAngles] at k1 k2 k3
  have a4 : |α' - (Complex.arg (planePart y) - φ)| < 1 := by
    have e : α - (Complex.arg (planePart x) - ψ) - (α - (Complex.arg (planePart x) - ψ) -
        σ * (α' - (Complex.arg (planePart y) - φ))) =
          σ * (α' - (Complex.arg (planePart y) - φ)) := by ring
    rw [e, abs_mul] at k3
    rcases hσ with rfl | rfl
    · rwa [abs_one, one_mul] at k3
    · rwa [abs_neg, abs_one, one_mul] at k3
  obtain ⟨b1, b2⟩ := abs_lt.mp hreg.first
  obtain ⟨b3, b4⟩ := abs_lt.mp hreg.second
  obtain ⟨b5, b6⟩ := abs_lt.mp k2
  obtain ⟨b7, b8⟩ := abs_lt.mp a4
  exact ⟨abs_lt.mp k1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- In the range of the angles the angle cutoff may be dropped. -/
theorem sheetWave_eq {ψ φ σ : ℝ} {κ : Direction → ℝ} {b : (Fin 3 → ℝ) → ℝ} {K : ℝ}
    {x y : Point} (hreg : SheetRegular ψ φ σ κ b x y) {θ α α' : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hα' : α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    sheetWave ψ φ σ κ b K x y (θ, α, α') =
      wave K (frontPhase ψ φ x y (sinePoint θ α α')) *
        ((Real.cos θ * b (sinePoint θ α α') : ℝ) : ℂ) := by
  rw [frontPhase_sine ψ φ x y (Real.cos_pos_of_mem_Ioo hθ) (Real.cos_pos_of_mem_Ioo hα)
    (Real.cos_pos_of_mem_Ioo hα')]
  by_cases hb : b (sinePoint θ α α') = 0
  · simp only [sheetWave, hb, mul_zero, Complex.ofReal_zero]
  · rw [sheetWave, lineAngles, hreg.one θ hθ α hα α' hα' hb, Complex.ofReal_one, one_mul]

end HearingTetrahedra.Wave.WedgeFrontPole
