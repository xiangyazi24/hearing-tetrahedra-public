import HearingTetrahedra.Wave.WedgeFrontPole.FrontCoordinates

/-!
# The front at an optical azimuth as a sum over the angular orders

The principal value over pairs of directions and one half of the optical wave are together the
sum over the angular orders of the optical sheet, minus the regular integral over broken lines
and directions of the other sheet.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

section General

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The sum of two bounded measurable functions with compact support. -/
theorem BoundedPiece.add {f g : X → ℂ} (hf : BoundedPiece f) (hg : BoundedPiece g) :
    BoundedPiece fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf.bounded
  obtain ⟨D, hD⟩ := hg.bounded
  obtain ⟨S, hS, h1⟩ := hf.compact
  obtain ⟨T, hT, h2⟩ := hg.compact
  refine ⟨hf.measurable.add hg.measurable,
    ⟨C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩, S ∪ T, hS.union hT,
      fun x hx => ?_⟩
  rw [h1 x fun h => hx (Or.inl h), h2 x fun h => hx (Or.inr h), add_zero]

/-- A multiple of a bounded measurable function with compact support. -/
theorem BoundedPiece.const_mul {f : X → ℂ} (hf : BoundedPiece f) (c : ℂ) :
    BoundedPiece fun x => c * f x := by
  obtain ⟨C, hC⟩ := hf.bounded
  obtain ⟨S, hS, h1⟩ := hf.compact
  refine ⟨hf.measurable.const_mul c, ⟨‖c‖ * C, fun x => ?_⟩, S, hS, fun x hx => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)
  · rw [h1 x hx, mul_zero]

end General

/-- The conditions on two points and on the cutoffs for the passage from pairs of directions
to broken lines at an optical azimuth. -/
structure ArmRegular (ν ψ φ τ ℓ e₀ : ℝ) (κ κ' : Direction → ℝ) (b : (Fin 3 → ℝ) → ℝ)
    (x y : Point) : Prop where
  /-- The relative azimuth is close to the optical one. -/
  azimuth : |(ψ - τ * φ) - (pairParam ψ φ τ x y).1.2.2.2| ≤ ℓ - e₀
  /-- The conditions for the optical sheet. -/
  optical : SheetRegular ψ φ τ κ b x y
  /-- The conditions for the other sheet. -/
  regular : SheetRegular ψ φ (-τ) κ' b x y
  /-- The integrand of the other sheet is continuous. -/
  continuous : ∀ K, Continuous (lineIntegrand ν ψ φ (-τ) κ' b K x y)

/-- The conditions on the cutoffs in the angles and in the directions. -/
structure ArmCutoffs (ν ψ φ τ ℓ e₀ : ℝ) (κ κ' : Direction → ℝ) (b : (Fin 3 → ℝ) → ℝ) :
    Prop where
  /-- The order is positive. -/
  pos : 0 < ν
  /-- The opening is not the quotient of a straight angle by an integer. -/
  sine : Real.sin (Real.pi * ν) ≠ 0
  /-- The optical azimuth is isolated. -/
  isolated : IsolatedOptical ν (ψ - τ * φ) ℓ
  /-- The number is a sign. -/
  sign : τ = 1 ∨ τ = -1
  /-- The angle cutoff of the optical sheet is smooth. -/
  smooth : ContDiff ℝ ∞ κ
  /-- The angle cutoff of the optical sheet has compact support. -/
  compact : HasCompactSupport κ
  /-- The support of the angle cutoff of the optical sheet. -/
  support : tsupport κ ⊆ opticalRegion e₀
  /-- The angle cutoff of the other sheet has compact support. -/
  compact' : HasCompactSupport κ'
  /-- The support of the angle cutoff of the other sheet. -/
  support' : ∀ q ∈ tsupport κ', |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1
  /-- The direction cutoff is smooth. -/
  cutoff_smooth : ContDiff ℝ ∞ b
  /-- The direction cutoff has compact support. -/
  cutoff_compact : HasCompactSupport b
  /-- The support of the direction cutoff. -/
  cutoff_support : tsupport b ⊆ radialRegion

variable {ν ψ φ τ ℓ e₀ : ℝ} {κ κ' : Direction → ℝ} {b : (Fin 3 → ℝ) → ℝ} {x y : Point}

/-- The opposite of a sign is a sign. -/
theorem neg_sign (h : τ = 1 ∨ τ = -1) : -τ = 1 ∨ -τ = -1 := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg 1)

/-- The averaged integrand of the other sheet. -/
def regularPiece (ν ψ φ τ : ℝ) (κ' : Direction → ℝ) (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point)
    (p : Direction) : ℂ :=
  (sheetIntegrand ν ψ φ (-τ) κ' b K x y p.1 p.2.1 p.2.2 +
    sheetIntegrand ν ψ φ (-τ) κ' b K x y p.1 (τ * p.2.2) (τ * p.2.1)) / 2

/-- The averaged integrand of the other sheet is bounded, and its integral is the integral
over broken lines and directions. -/
theorem ArmCutoffs.regularPiece (h : ArmCutoffs ν ψ φ τ ℓ e₀ κ κ' b)
    (hr : ArmRegular ν ψ φ τ ℓ e₀ κ κ' b x y) (K : ℝ) :
    BoundedPiece (regularPiece ν ψ φ τ κ' b K x y) ∧
      ∫ p, regularPiece ν ψ φ τ κ' b K x y p =
        directionPiece ν κ' (pairCutoff (-τ) b) (pairParam ψ φ (-τ) x y) K := by
  have hτ2 : τ * τ = 1 := by rcases h.sign with e | e <;> rw [e] <;> norm_num
  obtain ⟨c1, c2, c3⟩ := integral_sheet (neg_sign h.sign) h.compact' (hr.continuous K)
  let S : Direction → ℂ := fun p => sheetIntegrand ν ψ φ (-τ) κ' b K x y p.1 p.2.1 p.2.2
  let m : Direction → Direction := fun p => (p.1, τ * p.2.2, τ * p.2.1)
  have hm : Continuous m := by fun_prop
  have hmm (p : Direction) : m (m p) = p := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [m]
      linear_combination p.2.1 * hτ2
    · simp only [m]
      linear_combination p.2.2 * hτ2
  have hS : BoundedPiece S := BoundedPiece.of_continuous c1 c2
  have hS' : BoundedPiece fun p => S (m p) := hS.comp hm hm hmm
  have e (p : Direction) : WedgeFrontPole.regularPiece ν ψ φ τ κ' b K x y p =
      1 / 2 * (S p + S (m p)) := by
    simp only [WedgeFrontPole.regularPiece, S, m]
    ring
  rw [funext e]
  refine ⟨(hS.add hS').const_mul _, ?_⟩
  have h2 : ∫ p, S (m p) = ∫ p, S p := integral_exchange h.sign hS
  rw [integral_const_mul, integral_add hS.integrable hS'.integrable, h2, c3]
  ring

/-- The averaged integrand is bounded in the coordinates of a pair of longitudes. -/
theorem ArmCutoffs.angularPiece (h : ArmCutoffs ν ψ φ τ ℓ e₀ κ κ' b)
    (hr : ArmRegular ν ψ φ τ ℓ e₀ κ κ' b x y) (K : ℝ) :
    BoundedPiece (angularPiece τ ν ψ φ κ κ' b K x y) ∧
      ∫ p, angularPiece τ ν ψ φ κ κ' b K x y p =
        τ * ((∫ p, polePiece ν (ψ - τ * φ) τ (sheetWave ψ φ τ κ b K x y) p) - Complex.I *
          directionPiece ν κ' (pairCutoff (-τ) b) (pairParam ψ φ (-τ) x y) K) := by
  obtain ⟨a1, a2⟩ := contDiff_sheetWave (ψ := ψ) (φ := φ) h.sign h.smooth h.compact
    h.cutoff_smooth K x y
  have h1 := boundedPiece_pole h.pos h.sine h.isolated h.sign a1 a2 fun p hp =>
    sheetWave_eq_zero h.support hr.azimuth b K hp
  obtain ⟨h2, h3⟩ := h.regularPiece hr K
  have e (p : Direction) : WedgeFrontPole.angularPiece τ ν ψ φ κ κ' b K x y p =
      τ * (polePiece ν (ψ - τ * φ) τ (sheetWave ψ φ τ κ b K x y) p +
        -Complex.I * WedgeFrontPole.regularPiece ν ψ φ τ κ' b K x y p) := by
    rw [WedgeFrontPole.angularPiece, WedgeFrontPole.regularPiece]
    ring
  rw [funext e]
  refine ⟨(h1.add (h2.const_mul _)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add h1.integrable (h2.const_mul _).integrable,
    integral_const_mul, h3]
  ring

/-- The averaged integrand vanishes unless all angles are acute. -/
theorem ArmCutoffs.angularPiece_eq_zero (h : ArmCutoffs ν ψ φ τ ℓ e₀ κ κ' b)
    (hr : ArmRegular ν ψ φ τ ℓ e₀ κ κ' b x y) (K : ℝ) (θ α α' : ℝ)
    (hn : ¬(θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))) :
    WedgeFrontPole.angularPiece τ ν ψ φ κ κ' b K x y (θ, α, α') = 0 := by
  have hτ2 : τ * τ = 1 := by rcases h.sign with e | e <;> rw [e] <;> norm_num
  have hback (t : ℝ) (ht : τ * t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
      t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have h1 := (sign_mul_mem h.sign ht).1
    rwa [← mul_assoc, hτ2, one_mul] at h1
  have hn' : ¬(θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      τ * α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        τ * α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    fun h1 => hn ⟨h1.1, hback α h1.2.2, hback α' h1.2.1⟩
  have hκ : ∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1 :=
    fun q hq => ⟨(h.support hq).1, (h.support hq).2.1, (h.support hq).2.2.1⟩
  rw [WedgeFrontPole.angularPiece, polePiece]
  simp only
  rw [sheetWave_support h.sign hκ hr.optical θ α α' hn,
    sheetWave_support h.sign hκ hr.optical θ _ _ hn',
    sheetIntegrand_eq_zero (neg_sign h.sign) h.support' hr.regular θ α α' hn,
    sheetIntegrand_eq_zero (neg_sign h.sign) h.support' hr.regular θ _ _ hn']
  simp

/-- The principal value of the front kernel over broken lines and directions. -/
theorem ArmCutoffs.principalFront_eq (h : ArmCutoffs ν ψ φ τ ℓ e₀ κ κ' b)
    (hr : ArmRegular ν ψ φ τ ℓ e₀ κ κ' b x y) (K : ℝ) :
    principalFront τ ν ψ φ b K x y = ((K ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
      (τ * ((∫ p, polePiece ν (ψ - τ * φ) τ (sheetWave ψ φ τ κ b K x y) p) - Complex.I *
        directionPiece ν κ' (pairCutoff (-τ) b) (pairParam ψ φ (-τ) x y) K)) := by
  obtain ⟨h1, h2⟩ := h.angularPiece hr K
  have h3 := boundedPiece_averaged h.sign h.cutoff_smooth.continuous h.cutoff_compact
    h.cutoff_support hr.optical hr.regular h1
  rw [← h2]
  change _ * ∫ d, averagedIntegrand τ ν ψ φ b K x y d = _
  congr 1
  rw [h3.integral_sines fun d hd => averagedIntegrand_eq_zero h.sign h.cutoff_support K x y hd,
    h1.integral_iterated]
  have hz := h.angularPiece_eq_zero hr K
  rw [integral_eq_Ioo (a := -(Real.pi / 2)) (b := Real.pi / 2) fun θ hθ => ?_]
  · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    rw [integral_eq_Ioo (a := -(Real.pi / 2)) (b := Real.pi / 2) fun α hα => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
      rw [integral_eq_Ioo fun α' hα' => hz θ α α' fun h => hα' h.2.2]
      exact setIntegral_congr_fun measurableSet_Ioo fun α' hα' =>
        averagedIntegrand_sine h.sign hr.optical hr.regular hθ hα hα'
    · have h2 (α' : ℝ) := hz θ α α' fun h => hα h.2.1
      simp only [h2, integral_zero]
  · have h2 (α α' : ℝ) := hz θ α α' fun h => hθ h.1
    simp only [h2, integral_zero]

/-- The integrand of the half optical wave. -/
def opticalIntegrand (τ ψ φ : ℝ) (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point) (p : ℝ × ℝ) : ℂ :=
  wave K (frontPhase ψ φ x y ![p.1, p.2, τ * p.2]) *
    ((b ![p.1, p.2, τ * p.2] / radialCosine p.1 p.2 : ℝ) : ℂ)

/-- The direction on the hyperplane of the pole depends continuously on two coordinates. -/
theorem continuous_diagonal (τ : ℝ) :
    Continuous fun p : ℝ × ℝ => (![p.1, p.2, τ * p.2] : Fin 3 → ℝ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_const.mul continuous_snd

/-- The amplitude of the half optical wave is continuous with compact support. -/
theorem continuous_opticalAmplitude (τ : ℝ) {b : (Fin 3 → ℝ) → ℝ} (hb : Continuous b)
    (hc : HasCompactSupport b) (hs : tsupport b ⊆ radialRegion) :
    Continuous (fun p : ℝ × ℝ => b ![p.1, p.2, τ * p.2] / radialCosine p.1 p.2) ∧
      HasCompactSupport (fun p : ℝ × ℝ => b ![p.1, p.2, τ * p.2] / radialCosine p.1 p.2) := by
  have hm := continuous_diagonal τ
  have hr : Continuous fun p : ℝ × ℝ => radialCosine p.1 p.2 := by
    unfold radialCosine
    fun_prop
  constructor
  · refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : (![p.1, p.2, τ * p.2] : Fin 3 → ℝ) ∈ tsupport b
    · have h1 : radialCosine p.1 p.2 ≠ 0 := (Real.sqrt_pos.mpr (hs hp).1).ne'
      exact (hb.comp hm).continuousAt.div hr.continuousAt h1
    · have h1 := hm.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hp)
      have h2 : (fun p : ℝ × ℝ => b ![p.1, p.2, τ * p.2] / radialCosine p.1 p.2) =ᶠ[𝓝 p]
          fun _ => 0 := by
        filter_upwards [h1] with q hq
        rw [hq, Pi.zero_apply, zero_div]
      exact continuousAt_const.congr h2.symm
  · have h9 : Continuous fun d : Fin 3 → ℝ => (d 0, d 1) := by fun_prop
    refine HasCompactSupport.intro (hc.isCompact.image h9) fun p hp => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨_, h, rfl⟩, zero_div]

/-- The integrand of the half optical wave is continuous with compact support. -/
theorem ArmCutoffs.opticalIntegrand (h : ArmCutoffs ν ψ φ τ ℓ e₀ κ κ' b) (K : ℝ) (x y : Point) :
    BoundedPiece (opticalIntegrand τ ψ φ b K x y) := by
  obtain ⟨h1, h2⟩ := continuous_opticalAmplitude τ h.cutoff_smooth.continuous h.cutoff_compact
    h.cutoff_support
  have h3 : Continuous (frontPhase ψ φ x y) := by
    unfold frontPhase radialCosine
    fun_prop
  refine BoundedPiece.of_continuous (((contDiff_wave K).continuous.comp
    (h3.comp (continuous_diagonal τ))).mul (Complex.continuous_ofReal.comp h1)) ?_
  refine HasCompactSupport.intro h2.isCompact fun p hp => ?_
  have h4 := image_eq_zero_of_notMem_tsupport hp
  rw [WedgeFrontPole.opticalIntegrand, h4, Complex.ofReal_zero, mul_zero]

/-- The half optical wave in the coordinates of a pair of longitudes. -/
theorem ArmCutoffs.halfOptical_eq (h : ArmCutoffs ν ψ φ τ ℓ e₀ κ κ' b)
    (hr : ArmRegular ν ψ φ τ ℓ e₀ κ κ' b x y) (K : ℝ) :
    halfOptical τ ψ φ b K x y = ((K ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * (τ * (1 / 2 *
      ∫ w : ℝ × ℝ, sheetWave ψ φ τ κ b K x y (w.1, w.2, τ * w.2))) := by
  have hsin (t : ℝ) : Real.sin (τ * t) = τ * Real.sin t := by
    rcases h.sign with e | e
    · rw [e, one_mul, one_mul]
    · rw [e, neg_one_mul, neg_one_mul, Real.sin_neg]
  have hκ : ∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1 :=
    fun q hq => ⟨(h.support hq).1, (h.support hq).2.1, (h.support hq).2.2.1⟩
  have hmain : ∫ p, WedgeFrontPole.opticalIntegrand τ ψ φ b K x y p =
      ∫ w : ℝ × ℝ, sheetWave ψ φ τ κ b K x y (w.1, w.2, τ * w.2) := by
    obtain ⟨a1, a2⟩ := contDiff_sheetWave (ψ := ψ) (φ := φ) h.sign h.smooth h.compact
      h.cutoff_smooth K x y
    have k1 : Continuous fun w : ℝ × ℝ => ((w.1, w.2, τ * w.2) : Direction) := by fun_prop
    have k2 : Continuous fun p : Direction => (p.1, p.2.1) := by fun_prop
    have h2 := (BoundedPiece.of_continuous a1.continuous a2).comp k1 k2 fun _ => rfl
    have h3 : ∫ w : ℝ × ℝ, sheetWave ψ φ τ κ b K x y (w.1, w.2, τ * w.2) =
        ∫ θ : ℝ, ∫ α : ℝ, sheetWave ψ φ τ κ b K x y (θ, α, τ * α) :=
      integral_prod _ h2.integrable
    have hz (θ α : ℝ) (hn : ¬(θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))) :
        sheetWave ψ φ τ κ b K x y (θ, α, τ * α) = 0 :=
      sheetWave_support h.sign hκ hr.optical θ α _ fun h => hn ⟨h.1, h.2.1⟩
    rw [h3, (h.opticalIntegrand K x y).integral_sine_pair fun p hp => ?_]
    · rw [integral_eq_Ioo (a := -(Real.pi / 2)) (b := Real.pi / 2) fun θ hθ => ?_]
      · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
        rw [integral_eq_Ioo fun α hα => hz θ α fun h => hα h.2]
        refine setIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
        have p0 := Real.cos_pos_of_mem_Ioo hθ
        have p1 := Real.cos_pos_of_mem_Ioo hα
        have e1 : (![Real.sin θ, Real.cos θ * Real.sin α, τ * (Real.cos θ * Real.sin α)] :
            Fin 3 → ℝ) = sinePoint θ α (τ * α) := by
          rw [sinePoint, hsin, mul_left_comm]
        rw [sheetWave_eq hr.optical hθ hα (sign_mul_mem h.sign hα).1]
        simp only [WedgeFrontPole.opticalIntegrand]
        rw [e1, radialCosine_sine p0 p1, mul_left_comm, ← Complex.ofReal_mul]
        congr 2
        field_simp
      · have h2 (α : ℝ) := hz θ α fun h => hθ h.1
        simp only [h2, integral_zero]
    · have h4 : b ![p.1, p.2, τ * p.2] = 0 :=
        image_eq_zero_of_notMem_tsupport fun h5 => hp (h.cutoff_support h5).1
      rw [WedgeFrontPole.opticalIntegrand, h4, zero_div, Complex.ofReal_zero, mul_zero]
  change _ * ∫ p, WedgeFrontPole.opticalIntegrand τ ψ φ b K x y p = _
  rw [hmain]
  push_cast
  ring

/-- The front at an optical azimuth as a sum over the angular orders. -/
theorem ArmCutoffs.front_eq (h : ArmCutoffs ν ψ φ τ ℓ e₀ κ κ' b)
    (hr : ArmRegular ν ψ φ τ ℓ e₀ κ κ' b x y) (K : ℝ) :
    principalFront τ ν ψ φ b K x y + halfOptical τ ψ φ b K x y =
      τ * (((K ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * orderSum ν (pairParam ψ φ τ x y).1.2.2.2
        (fiberIntegral (phaseSlice κ (pairCutoff τ b) (pairParam ψ φ τ x y) K)) -
          Complex.I * ((K ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
            directionPiece ν κ' (pairCutoff (-τ) b) (pairParam ψ φ (-τ) x y) K) := by
  rw [h.principalFront_eq hr, h.halfOptical_eq hr, orderSum_sheet h.pos h.sine h.isolated h.sign
    h.smooth h.compact h.support h.cutoff_smooth K hr.azimuth]
  ring

end HearingTetrahedra.Wave.WedgeFrontPole
