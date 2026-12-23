import HearingTetrahedra.Wave.RowEvaluation.FrontPole
import HearingTetrahedra.Wave.WedgeFrontPole.SheetWave

/-!
# The front at an optical azimuth in spherical coordinates

In spherical coordinates the averaged integrand of the front is bounded. The principal value and
one half of the optical wave are together the sum over the angular orders of the optical sheet
and the regular integral of the other sheet.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The pairs of directions with positive radial components. -/
def radialRegion : Set (Fin 3 → ℝ) :=
  {d | 0 < 1 - d 0 ^ 2 - d 1 ^ 2 ∧ 0 < 1 - d 0 ^ 2 - d 2 ^ 2}

/-- Every pair of directions with positive radial components has acute angles. -/
theorem exists_angles {d : Fin 3 → ℝ} (h : d ∈ radialRegion) :
    ∃ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ∃ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ∃ α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), sinePoint θ α α' = d := by
  obtain ⟨h1, h2⟩ := h
  have key (s c : ℝ) (hc : 0 < c) (hs : s ^ 2 < c ^ 2) :
      ∃ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), c * Real.sin α = s := by
    have h3 := abs_lt.mp (abs_lt_of_sq_lt_sq hs hc.le)
    have h4 : -1 < s / c := by rw [lt_div_iff₀ hc]; linarith
    have h5 : s / c < 1 := by rw [div_lt_one hc]; linarith
    refine ⟨Real.arcsin (s / c), ⟨Real.neg_pi_div_two_lt_arcsin.mpr h4,
      Real.arcsin_lt_pi_div_two.mpr h5⟩, ?_⟩
    rw [Real.sin_arcsin h4.le h5.le]
    field_simp
  obtain ⟨θ, hθ, e0⟩ := key (d 0) 1 one_pos (by nlinarith [sq_nonneg (d 1)])
  rw [one_mul] at e0
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  have hsq := Real.sin_sq_add_cos_sq θ
  rw [e0] at hsq
  obtain ⟨α, hα, e1⟩ := key (d 1) (Real.cos θ) hcos (by linarith)
  obtain ⟨α', hα', e2⟩ := key (d 2) (Real.cos θ) hcos (by linarith)
  refine ⟨θ, hθ, α, hα, α', hα', funext fun i => ?_⟩
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- The Jacobian of the spherical coordinates. -/
def sineJacobian (d : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (1 - d 0 ^ 2) * radialCosine (d 0) (d 1) * radialCosine (d 0) (d 2)

/-- The Jacobian in spherical coordinates. -/
theorem sineJacobian_sine {θ α α' : ℝ} (hθ : 0 < Real.cos θ) (hα : 0 < Real.cos α)
    (hα' : 0 < Real.cos α') : sineJacobian (sinePoint θ α α') =
      Real.cos θ * (Real.cos θ * Real.cos α) * (Real.cos θ * Real.cos α') := by
  have e0 : sinePoint θ α α' 0 = Real.sin θ := rfl
  have e1 : sinePoint θ α α' 1 = Real.cos θ * Real.sin α := rfl
  have e2 : sinePoint θ α α' 2 = Real.cos θ * Real.sin α' := rfl
  have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [sineJacobian, e0, e1, e2, radialCosine_sine hθ hα, radialCosine_sine hθ hα', h1,
    Real.sqrt_sq hθ.le]

/-- The reflection of a pair of directions in spherical coordinates. -/
theorem poleReflection_sine {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (θ α α' : ℝ) :
    poleReflection τ (sinePoint θ α α') = sinePoint θ (τ * α') (τ * α) := by
  have h (t : ℝ) : Real.sin (τ * t) = τ * Real.sin t := by
    rcases hτ with rfl | rfl
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.sin_neg]
  have e0 : sinePoint θ α α' 0 = Real.sin θ := rfl
  have e1 : sinePoint θ α α' 1 = Real.cos θ * Real.sin α := rfl
  have e2 : sinePoint θ α α' 2 = Real.cos θ * Real.sin α' := rfl
  rw [poleReflection, e0, e1, e2, sinePoint, h, h, mul_left_comm, mul_left_comm τ]

/-- The averaged integrand of the front. -/
def averagedIntegrand (τ ν ψ φ : ℝ) (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point)
    (d : Fin 3 → ℝ) : ℂ :=
  (frontIntegrand ν ψ φ b K x y d + frontIntegrand ν ψ φ b K x y (poleReflection τ d)) / 2

/-- The averaged integrand in the coordinates of a pair of longitudes. -/
def angularPiece (τ ν ψ φ : ℝ) (κ κ' : Direction → ℝ) (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point)
    (p : Direction) : ℂ :=
  τ * (polePiece ν (ψ - τ * φ) τ (sheetWave ψ φ τ κ b K x y) p - Complex.I *
    ((sheetIntegrand ν ψ φ (-τ) κ' b K x y p.1 p.2.1 p.2.2 +
      sheetIntegrand ν ψ φ (-τ) κ' b K x y p.1 (τ * p.2.2) (τ * p.2.1)) / 2))

/-- A sign times an acute angle is acute. -/
theorem sign_mul_mem {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {α : ℝ}
    (h : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    τ * α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ Real.cos (τ * α) = Real.cos α := by
  rcases hτ with rfl | rfl
  · rw [one_mul]
    exact ⟨h, rfl⟩
  · rw [neg_one_mul, Real.cos_neg]
    exact ⟨⟨by linarith [h.2], by linarith [h.1]⟩, rfl⟩

/-- The averaged integrand of the front in spherical coordinates. -/
theorem averagedIntegrand_sine {τ ν ψ φ : ℝ} (hτ : τ = 1 ∨ τ = -1) {κ κ' : Direction → ℝ}
    {b : (Fin 3 → ℝ) → ℝ} {K : ℝ} {x y : Point} (hreg : SheetRegular ψ φ τ κ b x y)
    (hreg' : SheetRegular ψ φ (-τ) κ' b x y) {θ α α' : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hα' : α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ((Real.cos θ * (Real.cos θ * Real.cos α) * (Real.cos θ * Real.cos α') : ℝ) : ℂ) *
      averagedIntegrand τ ν ψ φ b K x y (sinePoint θ α α') =
        angularPiece τ ν ψ φ κ κ' b K x y (θ, α, α') := by
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨m1, c1⟩ := sign_mul_mem hτ hα
  obtain ⟨m2, c2⟩ := sign_mul_mem hτ hα'
  have key {s t : ℝ} (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (ht : t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
      ((Real.cos θ * (Real.cos θ * Real.cos s) * (Real.cos θ * Real.cos t) : ℝ) : ℂ) *
        frontIntegrand ν ψ φ b K x y (sinePoint θ s t) =
          τ * (Complex.I * ((angularKernel ν (ψ + s - τ * (φ + t)) : ℂ) *
            sheetWave ψ φ τ κ b K x y (θ, s, t) -
              sheetIntegrand ν ψ φ (-τ) κ' b K x y θ s t)) := by
    have h1 := frontPiece_sine (ν := ν) (ψ := ψ) (φ := φ) b K x y hθ hs ht
    have h2 := sheetIntegrand_eq_sheet (ν := ν) (K := K) hreg hθ hs ht
    have h3 := sheetIntegrand_eq_sheet (ν := ν) (K := K) hreg' hθ hs ht
    rw [sheetIntegrand_eq_mul] at h2
    refine h1.trans ?_
    rw [← h2, ← h3]
    rcases hτ with rfl | rfl
    · push_cast
      ring
    · rw [neg_neg]
      push_cast
      ring
  have k1 := key hα hα'
  have k2 := key m2 m1
  rw [c1, c2] at k2
  have e1 : ψ + α - τ * (φ + α') = ψ - τ * φ + (α - τ * α') := by ring
  have e2 : ψ + τ * α' - τ * (φ + τ * α) = ψ - τ * φ + -(α - τ * α') := by
    linear_combination -α * hτ2
  rw [e1] at k1
  rw [e2] at k2
  rw [averagedIntegrand, poleReflection_sine hτ, angularPiece, polePiece]
  push_cast at k1 k2 ⊢
  linear_combination (1 / 2 : ℂ) * k1 + (1 / 2 : ℂ) * k2

/-- The averaged integrand of the front vanishes where both radial components are not
positive. -/
theorem averagedIntegrand_eq_zero {τ ν ψ φ : ℝ} (hτ : τ = 1 ∨ τ = -1) {b : (Fin 3 → ℝ) → ℝ}
    (hb : tsupport b ⊆ radialRegion) (K : ℝ) (x y : Point) {d : Fin 3 → ℝ}
    (hd : d ∉ radialRegion) : averagedIntegrand τ ν ψ φ b K x y d = 0 := by
  have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have h1 : frontIntegrand ν ψ φ b K x y d = 0 := frontPiece_eq_zero K x y fun h => hd (hb h)
  have h2 : frontIntegrand ν ψ φ b K x y (poleReflection τ d) = 0 := by
    refine frontPiece_eq_zero K x y fun h => hd ?_
    obtain ⟨k1, k2⟩ := hb h
    have e0 : poleReflection τ d 0 = d 0 := rfl
    have e1 : poleReflection τ d 1 = τ * d 2 := rfl
    have e2 : poleReflection τ d 2 = τ * d 1 := rfl
    rw [e0, e1, mul_pow, hτ2, one_mul] at k1
    rw [e0, e2, mul_pow, hτ2, one_mul] at k2
    exact ⟨k2, k1⟩
  rw [averagedIntegrand, h1, h2, add_zero, zero_div]

/-- The integrand of the front is measurable. -/
theorem measurable_frontIntegrand (ν ψ φ : ℝ) {b : (Fin 3 → ℝ) → ℝ} (hb : Continuous b) (K : ℝ) :
    Measurable fun q : (Point × Point) × (Fin 3 → ℝ) =>
      frontIntegrand ν ψ φ b K q.1.1 q.1.2 q.2 := by
  have h3 : Continuous fun q : (Point × Point) × (Fin 3 → ℝ) =>
      frontPhase ψ φ q.1.1 q.1.2 q.2 := by
    unfold frontPhase radialCosine radialPart angularPart
    fun_prop
  have h1 : Measurable fun d : Fin 3 → ℝ => frontDensity ν ψ φ d := by
    have c1 : Measurable fun d : Fin 3 → ℝ => rayAzimuth ψ (d 0) (d 1) := by
      unfold rayAzimuth radialCosine
      fun_prop
    have c2 : Measurable fun d : Fin 3 → ℝ => rayAzimuth φ (d 0) (d 2) := by
      unfold rayAzimuth radialCosine
      fun_prop
    exact ((measurable_angularKernel ν).comp (c1.sub c2)).sub
      ((measurable_angularKernel ν).comp (c1.add c2))
  have h2 : Measurable fun d : Fin 3 → ℝ =>
      b d * frontDensity ν ψ φ d / (radialCosine (d 0) (d 1) * radialCosine (d 0) (d 2)) := by
    have c1 : Continuous fun d : Fin 3 → ℝ =>
        radialCosine (d 0) (d 1) * radialCosine (d 0) (d 2) := by
      unfold radialCosine
      fun_prop
    exact (hb.measurable.mul h1).div c1.measurable
  exact ((contDiff_wave K).continuous.comp h3).measurable.mul
    (((Complex.measurable_ofReal.comp h2).const_mul Complex.I).comp measurable_snd)

/-- The reflection is continuous. -/
theorem continuous_poleReflection (τ : ℝ) : Continuous (poleReflection τ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_const.mul (continuous_apply 2)
  · exact continuous_const.mul (continuous_apply 1)

/-- The averaged integrand of the front is measurable. -/
theorem measurable_averagedIntegrand (τ ν ψ φ : ℝ) {b : (Fin 3 → ℝ) → ℝ} (hb : Continuous b)
    (K : ℝ) : Measurable fun q : (Point × Point) × (Fin 3 → ℝ) =>
      averagedIntegrand τ ν ψ φ b K q.1.1 q.1.2 q.2 := by
  have h1 := measurable_frontIntegrand ν ψ φ hb K
  have h2 := continuous_poleReflection τ
  have h3 : Measurable fun q : (Point × Point) × (Fin 3 → ℝ) => (q.1, poleReflection τ q.2) :=
    measurable_fst.prodMk (h2.measurable.comp measurable_snd)
  exact (h1.add (h1.comp h3)).div_const 2

/-- The averaged integrand of the front is measurable in the directions. -/
theorem measurable_averaged (τ ν ψ φ : ℝ) {b : (Fin 3 → ℝ) → ℝ} (hb : Continuous b) (K : ℝ)
    (x y : Point) : Measurable (averagedIntegrand τ ν ψ φ b K x y) := by
  have h1 : Measurable fun d : Fin 3 → ℝ => ((x, y), d) := measurable_const.prodMk measurable_id
  have h2 := (measurable_averagedIntegrand τ ν ψ φ hb K).comp h1
  exact h2

/-- The averaged integrand of the front vanishes off a compact set of pairs of directions
with positive radial components. -/
theorem exists_averaged_support {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (ν ψ φ : ℝ)
    {b : (Fin 3 → ℝ) → ℝ} (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ radialRegion) (K : ℝ)
    (x y : Point) : ∃ T : Set (Fin 3 → ℝ), IsCompact T ∧ T ⊆ radialRegion ∧
      ∀ d, d ∉ T → averagedIntegrand τ ν ψ φ b K x y d = 0 := by
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hr := continuous_poleReflection τ
  have hrr (d : Fin 3 → ℝ) : poleReflection τ (poleReflection τ d) = d := by
    funext i
    fin_cases i
    · rfl
    · change τ * (τ * d 1) = d 1
      rw [← mul_assoc, hτ2, one_mul]
    · change τ * (τ * d 2) = d 2
      rw [← mul_assoc, hτ2, one_mul]
  let T : Set (Fin 3 → ℝ) := tsupport b ∪ poleReflection τ '' tsupport b
  have hT : IsCompact T := hbc.isCompact.union (hbc.isCompact.image hr)
  have hT0 : ∀ d, d ∉ T → averagedIntegrand τ ν ψ φ b K x y d = 0 := fun d hd => by
    have h1 : frontIntegrand ν ψ φ b K x y d = 0 :=
      frontPiece_eq_zero K x y fun h => hd (Or.inl h)
    have h2 : frontIntegrand ν ψ φ b K x y (poleReflection τ d) = 0 :=
      frontPiece_eq_zero K x y fun h => hd (Or.inr ⟨_, h, hrr d⟩)
    rw [averagedIntegrand, h1, h2, add_zero, zero_div]
  have hTr : T ⊆ radialRegion := by
    refine union_subset hbs ?_
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨k1, k2⟩ := hbs hd
    have hτ3 : τ ^ 2 = 1 := by rw [sq, hτ2]
    have e0 : poleReflection τ d 0 = d 0 := rfl
    have e1 : poleReflection τ d 1 = τ * d 2 := rfl
    have e2 : poleReflection τ d 2 = τ * d 1 := rfl
    refine ⟨?_, ?_⟩
    · rwa [e0, e1, mul_pow, hτ3, one_mul]
    · rwa [e0, e2, mul_pow, hτ3, one_mul]
  exact ⟨T, hT, hTr, hT0⟩

/-- The averaged integrand of the front is bounded with compact support. -/
theorem boundedPiece_averaged {τ ν ψ φ : ℝ} (hτ : τ = 1 ∨ τ = -1) {κ κ' : Direction → ℝ}
    {b : (Fin 3 → ℝ) → ℝ} (hb : Continuous b) (hbc : HasCompactSupport b)
    (hbs : tsupport b ⊆ radialRegion) {K : ℝ} {x y : Point} (hreg : SheetRegular ψ φ τ κ b x y)
    (hreg' : SheetRegular ψ φ (-τ) κ' b x y)
    (hA : BoundedPiece (angularPiece τ ν ψ φ κ κ' b K x y)) :
    BoundedPiece (averagedIntegrand τ ν ψ φ b K x y) := by
  obtain ⟨T, hT, hTr, hT0⟩ := exists_averaged_support hτ ν ψ φ hbc hbs K x y
  have hJ : Continuous sineJacobian := by
    unfold sineJacobian radialCosine
    fun_prop
  have hJpos : ∀ d ∈ T, 0 < sineJacobian d := fun d hd => by
    obtain ⟨k1, k2⟩ := hTr hd
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by linarith [sq_nonneg (d 1)]))
      (Real.sqrt_pos.mpr k1)) (Real.sqrt_pos.mpr k2)
  obtain ⟨m, hm, hJm⟩ := hT.exists_forall_le' hJ.continuousOn hJpos
  obtain ⟨C, hC⟩ := hA.bounded
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨measurable_averaged τ ν ψ φ hb K x y, ⟨C / m, fun d => ?_⟩, T, hT, hT0⟩
  · by_cases hd : d ∈ T
    · obtain ⟨θ, hθ, α, hα, α', hα', rfl⟩ := exists_angles (hTr hd)
      have h1 := averagedIntegrand_sine (ν := ν) (K := K) hτ hreg hreg' hθ hα hα'
      rw [← sineJacobian_sine (Real.cos_pos_of_mem_Ioo hθ) (Real.cos_pos_of_mem_Ioo hα)
        (Real.cos_pos_of_mem_Ioo hα')] at h1
      have h2 := hC (θ, α, α')
      rw [← h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hJpos _ hd).le] at h2
      rw [le_div_iff₀ hm]
      have h3 := mul_le_mul_of_nonneg_right (hJm _ hd)
        (norm_nonneg (averagedIntegrand τ ν ψ φ b K x y (sinePoint θ α α')))
      linarith
    · rw [hT0 d hd, norm_zero]
      positivity

end HearingTetrahedra.Wave.WedgeFrontPole
