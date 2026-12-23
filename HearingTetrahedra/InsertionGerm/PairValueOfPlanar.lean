import HearingTetrahedra.InsertionGerm.PlanarPair
import HearingTetrahedra.LowContactFormula.BlockLaw

/-!
# The value of the record integral of a pair from the planar limits

The two-sided record integral depends only on inner products, so a pair may be moved to the plane.
The coordinates of a pair with a strict critical drift satisfy the optical conditions, and the
planar limits give the value.
-/

noncomputable section

open Finset MeasureTheory Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open GermFormula.BlockAmplitude GermFormula.LowBlock HeatPairs LowContact

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The angle is determined by the inner products. -/
theorem angle_eq_of_inner {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {x y : V}
    {x' y' : W} (hx : ‖x‖ ^ 2 = ‖x'‖ ^ 2) (hy : ‖y‖ ^ 2 = ‖y'‖ ^ 2) (h : ⟪x, y⟫ = ⟪x', y'⟫) :
    angle x y = angle x' y' := by
  have h1 := (pow_left_inj₀ (norm_nonneg x) (norm_nonneg x') two_ne_zero).mp hx
  have h2 := (pow_left_inj₀ (norm_nonneg y) (norm_nonneg y') two_ne_zero).mp hy
  rw [angle, angle, h1, h2, h]

variable [FiniteDimensional ℝ V]

/-- **The value of the two-sided record integral of a pair from the planar limits.** -/
theorem pairMomentValue_of_planar (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) {x y : V}
    (hG : 0 < gram x y) : PairMomentValue x y := by
  intro w hcrit hx hy
  set g := √(gram x y) with hg
  have hg0 : 0 < g := Real.sqrt_pos.mpr hG
  have hg2 : g ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := Real.sq_sqrt hG.le
  set L := ‖x + y‖ with hL
  have hL2 : L ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_add_sq_real x y
  have hL0 : 0 < L := by
    refine (norm_nonneg _).lt_of_ne fun h1 => ?_
    have h2 : x = -y := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h1.symm)
    rw [gram, h2, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq] at hG
    nlinarith
  have hstep : stepExponent x w + stepExponent y w = -(2 * ⟪x, y⟫) := by
    rw [inner_add_right] at hcrit
    rw [stepExponent, stepExponent]
    linarith
  have hxw : 2 * ⟪w, x⟫ = stepExponent x w - ‖x‖ ^ 2 := by
    rw [stepExponent]
    ring
  have hyw : 2 * ⟪w, y⟫ = stepExponent y w - ‖y‖ ^ 2 := by
    rw [stepExponent]
    ring
  set u := stepExponent x w with hu
  set u' := stepExponent y w with hu'
  set c := ⟪x, y⟫ with hc
  let α := (‖x‖ ^ 2 + c) / L
  let β := (‖y‖ ^ 2 + c) / L
  let s := g / L
  let η := (u + c) / g
  have hαL : α * L = ‖x‖ ^ 2 + c := div_mul_cancel₀ _ hL0.ne'
  have hβL : β * L = ‖y‖ ^ 2 + c := div_mul_cancel₀ _ hL0.ne'
  have hsL : s * L = g := div_mul_cancel₀ _ hL0.ne'
  have hηg : η * g = u + c := div_mul_cancel₀ _ hg0.ne'
  have hs : 0 < s := div_pos hg0 hL0
  have hsum : α + β = L := by
    apply mul_right_cancel₀ hL0.ne'
    linear_combination hαL + hβL - hL2
  have hL' : 0 < α + β := by rwa [hsum]
  have hLL : 0 < L ^ 2 := by positivity
  have hprod : α * β - s ^ 2 = c := by
    apply mul_right_cancel₀ hLL.ne'
    linear_combination (β * L) * hαL + (‖x‖ ^ 2 + c) * hβL - (s * L + g) * hsL - hg2 - c * hL2
  have hxx : α ^ 2 + s ^ 2 = ‖x‖ ^ 2 := by
    apply mul_right_cancel₀ hLL.ne'
    linear_combination (α * L + ‖x‖ ^ 2 + c) * hαL + (s * L + g) * hsL + hg2 - ‖x‖ ^ 2 * hL2
  have hyy : β ^ 2 + s ^ 2 = ‖y‖ ^ 2 := by
    apply mul_right_cancel₀ hLL.ne'
    linear_combination (β * L + ‖y‖ ^ 2 + c) * hβL + (s * L + g) * hsL + hg2 - ‖y‖ ^ 2 * hL2
  have h : |η| * (s * (α + β)) < α * β - s ^ 2 := by
    rw [hsum, hsL, hprod, ← abs_of_pos hg0, ← abs_mul, hηg, abs_lt]
    constructor <;> linarith
  let D := planarPair hs hL' h
  obtain ⟨U⟩ := nonempty_opticalWindows hs hL' h
  have hDa : ‖D.a‖ ^ 2 = ‖x‖ ^ 2 := (norm_sq_planeVec α s).trans hxx
  have hDb : ‖D.b‖ ^ 2 = ‖y‖ ^ 2 := by
    refine (norm_sq_planeVec β (-s)).trans ?_
    rw [neg_sq, hyy]
  have hDab : ⟪D.a, D.b⟫ = c := by
    refine (inner_planeVec α s β (-s)).trans ?_
    rw [← hprod]
    ring
  have haq : ⟪D.a, D.q⟫ = 2 * ⟪w, x⟫ + 2 * ‖x‖ ^ 2 + 2 * c := by
    refine (inner_planeVec α s (α + β) ((α + β) * η)).trans ?_
    rw [hsum, hxw]
    linear_combination hαL + η * hsL + hηg
  have hbq : ⟪D.b, D.q⟫ = 2 * ⟪w, y⟫ + 2 * ‖y‖ ^ 2 + 2 * c := by
    refine (inner_planeVec β (-s) (α + β) ((α + β) * η)).trans ?_
    rw [hsum, hyw]
    linear_combination hβL - η * hsL - hηg - hstep
  have hah : ⟪D.a, -D.h⟫ = 2 * ⟪w, x⟫ := by
    rw [inner_neg_right]
    change -⟪planeVec α s, planeVec (α + β) (-((α + β) * η))⟫ = _
    rw [inner_planeVec, hsum, hxw]
    linear_combination -hαL + η * hsL + hηg
  have hbh : ⟪D.b, -D.h⟫ = 2 * ⟪w, y⟫ := by
    rw [inner_neg_right]
    change -⟪planeVec β (-s), planeVec (α + β) (-((α + β) * η))⟫ = _
    rw [inner_planeVec, hsum, hyw]
    linear_combination -hβL - η * hsL - hηg - hstep
  have hamp : pairMoment x y w = D.amplitude.toReal := by
    rw [pairMoment, PlanarBlock.amplitude]
    congr 1
    refine LowContactFormula.blockMoment_congr univ 0 1 (fun i j => ?_) (fun i => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j
      · change ⟪x, x⟫ = ⟪D.a, D.a⟫
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hDa]
      · exact hDab.symm
      · change ⟪y, x⟫ = ⟪D.b, D.a⟫
        rw [real_inner_comm, real_inner_comm D.a, hDab]
      · change ⟪y, y⟫ = ⟪D.b, D.b⟫
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hDb]
    · rw [Fin.sum_univ_two]
      fin_cases i
      · change ⟪x, (2 : ℝ) • (w + (x + y))⟫ = ⟪D.a, D.q⟫
        rw [haq, real_inner_smul_right, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_comm w x]
        ring
      · change ⟪y, (2 : ℝ) • (w + (x + y))⟫ = ⟪D.b, D.q⟫
        rw [hbq, real_inner_smul_right, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_comm w y, real_inner_comm x y]
        ring
    · fin_cases i
      · change ⟪x, (2 : ℝ) • w⟫ = ⟪D.a, -D.h⟫
        rw [hah, real_inner_smul_right, real_inner_comm w x]
      · change ⟪y, (2 : ℝ) • w⟫ = ⟪D.b, -D.h⟫
        rw [hbh, real_inner_smul_right, real_inner_comm w y]
  have hang : angle D.a D.b = angle x y := angle_eq_of_inner hDa hDb hDab
  have hang' : angle D.a (D.a + D.b) = angle x (x + y) := by
    refine angle_eq_of_inner hDa ?_ ?_
    · rw [norm_add_sq_real, norm_add_sq_real, hDa, hDb, hDab]
    · rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hDa, hDab]
  have hopen : reciprocalOpening D.a D.b = pairOpening x y := by
    rw [reciprocalOpening, pairOpening, hang]
  have hbis : bisectorConstant D.a D.b = bisectorValue x y := by
    rw [bisectorConstant, bisectorValue, hopen, hang',
      show pairOpening x y * (π - 2 * angle x (x + y)) =
        2 * pairOpening x y * (π / 2 - angle x (x + y)) by ring]
  have harea : D.area = g := by
    rw [PlanarBlock.area, hDa, hDb, hDab]
    rfl
  have hker : HeatPairs.wedgeKernel (pairOpening x y) ((u' + c) / g) =
      HeatPairs.wedgeKernel (pairOpening x y) η := by
    rw [← HeatPairs.wedgeKernel_neg]
    congr 1
    simp only [η]
    rw [← neg_div]
    congr 1
    linarith
  have hsame : HeatPairs.wedgeKernel (pairOpening x y) η =
      HeatPairs.wedgeKernel (pairOpening x y) η := rfl
  rw [hamp, planar_block_of_limits hr hk D U,
    physical_angular_density D (planarPairFrame hs hL' h), harea, hopen, hbis, hker, hsame,
    show D.lam = 1 from rfl, GermFormula.LowBlock.pairShape]
  ring

end HearingTetrahedra.InsertionGerm
