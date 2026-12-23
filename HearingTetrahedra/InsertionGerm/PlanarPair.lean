import HearingTetrahedra.GermFormula.LowPairFrame
import HearingTetrahedra.InsertionGerm.PairValue

/-!
# A pair of labels in the plane

Coordinates along the sum of the labels and transverse to it.  The two labels have opposite
transverse coordinates, and the two drifts are symmetric about the sum.  The strict exponents of
the labels are equivalent to the optical conditions of the planar block.
-/

noncomputable section

open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open GermFormula.BlockAmplitude GermFormula.LowBlock

/-- A vector of the plane with given coordinates. -/
def planeVec (x y : ℝ) : BlockPlane := !₂[x, y]

/-- The inner product in coordinates. -/
theorem inner_planeVec (x y x' y' : ℝ) :
    ⟪planeVec x y, planeVec x' y'⟫ = x * x' + y * y' := by
  simp [planeVec, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The squared length in coordinates. -/
theorem norm_sq_planeVec (x y : ℝ) : ‖planeVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_planeVec]
  ring

/-- A vector with a nonzero coordinate has positive length. -/
theorem norm_planeVec_pos {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) : 0 < ‖planeVec x y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (planeVec x y)), norm_sq_planeVec]
  exact Real.sqrt_pos.mpr h

/-- Addition in coordinates. -/
theorem planeVec_add (x y x' y' : ℝ) :
    planeVec x y + planeVec x' y' = planeVec (x + x') (y + y') := by
  ext i
  fin_cases i <;> rfl

/-- Scaling in coordinates. -/
theorem smul_planeVec (c x y : ℝ) : c • planeVec x y = planeVec (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

/-- The angle with the first axis, up to the cosine. -/
theorem angle_lt_pi_div_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : V}
    (h : 0 < ⟪x, y⟫) : angle x y < π / 2 := by
  by_contra! h1
  have h2 := cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [angle_le_pi x y, pi_pos])
  have h3 := cos_angle_mul_norm_mul_norm x y
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

/-- The angle of two independent vectors is positive. -/
theorem angle_pos_of_gram {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : V}
    (h : 0 < gram x y) : 0 < angle x y := by
  refine (angle_nonneg x y).lt_of_ne fun h1 => ?_
  have h2 := inner_div_sqrt_gram h
  have h3 := cos_angle_mul_norm_mul_norm x y
  rw [← h1, cos_zero, one_mul] at h3
  rw [gram, ← h3] at h
  nlinarith

/-- The arctangent of the cotangent of an acute angle. -/
theorem arctan_inner_div {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : V}
    (h : 0 < gram x y) (h' : 0 < ⟪x, y⟫) :
    arctan (⟪x, y⟫ / √(gram x y)) = π / 2 - angle x y := by
  have h1 := angle_pos_of_gram h
  have h2 := angle_lt_pi_div_two h'
  rw [inner_div_sqrt_gram h, cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div, neg_neg,
    show cos (angle x y) / sin (angle x y) = tan (π / 2 - angle x y) by
      rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div], arctan_tan (by linarith) (by linarith)]

section Block

variable {α β s η : ℝ}

/-- The planar block of a pair with given longitudinal and transverse coordinates. -/
def planarPair (hs : 0 < s) (hL : 0 < α + β) (h : |η| * (s * (α + β)) < α * β - s ^ 2) :
    PlanarBlock :=
  have hn : 0 < √(α ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hn2 : √(α ^ 2 + s ^ 2) ^ 2 = α ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hη : |η * (s * (α + β))| < α * β - s ^ 2 := by
    rwa [abs_mul, abs_of_pos (mul_pos hs hL)]
  { a := planeVec α s
    b := planeVec β (-s)
    q := planeVec (α + β) ((α + β) * η)
    h := planeVec (α + β) (-((α + β) * η))
    wall := (√(α ^ 2 + s ^ 2))⁻¹ • planeVec s (-α)
    lam := 1
    lam_pos := one_pos
    area_pos := by
      rw [norm_sq_planeVec, norm_sq_planeVec, inner_planeVec]
      have h1 : (α ^ 2 + s ^ 2) * (β ^ 2 + (-s) ^ 2) - (α * β + s * -s) ^ 2 =
        (s * (α + β)) ^ 2 := by ring
      rw [h1]
      positivity
    balance := by
      rw [planeVec_add, planeVec_add, smul_planeVec]
      congr 1 <;> ring
    equal_speed := by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      rw [norm_sq_planeVec, norm_sq_planeVec]
      ring
    speed_pos := by
      refine norm_planeVec_pos ?_
      positivity
    qa := by
      rw [norm_sq_planeVec, inner_planeVec]
      linarith [(abs_lt.mp hη).1]
    qb := by
      rw [norm_sq_planeVec, inner_planeVec]
      linarith [(abs_lt.mp hη).2]
    ha := by
      rw [norm_sq_planeVec, inner_planeVec]
      linarith [(abs_lt.mp hη).2]
    hb := by
      rw [norm_sq_planeVec, inner_planeVec]
      linarith [(abs_lt.mp hη).1]
    wall_unit := by
      refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp ?_
      rw [norm_smul, mul_pow, norm_sq_planeVec, Real.norm_of_nonneg (by positivity), inv_pow, hn2]
      have h1 : 0 < α ^ 2 + s ^ 2 := by positivity
      field_simp
      ring
    wall_first := by
      rw [real_inner_smul_right, inner_planeVec]
      ring
    wall_inward := by
      rw [real_inner_smul_right, inner_planeVec]
      have h1 : β * s + -s * -α = s * (α + β) := by ring
      rw [h1]
      positivity }

variable (hs : 0 < s) (hL : 0 < α + β) (h : |η| * (s * (α + β)) < α * β - s ^ 2)

include hs hL h in
/-- The longitudinal coordinates of the two labels are positive. -/
theorem coords_pos : 0 < α ∧ 0 < β := by
  have h1 : 0 < α * β := by
    have := mul_nonneg (abs_nonneg η) (mul_pos hs hL).le
    nlinarith [sq_nonneg s]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with h2 | h2
  · exact h2
  · linarith [h2.1, h2.2]

/-- The sum of the labels lies on the first axis. -/
theorem planarPair_sum : (planarPair hs hL h).a + (planarPair hs hL h).b =
    planeVec (α + β) 0 := by
  change planeVec α s + planeVec β (-s) = _
  rw [planeVec_add, add_neg_cancel]

/-- The cosine and the sine of the angle of the first label with the sum. -/
theorem planarPair_angle :
    cos (angle (planarPair hs hL h).a ((planarPair hs hL h).a + (planarPair hs hL h).b)) =
        α / √(α ^ 2 + s ^ 2) ∧
      sin (angle (planarPair hs hL h).a ((planarPair hs hL h).a + (planarPair hs hL h).b)) =
        s / √(α ^ 2 + s ^ 2) := by
  have hn : 0 < √(α ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have ha : ‖(planarPair hs hL h).a‖ = √(α ^ 2 + s ^ 2) := by
    rw [← norm_sq_planeVec, Real.sqrt_sq (norm_nonneg _)]
    rfl
  have hz : ‖planeVec (α + β) 0‖ = α + β := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planeVec, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq hL.le]
  have hi : ⟪(planarPair hs hL h).a, planeVec (α + β) 0⟫ = α * (α + β) := by
    change ⟪planeVec α s, _⟫ = _
    rw [inner_planeVec, mul_zero, add_zero]
  rw [planarPair_sum]
  constructor
  · rw [cos_angle, ha, hz, hi]
    field_simp
  · have h1 := sin_angle_mul_norm_mul_norm (planarPair hs hL h).a (planeVec (α + β) 0)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hz, hi,
      Real.sq_sqrt (by positivity)] at h1
    have h2 : (α ^ 2 + s ^ 2) * (α + β) ^ 2 - α * (α + β) * (α * (α + β)) =
        (s * (α + β)) ^ 2 := by ring
    rw [h2, Real.sqrt_sq (by positivity)] at h1
    rw [eq_div_iff hn.ne']
    have h3 := hL.ne'
    apply mul_right_cancel₀ h3
    linarith

/-- The angles of a planar pair are acute, and the direction of the drift lies strictly between
the optical boundaries. -/
theorem planarPair_bounds :
    0 < angle (planarPair hs hL h).a ((planarPair hs hL h).a + (planarPair hs hL h).b) ∧
    0 < angle (planarPair hs hL h).b ((planarPair hs hL h).a + (planarPair hs hL h).b) ∧
    angle (planarPair hs hL h).a ((planarPair hs hL h).a + (planarPair hs hL h).b) +
      angle (planarPair hs hL h).b ((planarPair hs hL h).a + (planarPair hs hL h).b) =
        angle (planarPair hs hL h).a (planarPair hs hL h).b ∧
    |arctan η| < π / 2 - angle (planarPair hs hL h).a (planarPair hs hL h).b := by
  set D := planarPair hs hL h with hD
  obtain ⟨hα, hβ⟩ := coords_pos hs hL h
  have hg (x y : ℝ) : gram (planeVec x y) (planeVec (α + β) 0) = (y * (α + β)) ^ 2 := by
    rw [gram, norm_sq_planeVec, norm_sq_planeVec, inner_planeVec]
    ring
  have hgab : gram D.a D.b = (s * (α + β)) ^ 2 := by
    change gram (planeVec α s) (planeVec β (-s)) = _
    rw [gram, norm_sq_planeVec, norm_sq_planeVec, inner_planeVec]
    ring
  have hiab : ⟪D.a, D.b⟫ = α * β - s ^ 2 := by
    change ⟪planeVec α s, planeVec β (-s)⟫ = _
    rw [inner_planeVec]
    ring
  have hsum : D.a + D.b = planeVec (α + β) 0 := planarPair_sum hs hL h
  have hsL : 0 < s * (α + β) := mul_pos hs hL
  have hb0 : D.b ≠ 0 := fun h1 => by
    rw [gram, h1, norm_zero, inner_zero_right] at hgab
    nlinarith [pow_pos hsL 2]
  have hη : |η| < ⟪D.a, D.b⟫ / √(gram D.a D.b) := by
    rw [hgab, Real.sqrt_sq hsL.le, hiab, lt_div_iff₀ hsL]
    exact h
  have hpos : 0 < ⟪D.a, D.b⟫ := by
    rw [hiab]
    exact (mul_nonneg (abs_nonneg η) hsL.le).trans_lt h
  refine ⟨?_, ?_, angle_add_angle_sum hb0, ?_⟩
  · rw [hsum]
    refine angle_pos_of_gram (lt_of_lt_of_eq ?_ (hg α s).symm)
    positivity
  · rw [hsum]
    refine angle_pos_of_gram (lt_of_lt_of_eq ?_ (hg β (-s)).symm)
    have h1 : (-s * (α + β)) ^ 2 = (s * (α + β)) ^ 2 := by ring
    rw [h1]
    positivity
  · rw [← arctan_inner_div (by rw [hgab]; positivity) hpos]
    refine abs_lt.mpr ⟨?_, arctan_strictMono ((le_abs_self η).trans_lt hη)⟩
    rw [← arctan_neg]
    exact arctan_strictMono (by linarith [neg_abs_le η])

/-- **The chart of the planar pair.** -/
def planarPairFrame : PairRayFrame (planarPair hs hL h) η where
  axis := planeVec 1 0
  side := planeVec 0 1
  scale := α + β
  scale_pos := hL
  axis_unit := by
    refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp ?_
    rw [norm_sq_planeVec]
    norm_num
  side_unit := by
    refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp ?_
    rw [norm_sq_planeVec]
    norm_num
  orth := by
    rw [inner_planeVec]
    norm_num
  incoming := by
    change planeVec (α + β) ((α + β) * η) = _
    rw [smul_planeVec, planeVec_add, smul_planeVec]
    congr 1 <;> ring
  outgoing := by
    change planeVec (α + β) (-((α + β) * η)) = _
    rw [sub_eq_add_neg, ← neg_smul, smul_planeVec, planeVec_add, smul_planeVec]
    congr 1 <;> ring
  wallAxis := by
    rw [centerAngle, cos_pi_div_two_sub, (planarPair_angle hs hL h).2]
    change ⟪(√(α ^ 2 + s ^ 2))⁻¹ • planeVec s (-α), _⟫ = _
    rw [real_inner_smul_left, inner_planeVec]
    ring
  wallSide := by
    rw [centerAngle, sin_pi_div_two_sub, (planarPair_angle hs hL h).1]
    change ⟪(√(α ^ 2 + s ^ 2))⁻¹ • planeVec s (-α), _⟫ = _
    rw [real_inner_smul_left, inner_planeVec]
    ring
  plus_mem := by
    obtain ⟨h1, h2, h3, h4⟩ := planarPair_bounds hs hL h
    have h5 := abs_lt.mp h4
    rw [centerAngle]
    constructor <;> linarith [h5.1, h5.2, pi_pos]
  minus_mem := by
    obtain ⟨h1, h2, h3, h4⟩ := planarPair_bounds hs hL h
    have h5 := abs_lt.mp h4
    rw [centerAngle]
    constructor <;> linarith [h5.1, h5.2, pi_pos]

/-- **The optical windows of the planar pair.** -/
theorem nonempty_opticalWindows : Nonempty (OpticalWindows (planarPair hs hL h)) := by
  obtain ⟨h1, h2, h3, h4⟩ := planarPair_bounds hs hL h
  obtain ⟨hp, hq⟩ := frame_angles _ (planarPairFrame hs hL h)
  rw [centerAngle] at hp hq
  have hθ : (planarPair hs hL h).theta =
    π - angle (planarPair hs hL h).a (planarPair hs hL h).b := rfl
  set A := angle (planarPair hs hL h).a ((planarPair hs hL h).a + (planarPair hs hL h).b)
  set A' := angle (planarPair hs hL h).b ((planarPair hs hL h).a + (planarPair hs hL h).b)
  set Γ := angle (planarPair hs hL h).a (planarPair hs hL h).b
  set t := arctan η
  let δ := min (min A A') (π / 2 - Γ - |t|) / 4
  have hδ : 0 < δ := by
    have : 0 < min (min A A') (π / 2 - Γ - |t|) := lt_min (lt_min h1 h2) (by linarith)
    positivity
  have hδ1 : 4 * δ ≤ A := by
    have := (min_le_left (min A A') (π / 2 - Γ - |t|)).trans (min_le_left _ _)
    simp only [δ]
    linarith
  have hδ2 : 4 * δ ≤ A' := by
    have := (min_le_left (min A A') (π / 2 - Γ - |t|)).trans (min_le_right _ _)
    simp only [δ]
    linarith
  have hδ3 : 4 * δ ≤ π / 2 - Γ - |t| := by
    have := min_le_right (min A A') (π / 2 - Γ - |t|)
    simp only [δ]
    linarith
  have ht1 := le_abs_self t
  have ht2 := neg_abs_le t
  clear_value δ
  refine ⟨⟨δ, δ, hδ, hδ, fun p hpI q hqI => ?_⟩⟩
  rw [hp] at hpI
  rw [hq] at hqI
  obtain ⟨h5, h6⟩ := hpI
  obtain ⟨h7, h8⟩ := hqI
  rw [hθ]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

end Block

end HearingTetrahedra.InsertionGerm
