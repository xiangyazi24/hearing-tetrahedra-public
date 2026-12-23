import HearingTetrahedra.HeatPairs.Radius
import HearingTetrahedra.ContactTypes.LowContactCases
import HearingTetrahedra.LowContact.Orientation
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The finite inverse with three sphere contacts

In each of the three geometries with three contacts the retained triangle merges one pair `a, b`
with positive dot and keeps the two steps `k, l` with nonpositive dot.  Its circumradius is the
maximal cumulative radius, so `|a + b| = 2 R sin θ'`.  The branch offset `B = |cos χ| cot θ'`,
the branch scale `D = sin χ / sin θ'`, the reciprocal opening `ν` of the merged pair, and the
constant `C` at its bisector determine the four lengths, given the radius and the surface area.
The same reconstruction covers the three geometries, so no case distinction and no cone fraction
is needed.
-/

noncomputable section

namespace HearingTetrahedra.LowContact

open TetraGram CumulativeOrders ContactTypes WithLp InnerProductGeometry HeatPairs
open scoped RealInnerProductSpace Matrix

/-- The squared cosine of the angle `χ` between the planes of `a, b` and `c, d`,
which is the angle between the two opposite edge lines. -/
def skewCosSq (a b c d : Point) : ℝ :=
  (⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫) ^ 2 /
    ((‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) * (‖c‖ ^ 2 * ‖d‖ ^ 2 - ⟪c, d⟫ ^ 2))

/-- The inner product of two cross products. -/
private theorem inner_cross (a b c d : Point) :
    ⟪(toLp 2 (ofLp a ⨯₃ ofLp b) : Point), toLp 2 (ofLp c ⨯₃ ofLp d)⟫ =
      ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  have h (x y : Point) : ⟪x, y⟫ = ofLp x ⬝ᵥ ofLp y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [h, h, h, h, h, ofLp_toLp, ofLp_toLp, cross_dot_cross]

/-- The square of a cross product is the Gram minor. -/
private theorem inner_cross_self (a b : Point) :
    ⟪(toLp 2 (ofLp a ⨯₃ ofLp b) : Point), toLp 2 (ofLp a ⨯₃ ofLp b)⟫ =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [inner_cross, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a b]
  ring

/-- A squared cosine is nonnegative. -/
theorem skewCosSq_nonneg (a b c d : Point) : 0 ≤ skewCosSq a b c d := by
  unfold skewCosSq
  rw [← inner_cross_self, ← inner_cross_self]
  exact div_nonneg (sq_nonneg _) (mul_nonneg real_inner_self_nonneg real_inner_self_nonneg)

/-- A squared cosine is at most one. -/
theorem skewCosSq_le_one (a b c d : Point) : skewCosSq a b c d ≤ 1 := by
  unfold skewCosSq
  rw [← inner_cross_self, ← inner_cross_self, ← inner_cross]
  apply div_le_one_of_le₀ _ (mul_nonneg real_inner_self_nonneg real_inner_self_nonneg)
  rw [pow_two]
  exact real_inner_mul_inner_self_le _ _

/-- The four numbers of the even germ with three contacts. -/
@[ext]
structure TripleKey where
  /-- The branch offset `B = |cos χ| cot θ'`. -/
  offset : ℝ
  /-- The branch scale `D = sin χ / sin θ'`. -/
  scale : ℝ
  /-- The reciprocal opening `ν` of the merged pair. -/
  nu : ℝ
  /-- The value `C` of the two-face kernel at the bisector of the merged pair. -/
  bisector : ℝ

/-- The key of a labelling whose merged pair is `σ 0, σ 1` and whose retained
steps are `σ 2, σ 3`. -/
def tripleKey (v : Face → Point) (σ : Equiv.Perm Face) : TripleKey where
  offset := √(skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))) *
    |Real.cos (angle (steps v (σ 2)) (steps v (σ 3)))| /
      Real.sin (angle (steps v (σ 2)) (steps v (σ 3)))
  scale := √(1 - skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))) /
    Real.sin (angle (steps v (σ 2)) (steps v (σ 3)))
  nu := reciprocalOpening (steps v (σ 0)) (steps v (σ 1))
  bisector := bisectorConstant (steps v (σ 0)) (steps v (σ 1))

/-- A labelling of the retained triangle: the merged pair is `σ 0, σ 1`, and the
vertices are the partial sums of `σ 2, σ 3`. -/
structure TripleChart (v : Face → Point) (σ : Equiv.Perm Face) : Prop where
  /-- The merged pair has a positive dot. -/
  merged : 0 < ⟪steps v (σ 0), steps v (σ 1)⟫
  /-- The retained triangle is not obtuse at the vertex between the retained steps. -/
  retained : ⟪steps v (σ 2), steps v (σ 3)⟫ ≤ 0
  /-- The retained triangle is not obtuse at the vertex before `σ 2`. -/
  before : 0 ≤ ⟪steps v (σ 2), steps v (σ 2) + steps v (σ 3)⟫
  /-- The retained triangle is not obtuse at the vertex after `σ 3`. -/
  after : 0 ≤ ⟪steps v (σ 3), steps v (σ 2) + steps v (σ 3)⟫
  /-- Both insertions in the merged pair are strictly inside the ball. -/
  strict : (tripleKey v σ).offset *
    √(‖steps v (σ 0)‖ ^ 2 * ‖steps v (σ 1)‖ ^ 2 - ⟪steps v (σ 0), steps v (σ 1)⟫ ^ 2) <
      ⟪steps v (σ 0), steps v (σ 1)⟫
  /-- The law of sines in the retained triangle. -/
  radius : ‖steps v (σ 0) + steps v (σ 1)‖ =
    2 * rawMaximum v * Real.sin (angle (steps v (σ 2)) (steps v (σ 3)))

/-- The branch offset and scale determine the squared sine of the retained
angle, with `s = sin² θ'` and `u = sin² χ`.  The boundary `B = 0` is included. -/
theorem retained_sine_unique {s s' u u' : ℝ} (hs : 0 < s) (hs' : 0 < s') (h1 : s ≤ 1)
    (h1' : s' ≤ 1) (hu : u ≤ 1) (hu' : u' ≤ 1) (hD : u / s = u' / s')
    (hB : (1 - u) * (1 - s) / s = (1 - u') * (1 - s') / s') : s = s' := by
  obtain ⟨q, hq⟩ : ∃ q, q = u / s := ⟨_, rfl⟩
  have e : u = q * s := by rw [hq, div_mul_cancel₀ _ hs.ne']
  have e' : u' = q * s' := by rw [hq, hD, div_mul_cancel₀ _ hs'.ne']
  rw [div_eq_div_iff hs.ne' hs'.ne', e, e'] at hB
  have h : (s' - s) * (1 - q * s * s') = 0 := by linear_combination hB
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · have a : 1 ≤ s' := by
      rw [e] at hu
      nlinarith [mul_le_mul_of_nonneg_right hu hs'.le]
    have b : 1 ≤ s := by
      rw [e'] at hu'
      nlinarith [mul_le_mul_of_nonneg_right hu' hs.le]
    linarith

/-- The square of the branch offset. -/
private theorem offset_sq (v : Face → Point) (σ : Equiv.Perm Face) :
    (tripleKey v σ).offset ^ 2 =
      (1 - (1 - skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3)))) *
        (1 - Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) ^ 2) /
          Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) ^ 2 := by
  change (_ * _ / _) ^ 2 = _
  rw [div_pow, mul_pow, Real.sq_sqrt (skewCosSq_nonneg _ _ _ _), sq_abs, Real.cos_sq', sub_sub_cancel]

/-- The square of the branch scale. -/
private theorem scale_sq (v : Face → Point) (σ : Equiv.Perm Face) :
    (tripleKey v σ).scale ^ 2 =
      (1 - skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))) /
        Real.sin (angle (steps v (σ 2)) (steps v (σ 3))) ^ 2 := by
  change (_ / _) ^ 2 = _
  rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr (skewCosSq_le_one _ _ _ _))]

/-- Two angles in the closed second quadrant with equal sine are equal. -/
theorem angle_eq_of_sine {a b a' b' : Point} (h : ⟪a, b⟫ ≤ 0) (h' : ⟪a', b'⟫ ≤ 0)
    (hs : Real.sin (angle a b) = Real.sin (angle a' b')) : angle a b = angle a' b' := by
  have hc : Real.cos (angle a b) ≤ 0 := by
    rw [cos_angle]
    exact div_nonpos_of_nonpos_of_nonneg h (by positivity)
  have hc' : Real.cos (angle a' b') ≤ 0 := by
    rw [cos_angle]
    exact div_nonpos_of_nonpos_of_nonneg h' (by positivity)
  apply Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have h1 := Real.sin_sq_add_cos_sq (angle a b)
  have h2 := Real.sin_sq_add_cos_sq (angle a' b')
  rw [hs] at h1
  apply neg_injective
  apply (sq_eq_sq₀ (neg_nonneg.mpr hc) (neg_nonneg.mpr hc')).mp
  linarith

/-- **Three contacts.** A common key, radius, surface area, volume, and edge heat
coefficient give an ambient isometry. -/
theorem congruent_of_tripleKey {v w : Face → Point}
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w) {σ τ : Equiv.Perm Face}
    (P : TripleChart v σ) (Q : TripleChart w τ) (hK : tripleKey v σ = tripleKey w τ)
    (hR : rawMaximum v = rawMaximum w) (hS : surfaceArea v = surfaceArea w)
    (hV : volume v = volume w) (hE : heatEdge v = heatEdge w) :
    ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  have ne (ρ : Equiv.Perm Face) {i j : Face} (h : i ≠ j) : ρ i ≠ ρ j := ρ.injective.ne h
  have hm := steps_angle_mem hv (ne σ (by decide : (2 : Face) ≠ 3))
  have hm' := steps_angle_mem hw (ne τ (by decide : (2 : Face) ≠ 3))
  have hx := Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have hx' := Real.sin_pos_of_pos_of_lt_pi hm'.1 hm'.2
  have hB := congrArg (fun k : TripleKey => k.offset ^ 2) hK
  have hD := congrArg (fun k : TripleKey => k.scale ^ 2) hK
  simp only [offset_sq] at hB
  simp only [scale_sq] at hD
  have hsq := retained_sine_unique (pow_pos hx 2) (pow_pos hx' 2)
    (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
    (sub_le_self _ (skewCosSq_nonneg _ _ _ _)) (sub_le_self _ (skewCosSq_nonneg _ _ _ _)) hD hB
  have hsin := (sq_eq_sq₀ hx.le hx'.le).mp hsq
  have hθ := angle_eq_of_sine P.retained Q.retained hsin
  have hA : ‖steps v (σ 0) + steps v (σ 1)‖ = ‖steps w (τ 0) + steps w (τ 1)‖ := by
    rw [P.radius, Q.radius, hR, hsin]
  have hν : reciprocalOpening (steps v (σ 0)) (steps v (σ 1)) =
      reciprocalOpening (steps w (τ 0)) (steps w (τ 1)) := congrArg TripleKey.nu hK
  have hC : bisectorConstant (steps v (σ 0)) (steps v (σ 1)) =
      bisectorConstant (steps w (τ 0)) (steps w (τ 1)) := congrArg TripleKey.bisector hK
  have m01 := steps_angle_mem hv (ne σ (by decide : (0 : Face) ≠ 1))
  have m01' := steps_angle_mem hw (ne τ (by decide : (0 : Face) ≠ 1))
  have h01 := samePair_of_bisector P.merged Q.merged m01.1 hA hν hC
  have hsum : ‖steps v (σ 0)‖ + ‖steps v (σ 1)‖ = ‖steps w (τ 0)‖ + ‖steps w (τ 1)‖ := by
    rcases h01 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exact add_comm _ _
  have h23 := samePair_of_sum_angle hv (ne σ (by decide : (2 : Face) ≠ 3)) hθ
    (by linarith [steps_norm_sum v σ, steps_norm_sum w τ])
    (by rw [resultant_norm, resultant_norm, hA])
  refine congruent_of_pairs hv hw hV hE σ τ h01 h23 ?_
  rw [← cos_angle_mul_norm_mul_norm, ← cos_angle_mul_norm_mul_norm,
    angle_eq_of_reciprocalOpening m01.2 m01'.2 hν]
  rcases h01 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  ring

/-! ### The three geometries supply a labelled retained triangle -/

/-- The law of sines in a chart, from its squared form. -/
private theorem radius_of_sq {k l A : Point} {R : ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hR : 0 ≤ R)
    (h : ‖A‖ ^ 2 * (‖k‖ ^ 2 * ‖l‖ ^ 2) =
      4 * R ^ 2 * (‖k‖ ^ 2 * ‖l‖ ^ 2 - ⟪k, l⟫ ^ 2)) :
    ‖A‖ = 2 * R * Real.sin (angle k l) := by
  have hs : 0 ≤ Real.sin (angle k l) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have hp : (‖k‖ ^ 2 * ‖l‖ ^ 2) ≠ 0 := by
    have := norm_ne_zero_iff.mpr hk
    have := norm_ne_zero_iff.mpr hl
    positivity
  apply mul_right_cancel₀ hp
  have hc := cos_angle_mul_norm_mul_norm k l
  have h1 := Real.sin_sq_add_cos_sq (angle k l)
  rw [h, ← hc]
  linear_combination (-(4 * R ^ 2 * (‖k‖ ^ 2 * ‖l‖ ^ 2))) * h1

/-- The steps of a nondegenerate tetrahedron are nonzero. -/
theorem steps_ne_zero {v : Face → Point} (hv : AffineIndependent ℝ v) (i : Face) :
    steps v i ≠ 0 := by
  have h : ‖steps v i‖ = faceArea v i := StrictTie.Outward.outward_norm v i
  rw [← norm_ne_zero_iff, h]
  exact (faceArea_pos v hv i).ne'

/-- The strict insertion test in the form `B |a × b| < a · b`.  The vector `q` is
twice the center minus the resultant; it lies in the plane of `k, l`, is
perpendicular to the resultant, and has dot `k · l` with `k`. -/
private theorem offset_lt {a b k l q : Point} {x y : ℝ} (hbal : a + b = -(k + l))
    (hab : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) (hkl : 0 < ‖k‖ ^ 2 * ‖l‖ ^ 2 - ⟪k, l⟫ ^ 2)
    (hq : q = x • k + y • l) (hk : ⟪q, k⟫ = ⟪k, l⟫) (hl : ⟪q, l⟫ = -⟪k, l⟫)
    (h : |⟪a, q⟫| < ⟪a, b⟫) :
    √(skewCosSq a b k l) * |Real.cos (angle k l)| / Real.sin (angle k l) *
      √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) < ⟪a, b⟫ := by
  have hb : b = -(k + l) - a := by rw [← hbal]; abel
  obtain ⟨N, hN⟩ : ∃ N, N = ⟪a, k⟫ * ⟪b, l⟫ - ⟪a, l⟫ * ⟪b, k⟫ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ⟪k, l⟫ := ⟨_, rfl⟩
  have eN : N = -(⟪a, k⟫ * (m + ‖l‖ ^ 2)) + ⟪a, l⟫ * (‖k‖ ^ 2 + m) := by
    rw [hN, hb, hm]
    simp only [inner_sub_left, inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_comm k l]
    ring
  rw [hq] at hk hl h
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm k l, ← hm] at hk hl h
  rw [← hm] at hkl
  have hx : x * (‖k‖ ^ 2 * ‖l‖ ^ 2 - m ^ 2) = m * (‖l‖ ^ 2 + m) := by
    linear_combination ‖l‖ ^ 2 * hk - m * hl
  have hy : y * (‖k‖ ^ 2 * ‖l‖ ^ 2 - m ^ 2) = -(m * (‖k‖ ^ 2 + m)) := by
    linear_combination ‖k‖ ^ 2 * hl - m * hk
  have hGq : x * ⟪a, k⟫ + y * ⟪a, l⟫ = -(N * m) / (‖k‖ ^ 2 * ‖l‖ ^ 2 - m ^ 2) := by
    rw [eq_div_iff hkl.ne', eN]
    linear_combination ⟪a, k⟫ * hx + ⟪a, l⟫ * hy
  have hsab := Real.sqrt_pos.mpr hab
  have hskl := Real.sqrt_pos.mpr hkl
  have hpos : 0 < ‖k‖ * ‖l‖ := by
    have h0 : 0 < (‖k‖ * ‖l‖) ^ 2 := by nlinarith [sq_nonneg m]
    exact lt_of_le_of_ne (by positivity) fun h => by rw [← h] at h0; norm_num at h0
  have e1 : √(skewCosSq a b k l) = |N| /
      (√(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) * √(‖k‖ ^ 2 * ‖l‖ ^ 2 - m ^ 2)) := by
    unfold skewCosSq
    rw [← hN, ← hm, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_mul hab.le]
  have e2 : Real.cos (angle k l) = m / (‖k‖ * ‖l‖) := by rw [cos_angle, hm]
  have e3 : Real.sin (angle k l) = √(‖k‖ ^ 2 * ‖l‖ ^ 2 - m ^ 2) / (‖k‖ * ‖l‖) := by
    rw [eq_div_iff hpos.ne', sin_angle_mul_norm_mul_norm, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ← hm, pow_two m]
  have hsq := Real.sq_sqrt hkl.le
  have e : √(skewCosSq a b k l) * |Real.cos (angle k l)| / Real.sin (angle k l) *
      √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) = |x * ⟪a, k⟫ + y * ⟪a, l⟫| := by
    have e4 : |-(N * m) / (‖k‖ ^ 2 * ‖l‖ ^ 2 - m ^ 2)| =
        |N| * |m| / √(‖k‖ ^ 2 * ‖l‖ ^ 2 - m ^ 2) ^ 2 := by
      rw [hsq, abs_div, abs_neg, abs_mul, abs_of_pos hkl]
    rw [hGq, e4, e1, e2, e3, abs_div, abs_of_pos hpos]
    generalize √(‖k‖ ^ 2 * ‖l‖ ^ 2 - m ^ 2) = s at hskl
    generalize √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) = s' at hsab
    generalize ‖k‖ * ‖l‖ = t at hpos
    field_simp
  rw [e]
  exact h

/-- The Gram minor of two distinct area vectors is positive. -/
theorem minor_pos {v : Face → Point} (hv : AffineIndependent ℝ v) {i j : Face} (hij : i ≠ j) :
    0 < ‖steps v i‖ ^ 2 * ‖steps v j‖ ^ 2 - ⟪steps v i, steps v j⟫ ^ 2 := by
  have hm := steps_angle_mem hv hij
  have hs := Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have hi := norm_pos_iff.mpr (steps_ne_zero hv i)
  have hj := norm_pos_iff.mpr (steps_ne_zero hv j)
  have hc := cos_angle_mul_norm_mul_norm (steps v i) (steps v j)
  have h1 := Real.sin_sq_add_cos_sq (angle (steps v i) (steps v j))
  have he : ‖steps v i‖ ^ 2 * ‖steps v j‖ ^ 2 - ⟪steps v i, steps v j⟫ ^ 2 =
      (Real.sin (angle (steps v i) (steps v j)) * (‖steps v i‖ * ‖steps v j‖)) ^ 2 := by
    rw [← hc]
    linear_combination (-(‖steps v i‖ * ‖steps v j‖) ^ 2) * h1
  rw [he]
  positivity

/-- The two opposite edge lines of a nondegenerate tetrahedron are not parallel. -/
theorem skewCosSq_lt_one {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) :
    skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3)) < 1 := by
  refine lt_of_le_of_ne (skewCosSq_le_one _ _ _ _) fun h => ?_
  have g1 := minor_pos hv (σ.injective.ne (by decide : (0 : Face) ≠ 1))
  have g2 := minor_pos hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))
  unfold skewCosSq at h
  rw [div_eq_one_iff_eq (mul_pos g1 g2).ne', ← inner_cross_self, ← inner_cross_self,
    ← inner_cross] at h
  rw [← inner_cross_self] at g1
  obtain ⟨n, hn⟩ : ∃ n : Point, n = toLp 2 (ofLp (steps v (σ 0)) ⨯₃ ofLp (steps v (σ 1))) :=
    ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Point, m = toLp 2 (ofLp (steps v (σ 2)) ⨯₃ ofLp (steps v (σ 3))) :=
    ⟨_, rfl⟩
  have dot (x y : Point) : ⟪x, y⟫ = ofLp x ⬝ᵥ ofLp y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have n0 : ⟪steps v (σ 0), n⟫ = 0 := by rw [hn, dot, ofLp_toLp, dot_self_cross]
  have n1 : ⟪steps v (σ 1), n⟫ = 0 := by rw [hn, dot, ofLp_toLp, dot_cross_self]
  have m2 : ⟪steps v (σ 2), m⟫ = 0 := by rw [hm, dot, ofLp_toLp, dot_self_cross]
  rw [← hn, ← hm] at h
  rw [← hn] at g1
  -- Equality in the Cauchy--Schwarz inequality makes the two normals parallel.
  have hz : ⟪n, n⟫ • m - ⟪n, m⟫ • n = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm n m]
    linear_combination (-⟪n, n⟫) * h
  have n2 : ⟪steps v (σ 2), n⟫ = 0 := by
    have hh := congrArg (fun x : Point => ⟪steps v (σ 2), x⟫) hz
    simp only [inner_sub_right, real_inner_smul_right, m2, mul_zero, zero_sub, inner_zero_right,
      neg_eq_zero, mul_eq_zero] at hh
    refine hh.resolve_left fun h0 => ?_
    rw [h0] at h
    have hmm : 0 < ⟪m, m⟫ := by rw [hm, inner_cross_self]; exact g2
    have := mul_pos g1 hmm
    norm_num at h
    rcases h with h | h
    · rw [h] at g1; norm_num at g1
    · rw [h] at hmm; norm_num at hmm
  -- All partial sums then lie in one plane through the origin.
  have hspan := (chart_indep_rows v hv σ 0).vectorSpan_eq_top_of_card_eq_finrank_add_one
    (by rw [finrank_euclideanSpace_fin]; rfl)
  have hle : vectorSpan ℝ (Set.range (cumulativeOrdersOfSteps (steps v ∘ σ) 0)) ≤ (ℝ ∙ n)ᗮ := by
    have hp (j : Fin 4) : ⟪n, cumulativeOrdersOfSteps (steps v ∘ σ) 0 j⟫ = 0 := by
      have c0 : ⟪n, steps v (σ 0)⟫ = 0 := by rw [real_inner_comm]; exact n0
      have c1 : ⟪n, steps v (σ 1)⟫ = 0 := by rw [real_inner_comm]; exact n1
      have c2 : ⟪n, steps v (σ 2)⟫ = 0 := by rw [real_inner_comm]; exact n2
      fin_cases j
      · exact inner_zero_right n
      · exact c0
      · exact (inner_add_right _ _ _).trans (by rw [Function.comp_apply, Function.comp_apply, c0, c1, add_zero])
      · exact (inner_neg_right _ _).trans (by rw [Function.comp_apply, c2, neg_zero])
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact (inner_sub_right _ _ _).trans (by rw [hp, hp, sub_zero])
  have hmem : n ∈ (ℝ ∙ n)ᗮ := hle (by rw [hspan]; exact Submodule.mem_top)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
  exact g1.ne' hmem

/-- Squared norm from an equidistant center at the origin. -/
private theorem norm_sq_of_sphere {X O : Point} {r : ℝ} (h0 : ‖(0 : Point) - O‖ = r)
    (h : ‖X - O‖ = r) : ‖X‖ ^ 2 = 2 * ⟪X, O⟫ := by
  rw [zero_sub, norm_neg] at h0
  have h1 := norm_sub_sq_real X O
  rw [h, h0] at h1
  linarith

/-- A positive triangle has its largest-radius law of sines, a nonpositive
dot between the two retained steps, and a positive dot in the merged pair. -/
theorem positiveTriangle_relations {X Z Y O : Point} {r : ℝ}
    (B : PositiveBall (![0, X, Z] : Fin 3 → Point) O r) (hY : ‖Y - O‖ < r)
    (hY' : ‖(Z - Y) - O‖ < r) (hZ : Z ≠ 0) :
    0 < ⟪Y, Z - Y⟫ ∧ ⟪X, Z - X⟫ ≤ 0 ∧
      ‖Z‖ ^ 2 * (‖X‖ ^ 2 * ‖Z - X‖ ^ 2) =
        4 * r ^ 2 * (‖X‖ ^ 2 * ‖Z - X‖ ^ 2 - ⟪X, Z - X⟫ ^ 2) := by
  obtain ⟨hs, w, hw, -, hO⟩ := B
  have h0 : ‖(0 : Point) - O‖ = r := hs 0
  have hX := norm_sq_of_sphere h0 (hs 1)
  have hZs := norm_sq_of_sphere h0 (hs 2)
  change ‖X‖ ^ 2 = 2 * ⟪X, O⟫ at hX
  change ‖Z‖ ^ 2 = 2 * ⟪Z, O⟫ at hZs
  have hr : ‖O‖ = r := by rwa [zero_sub, norm_neg] at h0
  have hO' : O = w 1 • X + w 2 • Z := by
    rw [← hO, Fin.sum_univ_three]
    simp
  have hrsq : r ^ 2 = w 1 * ⟪X, O⟫ + w 2 * ⟪Z, O⟫ := by
    rw [← hr, ← real_inner_self_eq_norm_sq]
    nth_rw 1 [hO']
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have eX : ⟪X, O⟫ = w 1 * ‖X‖ ^ 2 + w 2 * ⟪X, Z⟫ := by
    nth_rw 1 [hO']
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have eZ : ⟪Z, O⟫ = w 1 * ⟪X, Z⟫ + w 2 * ‖Z‖ ^ 2 := by
    nth_rw 1 [hO']
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm X Z]
  have hdot : ⟪X, Z - X⟫ = ⟪X, Z⟫ - ‖X‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hdiff : ‖Z - X‖ ^ 2 = ‖Z‖ ^ 2 - 2 * ⟪X, Z⟫ + ‖X‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm X Z]
  have ht : 0 < ‖Z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hZ) 2
  have hcs : ⟪X, Z⟫ ^ 2 ≤ ‖X‖ ^ 2 * ‖Z‖ ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm X Z)) (real_inner_le_norm X Z)
  have h1 : ‖X‖ ^ 2 = 2 * (w 1 * ‖X‖ ^ 2 + w 2 * ⟪X, Z⟫) := by rw [← eX]; exact hX
  have h2 : ‖Z‖ ^ 2 = 2 * (w 1 * ⟪X, Z⟫ + w 2 * ‖Z‖ ^ 2) := by rw [← eZ]; exact hZs
  have hw1 : ‖Z‖ ^ 2 * (‖X‖ ^ 2 - ⟪X, Z⟫) =
      2 * w 1 * (‖X‖ ^ 2 * ‖Z‖ ^ 2 - ⟪X, Z⟫ ^ 2) := by
    linear_combination ‖Z‖ ^ 2 * h1 - ⟪X, Z⟫ * h2
  have hw2 : ‖X‖ ^ 2 * (‖Z‖ ^ 2 - ⟪X, Z⟫) =
      2 * w 2 * (‖X‖ ^ 2 * ‖Z‖ ^ 2 - ⟪X, Z⟫ ^ 2) := by
    linear_combination ‖X‖ ^ 2 * h2 - ⟪X, Z⟫ * h1
  have hr2 : 2 * r ^ 2 = w 1 * ‖X‖ ^ 2 + w 2 * ‖Z‖ ^ 2 := by
    rw [hrsq, hX, hZs]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hYO : ‖Y‖ ^ 2 < 2 * ⟪Y, O⟫ := by
      have h := pow_lt_pow_left₀ hY (norm_nonneg _) (by decide : 2 ≠ 0)
      rw [norm_sub_sq_real, hr] at h
      linarith
    have hYO' : ‖Z - Y‖ ^ 2 < 2 * ⟪Z - Y, O⟫ := by
      have h := pow_lt_pow_left₀ hY' (norm_nonneg _) (by decide : 2 ≠ 0)
      rw [norm_sub_sq_real, hr] at h
      linarith
    have hsum : ‖Z‖ ^ 2 = ‖Y‖ ^ 2 + 2 * ⟪Y, Z - Y⟫ + ‖Z - Y‖ ^ 2 := by
      rw [← norm_add_sq_real, add_sub_cancel]
    rw [inner_sub_left] at hYO'
    linarith
  · rw [hdot]
    have h : 0 ≤ ‖Z‖ ^ 2 * (‖X‖ ^ 2 - ⟪X, Z⟫) := by
      rw [hw1]
      exact mul_nonneg (mul_nonneg (by norm_num) (hw 1).le) (sub_nonneg.mpr hcs)
    linarith [nonneg_of_mul_nonneg_right h ht]
  · rw [hdot, hdiff]
    linear_combination ‖X‖ ^ 2 * hw1 + ‖Z‖ ^ 2 * hw2 -
      2 * (‖X‖ ^ 2 * ‖Z‖ ^ 2 - ⟪X, Z⟫ ^ 2) * hr2

/-- The remaining chart facts for a positive triangle: no obtuse vertex on the
resultant, and strict insertion of the merged pair. -/
private theorem positiveTriangle_strict {X Z Y O : Point} {r : ℝ}
    (B : PositiveBall (![0, X, Z] : Fin 3 → Point) O r) (hY : ‖Y - O‖ < r)
    (hY' : ‖(Z - Y) - O‖ < r) :
    0 ≤ ⟪X, X + (Z - X)⟫ ∧ 0 ≤ ⟪Z - X, X + (Z - X)⟫ ∧ ∃ (q : Point) (x y : ℝ),
      q = x • X + y • (Z - X) ∧ ⟪q, X⟫ = ⟪X, Z - X⟫ ∧ ⟪q, Z - X⟫ = -⟪X, Z - X⟫ ∧
        |⟪-Y, q⟫| < ⟪-Y, -(Z - Y)⟫ := by
  obtain ⟨hs, w, hw, hw1, hO⟩ := B
  have h0 : ‖(0 : Point) - O‖ = r := hs 0
  have hX := norm_sq_of_sphere h0 (hs 1)
  have hZs := norm_sq_of_sphere h0 (hs 2)
  change ‖X‖ ^ 2 = 2 * ⟪X, O⟫ at hX
  change ‖Z‖ ^ 2 = 2 * ⟪Z, O⟫ at hZs
  have hr : ‖O‖ = r := by rwa [zero_sub, norm_neg] at h0
  have hO' : O = w 1 • X + w 2 • Z := by
    rw [← hO, Fin.sum_univ_three]
    simp
  rw [Fin.sum_univ_three] at hw1
  have eX : ⟪X, O⟫ = w 1 * ‖X‖ ^ 2 + w 2 * ⟪X, Z⟫ := by
    rw [hO', inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have eZ : ⟪Z, O⟫ = w 1 * ⟪X, Z⟫ + w 2 * ‖Z‖ ^ 2 := by
    rw [hO', inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm X Z]
  have hcs : ⟪X, Z⟫ ^ 2 ≤ ‖X‖ ^ 2 * ‖Z‖ ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm X Z)) (real_inner_le_norm X Z)
  have h1 : ‖X‖ ^ 2 * (1 - 2 * w 1) = 2 * w 2 * ⟪X, Z⟫ := by linear_combination hX + 2 * eX
  have h2 : ‖Z‖ ^ 2 * (1 - 2 * w 2) = 2 * w 1 * ⟪X, Z⟫ := by linear_combination hZs + 2 * eZ
  have w0 : 0 < w 0 := hw 0
  have w1 : 0 < w 1 := hw 1
  have w2 : 0 < w 2 := hw 2
  have hp : 0 ≤ ‖X‖ ^ 2 := by positivity
  have ht : 0 ≤ ‖Z‖ ^ 2 := by positivity
  have hYO : ‖Y‖ ^ 2 < 2 * ⟪Y, O⟫ := by
    have h := pow_lt_pow_left₀ hY (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [norm_sub_sq_real, hr] at h
    linarith
  have hYO' : ‖Z - Y‖ ^ 2 < 2 * ⟪Z - Y, O⟫ := by
    have h := pow_lt_pow_left₀ hY' (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [norm_sub_sq_real, hr] at h
    linarith
  rw [norm_sub_sq_real, inner_sub_left, real_inner_comm Y Z] at hYO'
  refine ⟨?_, ?_, Z - (2 : ℝ) • O, 1 - 2 * w 1 - 2 * w 2, 1 - 2 * w 2, ?_, ?_, ?_, ?_⟩
  · rw [add_sub_cancel]
    by_contra h
    have h := not_le.mp h
    have a1 : 0 < 2 * w 1 - 1 := by
      by_contra hc
      nlinarith [mul_nonneg hp (by linarith : 0 ≤ 1 - 2 * w 1), mul_pos_of_neg_of_neg h (neg_lt_zero.mpr w2)]
    have a2 : 0 < 2 * w 2 - 1 := by
      by_contra hc
      nlinarith [mul_nonneg ht (by linarith : 0 ≤ 1 - 2 * w 2), mul_pos_of_neg_of_neg h (neg_lt_zero.mpr w1)]
    linarith
  · rw [add_sub_cancel, inner_sub_left, real_inner_self_eq_norm_sq]
    by_contra h
    have hqt : ‖Z‖ ^ 2 < ⟪X, Z⟫ := by linarith [not_le.mp h]
    have hq0 : 0 < ⟪X, Z⟫ := ht.trans_lt hqt
    have hp0 : 0 < ‖X‖ ^ 2 := by
      refine lt_of_le_of_ne hp fun he => ?_
      rw [← he] at hcs
      nlinarith [pow_pos hq0 2]
    have hqp : ⟪X, Z⟫ < ‖X‖ ^ 2 := by
      by_contra hc
      nlinarith [mul_lt_mul_of_pos_left hqt hp0, mul_le_mul_of_nonneg_right (not_lt.mp hc) hq0.le]
    have b1 : ‖X‖ ^ 2 * (1 - 2 * w 1 - 2 * w 2) < 0 := by
      nlinarith [mul_lt_mul_of_pos_left hqp w2]
    have b2 : 0 ≤ ‖Z‖ ^ 2 * (1 - 2 * w 2 - 2 * w 1) := by
      nlinarith [mul_lt_mul_of_pos_left hqt w1]
    have b3 : 1 - 2 * w 1 - 2 * w 2 < 0 := by
      by_contra hc
      linarith [mul_nonneg hp (not_lt.mp hc)]
    have b4 : ‖Z‖ ^ 2 = 0 := by
      by_contra hne
      have := mul_neg_of_pos_of_neg (lt_of_le_of_ne ht (Ne.symm hne)) b3
      linarith
    rw [b4] at h2
    linarith [mul_pos w1 hq0]
  · rw [hO']
    module
  · rw [inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm X Z, real_inner_comm X O, hX]
  · rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm X Z,
      real_inner_comm X O, real_inner_comm Z O]
    linarith
  · rw [inner_neg_neg, inner_neg_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, abs_lt]
    constructor <;> linarith

/-- The proper positive triangle has a retained chart. -/
theorem tripleChart_of_properTriangle {v : Face → Point} (hv : AffineIndependent ℝ v)
    (h : ProperTriangle v) : ∃ σ, TripleChart v σ := by
  obtain ⟨σ, O, r, B, hY, hC⟩ := h
  have hR : rawMaximum v = r := by
    let g := fun k => Classical.choice (row_exists (cumulativeOrdersOfSteps (steps v ∘ σ) k))
    have gap := triangle_pair_gap PlanarComparison.triangle_comparison
      (chart_indep_rows v hv σ 0) B hY.le hC.le (fun k => (g k).radius) (fun k => (g k).minimum)
    exact topRadius_of_chart_bounds hv σ g r gap.1 gap.2.1 gap.2.2.le
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (B.1 0).le
  have hbal := resultant_eq_neg v σ
  have hZ : steps v (σ 0) + steps v (σ 1) ≠ 0 := by
    have hinj := (chart_indep_rows v hv σ 0).injective
    have h0 : cumulativeOrdersOfSteps (steps v ∘ σ) 0 0 = 0 := rfl
    have h2 : cumulativeOrdersOfSteps (steps v ∘ σ) 0 2 = steps v (σ 0) + steps v (σ 1) := rfl
    exact fun h => absurd (hinj (h2.trans (h.trans h0.symm))) (by decide)
  obtain ⟨h1, h2, h3⟩ := positiveTriangle_relations B hY hC hZ
  have eY : steps v (σ 0) + steps v (σ 1) - -steps v (σ 2) = -steps v (σ 3) := by
    rw [eq_neg_iff_add_eq_zero, ← relabel_balance v σ]
    abel
  obtain ⟨h4, h5, q, x, y, hq, hqk, hql, hqa⟩ := positiveTriangle_strict B hY hC
  rw [eY, inner_neg_neg] at h1
  rw [add_sub_cancel_left] at h2 h3 h4 h5 hq hqk hql
  rw [eY, neg_neg, neg_neg] at hqa
  have m1 := minor_pos hv (σ.injective.ne (by decide : (0 : Face) ≠ 1))
  have m2 := minor_pos hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))
  let ρ : Equiv.Perm Face := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
  refine ⟨ρ.trans σ, h1, h2, h4, h5, offset_lt hbal m2 m1 hq hqk hql hqa, ?_⟩
  change ‖steps v (σ 2) + steps v (σ 3)‖ =
    2 * rawMaximum v * Real.sin (angle (steps v (σ 0)) (steps v (σ 1)))
  rw [resultant_norm, hR]
  exact radius_of_sq (steps_ne_zero hv _) (steps_ne_zero hv _) hr0 h3

/-- A complementary pair with nonnegative dots has the common resultant as
diameter of the largest ball. -/
theorem rawMaximum_of_pair {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (h₁ : 0 ≤ ⟪steps v (σ 0), steps v (σ 1)⟫)
    (h₂ : 0 ≤ ⟪steps v (σ 2), steps v (σ 3)⟫) :
    2 * rawMaximum v = ‖steps v (σ 0) + steps v (σ 1)‖ := by
  have e3 : steps v (σ 0) + steps v (σ 1) - -steps v (σ 2) = -steps v (σ 3) := by
    rw [eq_neg_iff_add_eq_zero, ← relabel_balance v σ]
    abel
  have hx := (midpoint_inner_le_iff (steps v (σ 0)) (steps v (σ 0) + steps v (σ 1))).mpr
    (by rwa [add_sub_cancel_left])
  have hy := (midpoint_inner_le_iff (-steps v (σ 2)) (steps v (σ 0) + steps v (σ 1))).mpr
    (by rwa [e3, inner_neg_neg])
  have hy' := (midpoint_inner_le_iff (steps v (σ 0) + steps v (σ 1) - -steps v (σ 2))
    (steps v (σ 0) + steps v (σ 1))).mpr
    (by rwa [sub_sub_cancel, e3, inner_neg_neg, real_inner_comm])
  let g := fun k => Classical.choice (row_exists (cumulativeOrdersOfSteps (steps v ∘ σ) k))
  have h0 := midpoint_fields hx hy (g 0)
  have h1 := midpoint_fields hx hy' (g 1)
  have h2 := diameter_gap_physical PlanarComparison.diameter_comparison
    (chart_indep_rows v hv σ 0) hx hy (g 2).minimum
  have h : rawMaximum v = _ := topRadius_of_chart_bounds hv σ g _ h0.1 h1.1 h2.le
  rw [h]
  ring

/-- The complementary-pair diameter with one vanishing dot has a retained chart. -/
theorem tripleChart_of_pairOneZero {v : Face → Point} (hv : AffineIndependent ℝ v)
    (h : PairOneZero v) : ∃ σ, TripleChart v σ := by
  have key (σ : Equiv.Perm Face) (h₁ : 0 < ⟪steps v (σ 0), steps v (σ 1)⟫)
      (h₂ : ⟪steps v (σ 2), steps v (σ 3)⟫ = 0) : TripleChart v σ := by
    have m1 := minor_pos hv (σ.injective.ne (by decide : (0 : Face) ≠ 1))
    have m2 := minor_pos hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))
    refine ⟨h₁, h₂.le, ?_, ?_, ?_, ?_⟩
    · rw [inner_add_right, h₂, add_zero]
      exact real_inner_self_nonneg
    · rw [inner_add_right, real_inner_comm, h₂, zero_add]
      exact real_inner_self_nonneg
    · refine offset_lt (q := 0) (x := 0) (y := 0) 
        (by rw [resultant_eq_neg v σ, neg_neg]) m1 m2 (by simp)
        (by rw [h₂, inner_zero_left]) (by rw [h₂, inner_zero_left, neg_zero]) ?_
      rwa [inner_zero_right, abs_zero]
    rw [inner_eq_zero_iff_angle_eq_pi_div_two] at h₂
    rw [h₂, Real.sin_pi_div_two, mul_one,
      rawMaximum_of_pair hv σ h₁.le (inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.mpr h₂).ge]
  obtain ⟨σ, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
  · let ρ : Equiv.Perm Face := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
    exact ⟨ρ.trans σ, key (ρ.trans σ) h₂ h₁⟩
  · exact ⟨σ, key σ h₁ h₂⟩

/-- A singleton whose neighbors all lie in its midpoint ball is the diameter of
the largest ball. -/
theorem rawMaximum_of_singleton {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face)
    (h : ∀ i : Fin 3, excess (steps v (σ 0)) (steps v (σ i.succ)) ≤ 0) :
    2 * rawMaximum v = ‖steps v (σ 0)‖ := by
  let g := fun k => Classical.choice (row_exists (cumulativeOrdersOfSteps (steps v ∘ σ) k))
  have hbal : (steps v ∘ σ) 0 + (steps v ∘ σ) 1 + (steps v ∘ σ) 2 + (steps v ∘ σ) 3 = 0 :=
    relabel_balance v σ
  have hc : ∀ k : Fin 3, ∃ i j : Fin 3, cycleFaces k 1 = i.succ ∧ cycleFaces k 3 = j.succ := by
    decide
  have hr (k : Fin 3) : (g k).radius = ‖steps v (σ 0)‖ / 2 := by
    obtain ⟨i, j, hi, hj⟩ := hc k
    exact singleton_radius_of_encloses (g k)
      (singleton_midpoint_encloses hbal k (by rw [hi]; exact h i) (by rw [hj]; exact h j))
  have h' : rawMaximum v = _ := topRadius_of_chart_bounds hv σ g _ (hr 0) (hr 1) (hr 2).le
  rw [h']
  ring

/-- A singleton diameter with one zero excess, in an adapted labelling. -/
private theorem tripleChart_of_singleton {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (hR : 2 * rawMaximum v = ‖steps v (σ 2)‖)
    (h0 : excess (steps v (σ 2)) (steps v (σ 0)) < 0)
    (h1 : excess (steps v (σ 2)) (steps v (σ 1)) < 0)
    (h3 : excess (steps v (σ 2)) (steps v (σ 3)) = 0) : TripleChart v σ := by
  have hbal := resultant_eq_neg v σ
  have hN := congrArg (fun x : Point => ‖x‖ ^ 2) hbal
  have hI := congrArg (fun x : Point => ⟪steps v (σ 2), x⟫) hbal
  simp only [norm_neg, norm_add_sq_real] at hN
  simp only [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq] at hI
  unfold excess at h0 h1 h3
  have hR0 : 0 ≤ rawMaximum v := by linarith [norm_nonneg (steps v (σ 2))]
  have hk : ⟪steps v (σ 2), steps v (σ 3)⟫ = -‖steps v (σ 3)‖ ^ 2 := by linarith
  have hk' : ⟪steps v (σ 3), steps v (σ 2)⟫ = -‖steps v (σ 3)‖ ^ 2 := by
    rw [real_inner_comm, hk]
  have hA := sq_nonneg ‖steps v (σ 2) + steps v (σ 3)‖
  rw [norm_add_sq_real] at hA
  have hJ := congrArg (fun x : Point => ⟪steps v (σ 3), x⟫) hbal
  simp only [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, hk'] at hJ
  have c1 := real_inner_comm (steps v (σ 0)) (steps v (σ 1))
  have c2 := real_inner_comm (steps v (σ 0)) (steps v (σ 2))
  have c3 := real_inner_comm (steps v (σ 1)) (steps v (σ 2))
  have c4 := real_inner_comm (steps v (σ 0)) (steps v (σ 3))
  have c5 := real_inner_comm (steps v (σ 1)) (steps v (σ 3))
  have i0 := congrArg (fun x : Point => ⟪steps v (σ 0), x⟫) hbal
  have i1 := congrArg (fun x : Point => ⟪steps v (σ 1), x⟫) hbal
  simp only [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq] at i0 i1
  have hstrict : |⟪steps v (σ 0), steps v (σ 3)⟫| < ⟪steps v (σ 0), steps v (σ 1)⟫ := by
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨by linarith, by linarith [sq_nonneg ‖steps v (σ 3)‖], ?_, ?_, ?_, ?_⟩
  · rw [inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  · rw [inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  · refine offset_lt (q := steps v (σ 3)) (x := 0) (y := 1) (by rw [hbal, neg_neg])
      (minor_pos hv (σ.injective.ne (by decide : (0 : Face) ≠ 1)))
      (minor_pos hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))) (by simp)
      (by rw [hk, hk']) (by rw [hk, real_inner_self_eq_norm_sq, neg_neg]) hstrict
  apply radius_of_sq (steps_ne_zero hv _) (steps_ne_zero hv _) hR0
  have h4 : 4 * rawMaximum v ^ 2 = ‖steps v (σ 2)‖ ^ 2 := by rw [← hR]; ring
  rw [h4, norm_add_sq_real, ← hN, hk]
  ring

/-- The singleton diameter with one further contact has a retained chart. -/
theorem tripleChart_of_singletonOneContact {v : Face → Point} (hv : AffineIndependent ℝ v)
    (h : SingletonOneContact v) : ∃ σ, TripleChart v σ := by
  obtain ⟨σ, hle, i, hi, huniq⟩ := h
  have hR := rawMaximum_of_singleton hv σ hle
  have hlt (j : Fin 3) (hj : j ≠ i) : excess (steps v (σ 0)) (steps v (σ j.succ)) < 0 :=
    lt_of_le_of_ne (hle j) fun h => hj (huniq j h)
  fin_cases i
  · let ρ : Equiv.Perm Face := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
    exact ⟨ρ.trans σ, tripleChart_of_singleton hv (σ := ρ.trans σ) hR
      (hlt 1 (by decide)) (hlt 2 (by decide)) hi⟩
  · let ρ : Equiv.Perm Face := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
    exact ⟨ρ.trans σ, tripleChart_of_singleton hv (σ := ρ.trans σ) hR
      (hlt 0 (by decide)) (hlt 2 (by decide)) hi⟩
  · let ρ : Equiv.Perm Face := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
    exact ⟨ρ.trans σ, tripleChart_of_singleton hv (σ := ρ.trans σ) hR
      (hlt 0 (by decide)) (hlt 1 (by decide)) hi⟩

/-- Every geometry with three contacts has a retained chart. -/
theorem exists_tripleChart {v : Face → Point} (hv : AffineIndependent ℝ v)
    {l : LowContactLabel} (hl : l.Holds v) (h3 : l.support = 3) : ∃ σ, TripleChart v σ := by
  cases l with
  | pairDiameter => exact absurd h3 (by decide)
  | singletonDiameter => exact absurd h3 (by decide)
  | properTriangle => exact tripleChart_of_properTriangle hv hl
  | singletonOneContact => exact tripleChart_of_singletonOneContact hv hl
  | pairOneZero => exact tripleChart_of_pairOneZero hv hl

end HearingTetrahedra.LowContact
