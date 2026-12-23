import HearingTetrahedra.PairedAreas.Kernel
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The lateral rectangle identity

The change in the lateral terms is a rectangular difference. The mixed derivative is the
difference of two Hessian values. Rolle's theorem converts its strict sign into the equality
criterion for the four lateral terms.
-/

noncomputable section

namespace HearingTetrahedra.PairedAreas

/-- The lateral contribution for squared transverse lengths `a` and `b`,
transverse dot product `t`, and axial components `p` and `q`. -/
def lateral (a b t p q : ℝ) : ℝ :=
  let z := Real.sqrt (a + p ^ 2) * Real.sqrt (b + q ^ 2)
  z * edgeProfile ((p * q + t) / z)

/-- The length of a vector with squared transverse length `a` and axial component `p`. -/
private def sideLength (a p : ℝ) : ℝ := Real.sqrt (a + p ^ 2)

/-- The axial component of the unit vector. -/
private def axialRatio (a p : ℝ) : ℝ := p / sideLength a p

/-- The cosine between the two lateral vectors. -/
private def lateralCosine (a b t p q : ℝ) : ℝ :=
  (p * q + t) / (sideLength a p * sideLength b q)

/-- A positive squared transverse length gives a positive vector length. -/
private theorem sideLength_pos {a : ℝ} (ha : 0 < a) (p : ℝ) : 0 < sideLength a p :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg ha (sq_nonneg p))

/-- The squared length is the sum of the squared transverse and axial lengths. -/
private theorem sideLength_sq {a : ℝ} (ha : 0 < a) (p : ℝ) :
    sideLength a p ^ 2 = a + p ^ 2 :=
  Real.sq_sqrt (add_nonneg ha.le (sq_nonneg p))

/-- The squared transverse component after normalization. -/
private theorem axial_complement {a p : ℝ} (ha : 0 < a) :
    1 - axialRatio a p ^ 2 = a / sideLength a p ^ 2 := by
  have hn := pow_ne_zero 2 (sideLength_pos ha p).ne'
  unfold axialRatio
  rw [div_pow]
  apply (eq_div_iff hn).2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hn, sideLength_sq ha]
  ring

/-- The axial component of the unit vector has square strictly below one. -/
private theorem axial_sq_lt_one {a p : ℝ} (ha : 0 < a) : axialRatio a p ^ 2 < 1 :=
  sub_pos.mp (by
    rw [axial_complement ha]
    exact div_pos ha (sq_pos_of_pos (sideLength_pos ha p)))

/-- A strictly positive transverse Gram determinant keeps the lateral angle
cosine in the open unit interval. -/
private theorem lateralCosine_mem {a b t p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ^ 2 < a * b) : lateralCosine a b t p q ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hz := mul_pos (sideLength_pos ha p) (sideLength_pos hb q)
  have hquad : 0 ≤ a * q ^ 2 + b * p ^ 2 - 2 * t * p * q := by
    apply (mul_nonneg_iff_of_pos_left ha).mp
    calc
      0 ≤ (a * q - t * p) ^ 2 + (a * b - t ^ 2) * p ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_pos.mpr ht).le (sq_nonneg _))
      _ = a * (a * q ^ 2 + b * p ^ 2 - 2 * t * p * q) := by ring
  have hsq : (p * q + t) ^ 2 < (sideLength a p * sideLength b q) ^ 2 := by
    rw [mul_pow, sideLength_sq ha, sideLength_sq hb]
    nlinarith only [hquad, ht]
  have hc : lateralCosine a b t p q ^ 2 < 1 := by
    unfold lateralCosine
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hz), one_mul]
    exact hsq
  exact abs_lt_of_sq_lt_sq' (by simpa only [one_pow] using hc) zero_le_one

/-- Differentiating the vector length in the axial direction gives the axial ratio. -/
private theorem sideLength_deriv {a p : ℝ} (ha : 0 < a) :
    HasDerivAt (sideLength a) (axialRatio a p) p := by
  have hp : 0 < a + p ^ 2 := add_pos_of_pos_of_nonneg ha (sq_nonneg p)
  refine ((((hasDerivAt_id' p).fun_pow 2).const_add a).sqrt hp.ne').congr_deriv ?_
  unfold axialRatio sideLength
  field_simp [Real.sqrt_ne_zero'.mpr hp]
  ring

/-- The angle cosine is symmetric in its two vectors. -/
private theorem lateralCosine_comm (a b t p q : ℝ) :
    lateralCosine a b t p q = lateralCosine b a t q p := by
  simp only [lateralCosine, mul_comm]

/-- The first axial derivative of the cosine is the projection of the other
unit vector's axial component onto the tangent direction. -/
private theorem lateralCosine_deriv_left {a b t p q : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun v => lateralCosine a b t v q)
      ((axialRatio b q - axialRatio a p * lateralCosine a b t p q) / sideLength a p) p := by
  have hnum : HasDerivAt (fun v => v * q + t) q p := by
    simpa only [one_mul] using ((hasDerivAt_id' p).mul_const q).add_const t
  have hden := (sideLength_deriv (p := p) ha).mul_const (sideLength b q)
  have hz := mul_pos (sideLength_pos ha p) (sideLength_pos hb q)
  refine (hnum.fun_div hden hz.ne').congr_deriv ?_
  unfold axialRatio lateralCosine
  field_simp [(sideLength_pos ha p).ne', (sideLength_pos hb q).ne']

/-- The second axial derivative follows by exchanging the two vectors. -/
private theorem lateralCosine_deriv_right {a b t p q : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (lateralCosine a b t p)
      ((axialRatio a p - axialRatio b q * lateralCosine a b t p q) / sideLength b q) q := by
  have hd := lateralCosine_deriv_left (t := t) (p := q) (q := p) hb ha
  have hfun : (fun v => lateralCosine b a t v p) = lateralCosine a b t p :=
    funext fun v => lateralCosine_comm b a t v p
  rw [hfun, lateralCosine_comm b a t q p] at hd
  exact hd

/-- The intercept of the tangent to the edge profile at its argument. -/
private def profileIntercept (x : ℝ) : ℝ := edgeProfile x - x * edgeSlope x

/-- The derivative of the tangent intercept is minus the argument times curvature. -/
private theorem profileIntercept_deriv {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt profileIntercept (-(x * edgeCurvature x)) x := by
  refine ((edgeProfile_deriv hx).sub ((hasDerivAt_id' x).fun_mul (edgeSlope_deriv hx))).congr_deriv ?_
  ring

/-- The first axial derivative of the lateral edge contribution. -/
private def lateralPartial (a b t p q : ℝ) : ℝ :=
  axialRatio a p * sideLength b q * profileIntercept (lateralCosine a b t p q) +
    q * edgeSlope (lateralCosine a b t p q)

/-- Differentiating the lateral contribution in its first axial component. -/
private theorem lateral_deriv_left {a b t p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ^ 2 < a * b) :
    HasDerivAt (fun v => lateral a b t v q) (lateralPartial a b t p q) p := by
  have hx := lateralCosine_mem (p := p) (q := q) ha hb ht
  have hc := (edgeProfile_deriv hx).comp p
    (lateralCosine_deriv_left (t := t) (p := p) (q := q) ha hb)
  have hl := (sideLength_deriv (p := p) ha).mul_const (sideLength b q)
  refine (hl.fun_mul hc).congr_deriv ?_
  unfold lateralPartial profileIntercept axialRatio
  simp only [Function.comp_apply]
  field_simp [(sideLength_pos ha p).ne', (sideLength_pos hb q).ne']
  ring

/-- The mixed axial derivative of the lateral term is the Hessian kernel. -/
private theorem lateralPartial_deriv_right {a b t p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ^ 2 < a * b) :
    HasDerivAt (lateralPartial a b t p)
      (hessian (axialRatio a p) (axialRatio b q) (lateralCosine a b t p q)) q := by
  have hx := lateralCosine_mem (p := p) (q := q) ha hb ht
  have hc := lateralCosine_deriv_right (t := t) (p := p) (q := q) ha hb
  have hi := (profileIntercept_deriv hx).comp q hc
  have hs := (edgeSlope_deriv hx).comp q hc
  have hl := (sideLength_deriv (p := q) hb).const_mul (axialRatio a p)
  refine ((hl.fun_mul hi).add ((hasDerivAt_id' q).fun_mul hs)).congr_deriv ?_
  unfold hessian profileIntercept axialRatio
  simp only [Function.comp_apply]
  field_simp [(sideLength_pos ha p).ne', (sideLength_pos hb q).ne']
  ring

/-- A positive transverse dot product gives a strictly larger mixed derivative
than its reversal. -/
private theorem lateral_hessian_lt {a b t p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ^ 2 < a * b) (htpos : 0 < t) :
    hessian (axialRatio a p) (axialRatio b q) (lateralCosine a b (-t) p q) <
      hessian (axialRatio a p) (axialRatio b q) (lateralCosine a b t p q) := by
  let z := sideLength a p * sideLength b q
  have hz : 0 < z := mul_pos (sideLength_pos ha p) (sideLength_pos hb q)
  have hu : (t / z) ^ 2 < (1 - axialRatio a p ^ 2) * (1 - axialRatio b q ^ 2) := by
    rw [axial_complement ha, axial_complement hb, div_mul_div_comm, ← mul_pow, div_pow]
    exact div_lt_div_of_pos_right ht (sq_pos_of_pos hz)
  have hplus : lateralCosine a b t p q = axialRatio a p * axialRatio b q + t / z := by
    unfold lateralCosine axialRatio z
    rw [div_mul_div_comm, add_div]
  have hminus : lateralCosine a b (-t) p q = axialRatio a p * axialRatio b q - t / z := by
    unfold lateralCosine axialRatio z
    rw [div_mul_div_comm, add_div, neg_div, sub_eq_add_neg]
  rw [hplus, hminus]
  exact hessian_lt (div_pos htpos hz) hu (axial_sq_lt_one ha) (axial_sq_lt_one hb)

/-- The mixed derivative of the difference is nonzero whenever the transverse
dot product is nonzero. -/
private theorem lateral_hessian_sub_ne_zero {a b t p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ^ 2 < a * b) (htne : t ≠ 0) :
    hessian (axialRatio a p) (axialRatio b q) (lateralCosine a b t p q) -
      hessian (axialRatio a p) (axialRatio b q) (lateralCosine a b (-t) p q) ≠ 0 := by
  rcases lt_or_gt_of_ne htne with hneg | hpos
  · have ht' : (-t) ^ 2 < a * b := by rwa [neg_sq]
    have h := lateral_hessian_lt (p := p) (q := q) ha hb ht' (neg_pos.mpr hneg)
    rw [neg_neg] at h
    exact (sub_neg.mpr h).ne
  · exact (sub_pos.mpr (lateral_hessian_lt ha hb ht hpos)).ne'

/-- A differentiable function with equal values at two distinct real points
has a zero derivative between them. -/
private theorem exists_derivative_zero {f f' : ℝ → ℝ} {p r : ℝ} (hpr : p ≠ r)
    (he : f p = f r) (hf : ∀ x, HasDerivAt f (f' x) x) : ∃ x, f' x = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  rcases lt_or_gt_of_ne hpr with h | h
  · obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_zero h hc.continuousOn he (fun x _ => hf x)
    exact ⟨x, hx⟩
  · obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_zero h hc.continuousOn he.symm (fun x _ => hf x)
    exact ⟨x, hx⟩

/-- Equality of the four lateral contributions under transverse sign reversal
forces a zero transverse dot product or equality of one pair of axial components. -/
theorem rectangle_eq {a b t p r q s : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ^ 2 < a * b)
    (he : lateral a b t p q + lateral a b (-t) p s + lateral a b (-t) r q + lateral a b t r s =
      lateral a b (-t) p q + lateral a b t p s + lateral a b t r q + lateral a b (-t) r s) :
    t = 0 ∨ p = r ∨ q = s := by
  by_cases htne : t = 0
  · exact Or.inl htne
  by_cases hpr : p = r
  · exact Or.inr (Or.inl hpr)
  by_cases hqs : q = s
  · exact Or.inr (Or.inr hqs)
  exfalso
  have ht' : (-t) ^ 2 < a * b := by rwa [neg_sq]
  let f (x y : ℝ) := lateral a b t x y - lateral a b (-t) x y
  let g (x y : ℝ) := lateralPartial a b t x y - lateralPartial a b (-t) x y
  have hf : ∀ x y, HasDerivAt (fun v => f v y) (g x y) x := fun x y =>
    (lateral_deriv_left (p := x) (q := y) ha hb ht).sub (lateral_deriv_left ha hb ht')
  have hends : f p q - f p s = f r q - f r s := by
    dsimp only [f]
    linear_combination he
  obtain ⟨x, hx⟩ := exists_derivative_zero hpr hends (fun x => (hf x q).sub (hf x s))
  have hends' : g x q = g x s := sub_eq_zero.mp hx
  have hg (y : ℝ) : HasDerivAt (g x)
      (hessian (axialRatio a x) (axialRatio b y) (lateralCosine a b t x y) -
        hessian (axialRatio a x) (axialRatio b y) (lateralCosine a b (-t) x y)) y :=
    (lateralPartial_deriv_right (p := x) (q := y) ha hb ht).sub
      (lateralPartial_deriv_right ha hb ht')
  obtain ⟨y, hy⟩ := exists_derivative_zero hqs hends' hg
  exact lateral_hessian_sub_ne_zero ha hb ht htne hy

end HearingTetrahedra.PairedAreas
