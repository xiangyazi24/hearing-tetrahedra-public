import HearingTetrahedra.CrossMoment.OUBridge
import Mathlib.Tactic

/-! # Exact Gaussian transition and conditional midpoint identities

The transition has variance one in equilibrium; its generator is
`Δ - x · ∇`.  The density is relative to two-dimensional Lebesgue
measure. The identities below are pointwise.
-/

noncomputable section
namespace HearingTetrahedra.CrossMoment.OUGaussianKernel
open scoped BigOperators

abbrev Plane := Fin 2 → ℝ

/-- Squared Euclidean length in Cartesian coordinates. -/
def sq (x : Plane) : ℝ := ∑ i, (x i)^2

/-- Isotropic normal density in two dimensions, parametrized by variance. -/
def normal (v : ℝ) (x : Plane) : ℝ :=
  Real.exp (-sq x / (2*v)) / (2*Real.pi*v)

/-- One exact OU transition, parametrized by its contraction factor. -/
def density (a : ℝ) (x y : Plane) : ℝ :=
  normal (1-a^2) (fun i => y i-a*x i)

/-- Unnormalized invariant Gaussian density. -/
def weight (x : Plane) : ℝ := Real.exp (-sq x/2)

/-- The variance is positive for any strictly contractive positive factor. -/
theorem variance_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 < 1-a^2 := by
  nlinarith [mul_pos (sub_pos.mpr ha1) (show 0 < 1+a by linarith)]

theorem density_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (x y : Plane) :
    0 < density a x y := by
  have hv := variance_pos ha ha1
  unfold density normal
  exact div_pos (Real.exp_pos _) (by positivity : 0 < 2*Real.pi*(1-a^2))

/-- Exact detailed balance, with the *unnormalized* invariant density
used in the radial-angular Hilbert basis. -/
theorem detailed_balance {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (x y : Plane) :
    weight x * density a x y = weight y * density a y x := by
  have h := (variance_pos ha ha1).ne'
  have e : -sq x/2 + (-sq (fun i => y i-a*x i)/(2*(1-a^2))) =
      -sq y/2 + (-sq (fun i => x i-a*y i)/(2*(1-a^2))) := by
    unfold sq
    simp only [Fin.sum_univ_two]
    field_simp [h]
    ring
  unfold weight density normal
  simp only [← mul_div_assoc, ← Real.exp_add, e]

/-- Conditional variance of the midpoint of two successive OU steps. -/
def middleVariance (a b : ℝ) : ℝ :=
  (1-a^2)*(1-b^2)/(1-(a*b)^2)

/-- Conditional midpoint mean for given first and last positions. -/
def middleMean (a b : ℝ) (x z : Plane) (i : Fin 2) : ℝ :=
  (a*(1-b^2)*x i+b*(1-a^2)*z i)/(1-(a*b)^2)

theorem product_contraction {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) : 0 < a*b ∧ a*b < 1 :=
  ⟨mul_pos ha hb, by nlinarith [mul_pos ha (sub_pos.mpr hb1)]⟩

theorem middleVariance_pos {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) : 0 < middleVariance a b := by
  have hab := product_contraction ha ha1 hb hb1
  exact div_pos (mul_pos (variance_pos ha ha1) (variance_pos hb hb1))
    (variance_pos hab.1 hab.2)

/-- Completion of the square for one scalar coordinate. -/
theorem conditional_square {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (x y z : ℝ) :
    (y-a*x)^2/(1-a^2) + (z-b*y)^2/(1-b^2) =
      (z-a*b*x)^2/(1-(a*b)^2) +
      (y-(a*(1-b^2)*x+b*(1-a^2)*z)/(1-(a*b)^2))^2/
        middleVariance a b := by
  have hab := product_contraction ha ha1 hb hb1
  unfold middleVariance
  have h1 : 1-a^2 ≠ 0 := (variance_pos ha ha1).ne'
  have h2 : 1-b^2 ≠ 0 := (variance_pos hb hb1).ne'
  have h3 : 1-(a*b)^2 ≠ 0 := (variance_pos hab.1 hab.2).ne'
  have h4 : 1-a^2*b^2 ≠ 0 := by rwa [← mul_pow]
  field_simp [h1, h2, h3, h4]
  ring

/-- Exact midpoint conditional density. This factorization is valid at
every endpoint including identical endpoints. The conditional factor can
therefore be glued before taking decreasing limits of survival events. -/
theorem midpoint_factorization {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (x y z : Plane) :
    density a x y * density b y z =
      density (a*b) x z *
        normal (middleVariance a b) (fun i => y i-middleMean a b x z i) := by
  have hab := product_contraction ha ha1 hb hb1
  have hvA := variance_pos ha ha1
  have hvB := variance_pos hb hb1
  have hvAB := variance_pos hab.1 hab.2
  have hvM := middleVariance_pos ha ha1 hb hb1
  have e : -sq (fun i => y i-a*x i)/(2*(1-a^2)) +
      -sq (fun i => z i-b*y i)/(2*(1-b^2)) =
      -sq (fun i => z i-(a*b)*x i)/(2*(1-(a*b)^2)) +
      -sq (fun i => y i-middleMean a b x z i)/(2*middleVariance a b) := by
    unfold sq middleMean
    simp only [Fin.sum_univ_two]
    have h0 := conditional_square ha ha1 hb hb1 (x 0) (y 0) (z 0)
    have h1 := conditional_square ha ha1 hb hb1 (x 1) (y 1) (z 1)
    have H (u v : ℝ) : -u/(2*v) = -(u/v)/2 := by
      rw [mul_comm 2 v, ← div_div, neg_div]
    simp only [H, add_div] at h0 h1 ⊢
    linarith only [h0,h1]
  have vprod : (1-a^2)*(1-b^2) =
      (1-(a*b)^2)*middleVariance a b := by
    unfold middleVariance
    have h3 : 1-a^2*b^2 ≠ 0 := by
      rw [← mul_pow]; exact hvAB.ne'
    have h4 : 1-(a*b)^2 ≠ 0 := hvAB.ne'
    field_simp [h3, h4]
  unfold density normal
  rw [div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, e]
  congr 1
  calc
    (2*Real.pi*(1-a^2))*(2*Real.pi*(1-b^2)) =
        (2*Real.pi)^2*((1-a^2)*(1-b^2)) := by ring
    _ = (2*Real.pi*(1-(a*b)^2))*(2*Real.pi*middleVariance a b) := by rw [vprod]; ring

end HearingTetrahedra.CrossMoment.OUGaussianKernel
