import HearingTetrahedra.CrossMoment.OUJet
import Mathlib.Analysis.Complex.Exponential

/-! # Compensation of the exact finite Gaussian transition

The conditional remainder is produced from an ordinary pointwise quadratic
Taylor approximation and the generator equation on the guard. All bounds are
uniform in the mesh. Freezing at a mesh exit is not continuous killing.
-/
noncomputable section
namespace HearingTetrahedra.CrossMoment.OUStopped
open MeasureTheory
open scoped BigOperators

private theorem exp_error {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1) :
    |Real.exp (-u)-1+u| ≤ u^2 := by
  have H := Real.norm_exp_sub_one_sub_id_le (x:=-u)
    (show ‖-u‖ ≤ 1 by simpa only [Real.norm_eq_abs,abs_neg,abs_of_nonneg hu] using h1)
  simpa only [Real.norm_eq_abs,abs_neg,abs_of_nonneg hu,sub_neg_eq_add] using H

private theorem product_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem four_abs (a b c d : ℝ) :
    |a+b+c-d| ≤ |a|+|b|+|c|+|d| := by
  rw [sub_eq_add_neg]
  calc
    _ ≤ |a+b+c|+|-d| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg]
      exact add_le_add (abs_add_three a b c) le_rfl

/-- The averaged quadratic polynomial differs from the desired unweighted
one-step eigenvalue by at most a uniform multiple of h². The four real
inputs are value, drift pairing, radial Hessian contraction and trace. -/
theorem quadratic_compensation {h lam M f G B D : ℝ}
    (hh : 0 ≤ h) (hh2 : 2*h ≤ 1) (hlam : 0 ≤ lam) (hlamh : lam*h ≤ 1)
    (hf : |f| ≤ M) (hg : |G| ≤ M) (hb : |B| ≤ M) (hd : |D| ≤ M)
    (generator : D-G = -lam*f) :
    |f+drift h*G+(drift h^2*B+spread h^2*D)/2 - Real.exp (-(lam*h))*f| ≤
      (M*(7/2+lam^2))*h^2 := by
  have ha : |drift h+h| ≤ h^2 := exp_error hh (by linarith)
  have hb2 : |spread h^2-2*h| ≤ 4*h^2 := by
    rw [spread_sq hh, show 1-Real.exp (-2*h)-2*h = -(Real.exp (-(2*h))-1+2*h) by
      rw [show -2*h=-(2*h) by ring]; ring,abs_neg]
    calc
      _ ≤ (2*h)^2 := exp_error (by positivity) hh2
      _ = _ := by ring
  have ha2 : |drift h^2| ≤ h^2 := by
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs (drift h)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_drift_le hh) 2
  have ll := exp_error (mul_nonneg hlam hh) hlamh
  have e1 := product_bound ha hg
  have e2 := product_bound ha2 hb
  have e3 := product_bound hb2 hd
  have e4 := product_bound ll hf
  have e2' : |drift h^2*B/2| ≤ h^2*M/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right e2 (by norm_num)
  have e3' : |(spread h^2-2*h)*D/2| ≤ (4*h^2)*M/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right e3 (by norm_num)
  have split : f+drift h*G+(drift h^2*B+spread h^2*D)/2-Real.exp (-(lam*h))*f =
      (drift h+h)*G + drift h^2*B/2 + (spread h^2-2*h)*D/2 -
        (Real.exp (-(lam*h))-1+lam*h)*f := by linear_combination h * generator
  rw [split]
  calc
    _ ≤ _ := four_abs _ _ _ _
    _ ≤ h^2*M+h^2*M/2+(4*h^2)*M/2+(lam*h)^2*M := add_le_add
      (add_le_add (add_le_add e1 e2') e3') e4
    _ = _ := by ring

/-- The ordinary second-order Taylor polynomial at x evaluated at y. -/
def spatialJet (x y : Plane) (f : ℝ) (g : Plane) (H : Fin 2 → Fin 2 → ℝ) : ℝ :=
  f+(∑ i, g i*(y i-x i))+(1/2:ℝ)*∑ i, ∑ j, H i j*((y i-x i)*(y j-x j))

/-- Deterministic data on a bounded guard. Taylor expansion is needed at
all endpoints y, since a Gaussian jump can leave the guard in one step.
The generator identity is needed only at the starting point x in D. -/
structure GuardJets (D : Set Plane) (lam R L M : ℝ) (f : Plane → ℝ)
    (g : Plane → Plane) (H : Plane → Fin 2 → Fin 2 → ℝ) : Prop where
  radius : ∀ x ∈ D, ∀ i, |x i| ≤ R
  value : ∀ x ∈ D, |f x| ≤ M
  driftBound : ∀ x ∈ D, |driftPair x (g x)| ≤ M
  radialBound : ∀ x ∈ D, |radialHessian x (H x)| ≤ M
  traceBound : ∀ x ∈ D, |traceHessian (H x)| ≤ M
  generator : ∀ x ∈ D, traceHessian (H x)-driftPair x (g x) = -lam*f x
  remainder : ∀ x ∈ D, ∀ y, |f y-spatialJet x y (f x) (g x) (H x)| ≤
    L*(∑ i, |y i-x i|)^3

/-- A constant using an ordinary finite Gaussian third absolute moment. -/
def compensationCost (lam R L M : ℝ) : ℝ := Real.exp lam *
  (L*(∫ z, cubicEnvelope R z ∂noise)+M*(7/2+lam^2))

theorem compensationCost_nonneg {lam R L M : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    0 ≤ compensationCost lam R L M := by
  have e : 0 ≤ ∫ z, cubicEnvelope R z ∂noise := integral_nonneg fun z =>
    pow_nonneg (Finset.sum_nonneg fun i _ => show 0 ≤ R+2*|z i| by positivity) 3
  unfold compensationCost
  positivity

/-- The one-step estimate for the two-normal OU integral follows. -/
theorem compensated_step {D : Set Plane} {h lam R L M : ℝ}
    (hh : 0 ≤ h) (hh2 : 2*h ≤ 1) (hlam : 0 ≤ lam) (hlamh : lam*h ≤ 1)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hM : 0 ≤ M)
    {f : Plane → ℝ} (hf : Test f) {g : Plane → Plane} {H : Plane → Fin 2 → Fin 2 → ℝ}
    (b : GuardJets D lam R L M f g H) {x : Plane} (hx : x ∈ D) :
    |Real.exp (lam*h)*(∫ z, f (jump h x z) ∂noise)-f x| ≤
      compensationCost lam R L M*h*Real.sqrt h := by
  let I := ∫ z, f (jump h x z) ∂noise
  let P := prediction h x (f x) (g x) (H x)
  let J := L*(∫ z, cubicEnvelope R z ∂noise)
  let C := M*(7/2+lam^2)
  have h1 : h ≤ 1 := by linarith
  have tay (z : Plane) : |f (jump h x z)-jet h x (f x) (g x) (H x) z| ≤
      L*(∑ i, |delta h x z i|)^3 := by
    simpa only [jet,spatialJet,delta_eq] using b.remainder x hx (jump h x z)
  have e1 : |I-P| ≤ J*(h*Real.sqrt h) :=
    jet_residual hh h1 hR hL hf x (g x) (H x) (b.radius x hx) tay
  have e2 : |P-Real.exp (-(lam*h))*f x| ≤ C*h^2 :=
    quadratic_compensation hh hh2 hlam hlamh (b.value x hx) (b.driftBound x hx)
      (b.radialBound x hx) (b.traceBound x hx) (b.generator x hx)
  have hsh : h ≤ Real.sqrt h := (sq_le_sq₀ hh (Real.sqrt_nonneg h)).mp
    (by nlinarith only [Real.sq_sqrt hh,mul_nonneg hh (sub_nonneg.mpr h1)])
  have e22 : C*h^2 ≤ C*(h*Real.sqrt h) := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ C by dsimp [C]; positivity)
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hsh hh
  have A : |I-Real.exp (-(lam*h))*f x| ≤ (J+C)*(h*Real.sqrt h) := by
    calc
      _ = |(I-P)+(P-Real.exp (-(lam*h))*f x)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add e1 (e2.trans e22))
      _ = _ := by ring
  have wpos := Real.exp_pos (lam*h)
  have wle : Real.exp (lam*h) ≤ Real.exp lam := Real.exp_le_exp.mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hlam)
  change |Real.exp (lam*h)*I-f x| ≤ _
  calc
    _ = |Real.exp (lam*h)*(I-Real.exp (-(lam*h))*f x)| := by
      rw [mul_sub,←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    _ = Real.exp (lam*h)*|I-Real.exp (-(lam*h))*f x| := by rw [abs_mul,abs_of_pos wpos]
    _ ≤ Real.exp lam*((J+C)*(h*Real.sqrt h)) := mul_le_mul wle A (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by dsimp [compensationCost,J,C]; ring

/-- Killing at the first sampled exit leaves an explicit terminal-payoff
error. -/
theorem compensated_grid_killed {D : Set Plane} (hD : MeasurableSet D) {h lam R L M : ℝ}
    (hh : 0 ≤ h) (hh2 : 2*h ≤ 1) (hlam : 0 ≤ lam) (hlamh : lam*h ≤ 1)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hM : 0 ≤ M)
    {f : Plane → ℝ} (hf : Test f) {g : Plane → Plane} {H : Plane → Fin 2 → Fin 2 → ℝ}
    (b : GuardJets D lam R L M f g H) (n : ℕ) (x : Plane) :
    |evolve D h (Real.exp (lam*h)) (D.indicator f) n x-f x| ≤
      (n:ℝ)*(Real.exp (lam*h))^n*(compensationCost lam R L M*h*Real.sqrt h) +
      (Real.exp (lam*h))^n * evolve D h 1 (Dᶜ.indicator (fun y => |f y|)) n x :=
  killed_error hD (Real.one_le_exp_iff.mpr (mul_nonneg hlam hh))
    (mul_nonneg (mul_nonneg (compensationCost_nonneg hR hL hM) hh) (Real.sqrt_nonneg _)) hf
    (fun _ hx => compensated_step hh hh2 hlam hlamh hR hL hM hf b hx) n x

end HearingTetrahedra.CrossMoment.OUStopped
