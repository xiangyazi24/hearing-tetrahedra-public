import HearingTetrahedra.GermFormula.BlockOpticalAverage
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Uniform asymptotic of the explicit, image-subtracted wedge kernel -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory

/-- One full, even hyperbolic integral in the Schläfli term. -/
def opticalPoleIntegral (nu z d : ℝ) : ℝ :=
  ∫ u : ℝ, exp (-z*(cosh u-1))/(d + (cosh (nu*u)-1))

/-- The hyperbolic change of variables has an exact elementary Jacobian.
This identity uses the full even integral, before either large-scale limit. -/
theorem opticalPoleIntegral_eq {nu z t d : ℝ} (ht : 0 < t)
    (hz : 2*z*t^2=1) (hd : 0 ≤ d) :
    opticalPoleIntegral nu z d = (2*t*sqrt π)*poleAverage nu 0 (t,d) := by
  let f := fun x : ℝ => 2*arsinh (t*x)
  let f' := fun x : ℝ => 2*t/(sqrt (1+(t*x)^2))
  let g := fun u : ℝ => exp (-z*(cosh u-1))/(d+(cosh (nu*u)-1))
  let den := fun x : ℝ => sqrt (1+(t*x)^2) *
    (max 0 d + (cosh (nu*(2*arsinh (t*x)))-1))
  have havg : poleAverage nu 0 (t,d) = (∫ x : ℝ, exp (-x^2) / den x) / sqrt π := rfl
  have der (x : ℝ) : HasDerivAt f (f' x) x := by
    have h := (((hasDerivAt_id x).const_mul t).arsinh).const_mul 2
    simpa [f,f',div_eq_mul_inv,smul_eq_mul,mul_left_comm,mul_comm,mul_assoc] using h
  have inj : Function.Injective f := by
    intro x y eqn
    change 2*arsinh (t*x) = 2*arsinh (t*y) at eqn
    have eqn' : t*x=t*y := arsinh_injective (by linarith)
    exact mul_left_cancel₀ ht.ne' eqn'
  have onto : Function.Surjective f := by
    intro u
    refine ⟨sinh (u/2)/t,?_⟩
    change 2*arsinh (t*(sinh (u/2)/t))=u
    rw [show t*(sinh (u/2)/t)=sinh (u/2) by field_simp,arsinh_sinh]
    ring
  have sub := integral_image_eq_integral_abs_deriv_smul
    (s := (univ : Set ℝ)) MeasurableSet.univ (fun x _ => (der x).hasDerivWithinAt) inj.injOn g
  rw [Set.image_univ,onto.range_eq] at sub
  simp only [Measure.restrict_univ] at sub
  have eval (x : ℝ) : cosh (f x)-1=2*(t*x)^2 := by
    dsimp [f]
    rw [cosh_two_mul,cosh_sq, sinh_arsinh]
    ring
  calc
    opticalPoleIntegral nu z d = ∫ x : ℝ, |f' x| • g (f x) := sub
    _ = ∫ x : ℝ, (2*t)*(exp (-x^2)/den x) := by
      apply integral_congr_ae
      filter_upwards with x
      have hs : 0 < sqrt (1+(t*x)^2) := sqrt_pos.mpr (by positivity)
      have hf : 0 ≤ f' x := div_nonneg (by positivity) hs.le
      have hx : -z*(cosh (f x)-1) = -x^2 := by
        rw [eval]; linear_combination -(x^2)*hz
      simp only [abs_of_nonneg hf,smul_eq_mul,g,hx,f',f,den,max_eq_right hd]
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ = _ := by
      rw [integral_const_mul,havg]
      have hpi := (sqrt_pos.mpr pi_pos).ne'
      field_simp

/-- The two signed pole integrals belonging to one phase. -/
def opticalPairIntegral (nu z beta : ℝ) : ℝ :=
  sin (nu*(π+beta))*opticalPoleIntegral nu z (1-cos (nu*(π+beta))) +
  sin (nu*(π-beta))*opticalPoleIntegral nu z (1-cos (nu*(π-beta)))

theorem opticalPairIntegral_eq {nu z t : ℝ} (ht : 0 < t) (hz : 2*z*t^2=1) (b : ℝ) :
    opticalPairIntegral nu z b = (2*t*sqrt π)*averagedPair nu 0 t b := by
  unfold opticalPairIntegral averagedPair
  rw [opticalPoleIntegral_eq ht hz (sub_nonneg.mpr (cos_le_one _)),
      opticalPoleIntegral_eq ht hz (sub_nonneg.mpr (cos_le_one _))]
  ring

/-- The smooth representative expressed as four Schläfli pole integrals.
The factor 16 is for integrals over the whole line; for a half-line it is 8. -/
def opticalCrossingHeat (nu : ℝ) (n : ℕ) (r s p q : ℝ) : ℝ :=
  let z := r*s/(2*(n:ℝ))
  (nu/(16*π^2*(n:ℝ))) * exp (-((r+s)^2/(4*(n:ℝ)))) *
    (opticalPairIntegral nu z (p+q)-opticalPairIntegral nu z (p-q))

theorem opticalCrossingHeat_normalized {n : ℕ} {r s : ℝ} (hn : 0 < (n:ℝ))
    (hr : 0 < r) (hs : 0 < s) (nu p q : ℝ) :
    (4*π*n)*sqrt (π*r*s/n)*exp ((r+s)^2/(4*n))*opticalCrossingHeat nu n r s p q =
      averagedDensity nu 0 (sqrt ((n:ℝ)/(r*s))) p q := by
  let t := sqrt ((n:ℝ)/(r*s))
  have ht : 0 < t := sqrt_pos.mpr (by positivity)
  have ht2 : t^2 = (n:ℝ)/(r*s) := sq_sqrt (by positivity)
  have hz : 2*(r*s/(2*(n:ℝ)))*t^2=1 := by rw [ht2]; field_simp
  have hnrm : sqrt (π*r*s/n) * t = sqrt π := by
    rw [show t = sqrt ((n:ℝ)/(r*s)) by rfl,← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have fac : (4*π*n)*sqrt (π*r*s/n)*(nu/(16*π^2*n))*(2*t*sqrt π) = nu/2 := by
    calc
      _ = (nu/(2*π))*(sqrt (π*r*s/n)*t)*sqrt π := by
        field_simp [hn.ne',pi_pos.ne'] ; ring
      _ = (nu/(2*π))*((sqrt π)^2) := by rw [hnrm]; ring
      _ = nu/2 := by rw [sq_sqrt pi_pos.le]; field_simp [pi_pos.ne']
  rw [opticalCrossingHeat,opticalPairIntegral_eq ht hz,opticalPairIntegral_eq ht hz,averagedDensity]
  change _ = nu/2*(averagedPair nu 0 t (p+q)-averagedPair nu 0 t (p-q))
  calc
    _ = ((4*π*n)*sqrt (π*r*s/n)*(nu/(16*π^2*n))*(2*t*sqrt π)) *
        (averagedPair nu 0 t (p+q)-averagedPair nu 0 t (p-q)) := by
      rw [exp_neg]
      field_simp [(exp_pos ((r+s)^2/(4*(n:ℝ)))).ne',hn.ne',pi_pos.ne']
    _ = _ := by rw [fac]

/-- Uniform asymptotic for the explicit heat representative on every
retained radial and angular window. This does not identify an arbitrary
a.e.-equal representative pointwise. -/
theorem uniform_opticalCrossingHeat (D : PlanarBlock) (U : OpticalWindows D) :
    UniformCrossingAsymptotic (opticalCrossingHeat D.nu) ‖D.q‖ D.nu
      (Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi))
      (Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi)) := by
  intro e he
  obtain ⟨d,hd,hw⟩ := averagedDensity_uniform D U he
  let c := ‖D.q‖
  have hc : 0 < c := D.speed_pos
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (16/(d^2*c^2))
  refine ⟨n₀,?_⟩
  intro n hn r hr s hs p hp q hq
  have hn' : 16/(d^2*c^2) < (n:ℝ) := hn₀.trans_le (by exact_mod_cast hn)
  have hnpos : 0 < (n:ℝ) := (by positivity : 0 < 16/(d^2*c^2)).trans hn'
  have hmn : 0 < c*n/4 := by positivity
  have hr' : 0 < r := hmn.trans_le hr.1
  have hs' : 0 < s := hmn.trans_le hs.1
  rw [opticalCrossingHeat_normalized hnpos hr' hs']
  apply le_of_lt (hw _ (sqrt_nonneg _) ?_ p hp q hq)
  rw [sqrt_lt' hd, div_lt_iff₀ (mul_pos hr' hs')]
  have hN := (div_lt_iff₀ (by positivity : 0 < d^2*c^2)).mp hn'
  have hprod : (c*n/4)*(c*n/4) ≤ r*s := mul_le_mul hr.1 hs.1 hmn.le hr'.le
  nlinarith [mul_lt_mul_of_pos_right hN hnpos,
    mul_le_mul_of_nonneg_left hprod (sq_nonneg d)]

end HearingTetrahedra.GermFormula.BlockAmplitude
