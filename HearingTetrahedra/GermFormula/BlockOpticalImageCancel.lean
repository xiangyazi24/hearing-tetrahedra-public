import HearingTetrahedra.GermFormula.BlockFullAngularKernel
import HearingTetrahedra.GermFormula.BlockOpticalHeat
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Exact full-to-half pole normalization and local image cancellation
The explicit full-line optical representative is recovered only in
the strict window. The two single-wall survival terms are therefore
the very images appearing in the double-hit balance.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory

private theorem even_integral_twice {f : ℝ → ℝ} (hf : Integrable f)
    (he : ∀ x, f (-x)=f x) :
    (∫ x, f x)=2*(∫ x in Ioi (0:ℝ), f x) := by
  have hsub : (∫ x in Iio (0:ℝ), f x) = ∫ x in Ioi (0:ℝ), f x := by
    have him : (fun x : ℝ => -x) '' Ioi 0 = Iio 0 := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact show -y < 0 from neg_lt_zero.mpr hy
      · intro hx
        exact ⟨-x,show (0:ℝ) < -x from neg_pos.mpr hx,neg_neg x⟩
    have H := integral_image_eq_integral_abs_deriv_smul
      (s:=Ioi (0:ℝ)) measurableSet_Ioi
      (fun x _ => ((hasDerivAt_id x).neg).hasDerivWithinAt)
      (neg_injective.injOn) f
    have him' : (-id : ℝ → ℝ) '' Ioi 0 = Iio 0 := him
    rw [him'] at H
    simpa [he] using H
  have h := integral_add_compl (s:=Iio (0:ℝ)) measurableSet_Iio hf
  rw [compl_Iio,integral_Ici_eq_integral_Ioi,hsub] at h
  linarith

theorem angularSchlafliJ_eq_pair {nu z : ℝ} (hn : 0<nu) (hz : 0≤z) (v : ℝ) :
    angularSchlafliJ nu z v =
      exp (-z)/2 * opticalPairIntegral nu z v := by
  have hfull (a : ℝ) :
      (∫ u in Ioi (0:ℝ), angularSignedPole nu z a u) =
        exp (-z)/2 * sin a * opticalPoleIntegral nu z (1-cos a) := by
    obtain ⟨hi,_⟩ := angularSignedPole_bound hn hz a
    have heven (u : ℝ) : angularSignedPole nu z a (-u)=angularSignedPole nu z a u := by
      unfold angularSignedPole
      rw [cosh_neg,show nu*(-u)=-(nu*u) by ring,cosh_neg]
    have he := even_integral_twice hi heven
    have hp : (∫ u, angularSignedPole nu z a u) =
        exp (-z)*sin a*opticalPoleIntegral nu z (1-cos a) := by
      unfold opticalPoleIntegral
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      unfold angularSignedPole
      rw [show -z*cosh u = -z+(-z*(cosh u-1)) by ring,exp_add]
      ring
    rw [hp] at he
    linarith
  unfold angularSchlafliJ angularPoleBracket
  simp_rw [mul_add]
  have e (a u : ℝ) : exp (-z*cosh u)*(sin a/(cosh (nu*u)-cos a)) =
      angularSignedPole nu z a u := by unfold angularSignedPole; ring
  simp_rw [e]
  rw [integral_add (angularSignedPole_bound hn hz _).1.integrableOn
    (angularSignedPole_bound hn hz _).1.integrableOn,hfull,hfull]
  unfold opticalPairIntegral
  ring

/-- On the retained window, the direct phase has one image and the sum
phase has precisely the two single-wall images. -/
theorem direct_images_strict {th z p q : ℝ}
    (ht : 0<th) (hpi : th<π) (hp : 0<p) (hq : 0<q)
    (hS : p+q<π) (hC : 2*th-p-q<π) (hD : |p-q|<2*th-π) :
    threeCell th (compactDirectAngular z) (p-q) = exp (z*cos (p-q)) ∧
    threeCell th (compactDirectAngular z) (p+q) =
      exp (z*cos (p+q))+exp (z*cos (p+q-2*th)) := by
  have h2 : π<2*th := by linarith [abs_nonneg (p-q)]
  have hd0 := (difference_image_indices ht hpi hD 0).mpr rfl
  have hd1 : ¬ |p-q-2*th|<π := by
    simpa using (not_congr (difference_image_indices ht hpi hD 1)).mpr
      (by decide : ¬ (1:ℤ)=0)
  have hdm : ¬ |p-q+2*th|<π := by
    simpa using (not_congr (difference_image_indices ht hpi hD (-1))).mpr
      (by decide : ¬ (-1:ℤ)=0)
  have hs0 : |p+q|<π := by
    simpa using
      (sum_image_indices h2 (show 0<p+q by linarith) hS (by linarith : 2*th-(p+q)<π) 0).mpr
        (Or.inl rfl)
  have hs1 : |p+q-2*th|<π := by
    simpa using
      (sum_image_indices h2 (show 0<p+q by linarith) hS (by linarith : 2*th-(p+q)<π) 1).mpr
        (Or.inr rfl)
  have hsm : ¬ |p+q+2*th|<π := by
    simpa using (not_congr (sum_image_indices h2 (show 0<p+q by linarith) hS
      (by linarith : 2*th-(p+q)<π) (-1))).mpr
      (by decide : ¬ ((-1:ℤ)=0 ∨ (-1:ℤ)=1))
  constructor
  · simp [threeCell,compactDirectAngular,hd1,hdm,show |p-q|<π by linarith]
  · simp [threeCell,compactDirectAngular,hs0,hs1,hsm,add_comm]

/-- Exact Brownian density factor for the angular kernel. -/
def brownianWedgeFormula (th : ℝ) (n : ℕ) (r s p q : ℝ) : ℝ :=
  (1/(4*π*(n:ℝ))) * exp (-(r^2+s^2)/(4*(n:ℝ))) *
    blockAngularKernel th (r*s/(2*(n:ℝ))) p q

/-- The direct-minus-two-reflections residue is exactly the optical
kernel. All factors refer to
Lebesgue area and generator Δ. -/
theorem brownianWedge_strict_images {th r s p q : ℝ} {n : ℕ}
    (hn : 0<n) (hr : 0<r) (hs : 0<s) (ht : 0<th) (hpi : th<π)
    (hp : 0<p) (hq : 0<q) (hS : p+q<π) (hC : 2*th-p-q<π)
    (hD : |p-q|<2*th-π) :
    let z := r*s/(2*(n:ℝ))
    let c := (1/(4*π*(n:ℝ)))*exp (-(r^2+s^2)/(4*(n:ℝ)))
    brownianWedgeFormula th n r s p q =
      c*exp (z*cos (p-q))-c*exp (z*cos (p+q))-
        c*exp (z*cos (p+q-2*th))+opticalCrossingHeat (π/th) n r s p q := by
  dsimp only
  let z := r*s/(2*(n:ℝ))
  have hz : 0<z := by dsimp [z]; positivity
  have hnu : 0<π/th := div_pos pi_pos ht
  obtain ⟨hd,hS'⟩ := direct_images_strict ht hpi hp hq hS hC hD (z:=z)
  unfold brownianWedgeFormula blockAngularKernel
  change _*_*(threeCell th (compactDirectAngular z) (p-q)-
    threeCell th (compactDirectAngular z) (p+q)-
    (angularSchlafliJ (π/th) z (p-q)-angularSchlafliJ (π/th) z (p+q))/(2*th)) = _
  rw [hd,hS',angularSchlafliJ_eq_pair hnu hz.le,angularSchlafliJ_eq_pair hnu hz.le]
  unfold opticalCrossingHeat
  have eh : exp (-((r+s)^2/(4*(n:ℝ)))) =
      exp (-(r^2+s^2)/(4*(n:ℝ))) * exp (-z) := by
    rw [← exp_add]
    congr 1
    dsimp [z]; ring
  rw [eh]
  try simp only [show r*s/(2*(n:ℝ)) = z from rfl]
  field_simp [ht.ne', pi_pos.ne',show (n:ℝ)≠0 by exact_mod_cast hn.ne']; ring

end HearingTetrahedra.GermFormula.BlockAmplitude
