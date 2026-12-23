import HearingTetrahedra.Wave.WedgeFront.HankelCoefficients
import HearingTetrahedra.Wave.WedgeFront.BesselSeries
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Weber's Gaussian product integral

For positive order, time and both radii, the radial measure is `t dt`.
The absolute sum of integrals is obtained by the same coefficient identity as
the signed sum, at positive rather than negative exponential parameters. This
avoids using a pointwise quadratic-exponential estimate as a majorant at small
heat times. No spectral or Hilbert-space input is used.
-/

noncomputable section

open Real Set MeasureTheory
open scoped BigOperators

namespace HearingTetrahedra.Wave.LocalModel

open WedgeFront

private def fac (n : ℕ) : ℝ := n.factorial
private def gc (v : ℝ) (n : ℕ) : ℝ := Real.Gamma (v + n + 1)
private def powerTerm (x : ℝ) (n : ℕ) := x^n / fac n
private def diagTerm (v z : ℝ) (n : ℕ) := z^n / (fac n * gc v n)
private def coeff (v : ℝ) (a b : ℕ) : ℝ :=
  Real.Gamma (v + a + b + 1) / (fac a * fac b * gc v a * gc v b)

private theorem hpower (x : ℝ) : HasSum (powerTerm x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

private theorem hdiag {v : ℝ} (hv : 0 < v) (z : ℝ) :
    Summable (diagTerm v z) := by
  let G := Real.Gamma (v+1)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith)
  have hf (n : ℕ) : (1:ℝ) ≤ fac n := by
    unfold fac
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hg (n : ℕ) : G ≤ gc v n :=
    (le_mul_of_one_le_right hG.le (hf n)).trans (gamma_factorial_le hv.le n)
  apply Summable.of_abs
  apply Summable.of_nonneg_of_le (fun i => abs_nonneg _)
    (fun n => ?_) ((hpower |z|).summable.mul_left G⁻¹)
  have hfn : 0 < fac n := lt_of_lt_of_le zero_lt_one (hf n)
  have hgn : 0 < gc v n := hG.trans_le (hg n)
  rw [diagTerm, abs_div, abs_pow, abs_of_pos (mul_pos hfn hgn)]
  unfold powerTerm
  calc
    _ ≤ |z|^n / (fac n * G) := div_le_div_of_nonneg_left (by positivity)
          (mul_pos hfn hG) (mul_le_mul_of_nonneg_left (hg n) hfn.le)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

private abbrev Slots := Σ ab : ℕ × ℕ, Fin (min ab.1 ab.2 + 1)

/-- The common diagonal index, removed in both factors. -/
private def slotsEquiv : Slots ≃ (ℕ × ℕ) × ℕ where
  toFun := fun ⟨(a,b),k⟩ => ((a-k.val,b-k.val),k.val)
  invFun := fun ⟨(i,j),k⟩ => ⟨(i+k,j+k),⟨k,by omega⟩⟩
  left_inv := by
    rintro ⟨⟨a,b⟩,⟨k,hk⟩⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ a by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ b by omega)
    refine Sigma.ext (by simp [Nat.add_comm]) ?_
    exact (Fin.heq_ext_iff (by simp [Nat.add_comm])).2 rfl
  right_inv := by rintro ⟨⟨i,j⟩,k⟩; simp

private theorem tripleHasSum {v : ℝ} (hv : 0 < v) (x y : ℝ) :
    HasSum (fun p : (ℕ × ℕ) × ℕ =>
      (powerTerm x p.1.1 * powerTerm y p.1.2) * diagTerm v (x*y) p.2)
      ((Real.exp x * Real.exp y) * ∑' k, diagTerm v (x*y) k) := by
  have hx := hpower x
  have hy := hpower y
  have hd := hdiag hv (x*y)
  have hp := summable_mul_of_summable_norm hx.summable.norm hy.summable.norm
  have hpq := summable_mul_of_summable_norm hp.norm hd.norm
  have e : (∑' p : (ℕ × ℕ) × ℕ,
      (powerTerm x p.1.1 * powerTerm y p.1.2) * diagTerm v (x*y) p.2) =
      (Real.exp x * Real.exp y) * ∑' k, diagTerm v (x*y) k := by
    rw [← hx.tsum_eq, ← hy.tsum_eq,
      tsum_mul_tsum_of_summable_norm hx.summable.norm hy.summable.norm,
      tsum_mul_tsum_of_summable_norm hp.norm hd.norm]
  rw [← e]
  exact hpq.hasSum

private theorem coefficientHasSum {v : ℝ} (hv : 0 < v) (x y : ℝ) :
    HasSum (fun ab : ℕ × ℕ => x^ab.1 * y^ab.2 * coeff v ab.1 ab.2)
      ((Real.exp x * Real.exp y) * ∑' k, diagTerm v (x*y) k) := by
  classical
  let F := fun p : (ℕ × ℕ) × ℕ =>
    (powerTerm x p.1.1 * powerTerm y p.1.2) * diagTerm v (x*y) p.2
  have h := (slotsEquiv.hasSum_iff (f := F)).2 (tripleHasSum hv x y)
  apply h.sigma
  rintro ⟨a,b⟩
  change HasSum (fun k : Fin (min a b + 1) =>
      (powerTerm x (a-k.val) * powerTerm y (b-k.val)) * diagTerm v (x*y) k.val)
        (x^a * y^b * coeff v a b)
  refine Eq.subst (motive := fun c => HasSum
    (fun k : Fin (min a b + 1) => (powerTerm x (a-k.val) * powerTerm y (b-k.val)) *
      diagTerm v (x*y) k.val) c) ?_ (hasSum_fintype _)
  change (∑ k : Fin (min a b + 1), (powerTerm x (a-k.val) * powerTerm y (b-k.val)) *
    diagTerm v (x*y) k.val) = x^a * y^b * coeff v a b
  have hc : coeff v a b =
      ∑ k : Fin (min a b + 1), weberSummand v a b k.val := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (weberCoefficient (by linarith : -1 < v) a b).symm
  rw [hc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hka : k.val ≤ a := by have := k.isLt; omega
  have hkb : k.val ≤ b := by have := k.isLt; omega
  have hxa : x^(a-k.val)*x^k.val = x^a := by rw [← pow_add, Nat.sub_add_cancel hka]
  have hyb : y^(b-k.val)*y^k.val = y^b := by rw [← pow_add, Nat.sub_add_cancel hkb]
  unfold powerTerm diagTerm fac gc weberSummand
  rw [mul_pow, ← hxa, ← hyb]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private def pref (v u p q : ℝ) := (p*q/u)^v / (2*u)
private def radialTerm (v u r s : ℝ) (ab : ℕ × ℕ) (t : ℝ) :=
  Real.exp (-u*t^2) * modifiedBesselTerm v (r*t) ab.1 *
      modifiedBesselTerm v (s*t) ab.2 * t
private def signedTerm (v u r s : ℝ) (ab : ℕ × ℕ) (t : ℝ) :=
  ((-1:ℝ)^ab.1 * (-1)^ab.2) * radialTerm v u r s ab t

private def momentPower (v : ℝ) (a b : ℕ) := 2*(v+(a:ℝ)+b)+1
private def monomialCoeff (v p q : ℝ) (a b : ℕ) :=
  p^(v+2*(a:ℝ)) * q^(v+2*(b:ℝ)) / (fac a * fac b * gc v a * gc v b)

private theorem radialTerm_eq {v u r s t : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (a b : ℕ) :
    radialTerm v u r s (a,b) t = monomialCoeff v (r/2) (s/2) a b *
      (t^(momentPower v a b) * Real.exp (-u*t^2)) := by
  unfold radialTerm modifiedBesselTerm monomialCoeff fac gc momentPower
  dsimp only
  rw [show r*t/2 = r/2*t by ring, show s*t/2 = s/2*t by ring,
    Real.mul_rpow (by positivity : 0 ≤ r/2) ht.le,
    Real.mul_rpow (by positivity : 0 ≤ s/2) ht.le,
    show 2*(v+(a:ℝ)+b)+1 = ((v+2*(a:ℝ))+(v+2*(b:ℝ)))+1 by ring,
    Real.rpow_add ht ((v+2*(a:ℝ))+(v+2*(b:ℝ))) 1,
    Real.rpow_add ht (v+2*(a:ℝ)) (v+2*(b:ℝ)), Real.rpow_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Every term of the unsigned product series is integrable on the radial ray. -/
theorem weber_integrable_term {v u r s : ℝ} (hv : 0 < v) (hu : 0 < u)
    (hr : 0 < r) (hs : 0 < s) (a b : ℕ) :
    IntegrableOn (fun t => Real.exp (-u*t^2) * modifiedBesselTerm v (r*t) a *
      modifiedBesselTerm v (s*t) b * t) (Ioi (0:ℝ)) := by
  have hp : -1 < momentPower v a b := by
    unfold momentPower; linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_sq hu hp).const_mul
    (monomialCoeff v (r/2) (s/2) a b)) (fun t ht => ?_) measurableSet_Ioi
  exact (radialTerm_eq hr hs ht a b).symm

private theorem scalePower (p : ℝ) (hp : 0 < p) (v : ℝ) (k : ℕ) :
    p^(v+2*(k:ℝ)) = p^v * (p^2)^k := by
  rw [Real.rpow_add hp, show (2:ℝ)*(k:ℝ) = ((2*k:ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul]

private theorem radial_moment {v u r s : ℝ} (hv : 0 < v) (hu : 0 < u)
    (hr : 0 < r) (hs : 0 < s) (a b : ℕ) :
    ∫ t in Ioi (0:ℝ), radialTerm v u r s (a,b) t =
       pref v u (r/2) (s/2) * ((((r/2)^2/u)^a * ((s/2)^2/u)^b) * coeff v a b) := by
  let h := momentPower v a b
  have hh : -1 < h := by
    dsimp [h,momentPower]; linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have he : (h+1)/2 = v+(a:ℝ)+b+1 := by dsimp [h,momentPower]; ring
  have hneg : -(h+1)/2 = -(v+(a:ℝ)+b+1) := by linarith
  have hg := integral_rpow_mul_exp_neg_mul_rpow (p := (2:ℝ)) (q := h) (b := u)
      (by norm_num) hh hu
  rw [he,hneg] at hg
  simp only [Real.rpow_two] at hg
  calc
    _ = ∫ t in Ioi (0:ℝ), monomialCoeff v (r/2) (s/2) a b *
          (t^h * Real.exp (-u*t^2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => radialTerm_eq hr hs ht a b
    _ = _ := by
      rw [integral_const_mul, hg]
      unfold monomialCoeff pref coeff
      rw [scalePower _ (by positivity : 0 < r/2), scalePower _ (by positivity : 0 < s/2),
        Real.rpow_neg hu.le, Real.rpow_add hu, Real.rpow_add hu, Real.rpow_add hu,
        Real.rpow_one, Real.rpow_natCast, Real.rpow_natCast,
        Real.div_rpow (by positivity) hu.le, Real.mul_rpow (by positivity) (by positivity),
        div_pow, div_pow]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring_nf
      simp only [one_div]
      ring

private theorem abs_signed {v u r s : ℝ} (hv : 0 < v) (hr : 0 < r) (hs : 0 < s)
    (a b : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖signedTerm v u r s (a,b) t‖ = radialTerm v u r s (a,b) t := by
  have hn : 0 ≤ radialTerm v u r s (a,b) t := by
    unfold radialTerm
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (modifiedBesselTerm_nonneg (by linarith) (mul_nonneg hr.le ht.le) a))
      (modifiedBesselTerm_nonneg (by linarith) (mul_nonneg hs.le ht.le) b)) ht.le
  simp [signedTerm, Real.norm_eq_abs, abs_of_nonneg hn]

private theorem signed_eq (v u r s : ℝ) (ab : ℕ × ℕ) (t : ℝ) :
    signedTerm v u r s ab t = Real.exp (-u*t^2) * besselTerm v (r*t) ab.1 *
       besselTerm v (s*t) ab.2 * t := by
  unfold signedTerm radialTerm besselTerm
  ring

/-- Absolute summability of the Gaussian integrals, not just pointwise summability
of the Bessel series. The index is the full product of the two series indices. -/
theorem weber_summable_integral_norm {v u r s : ℝ} (hv : 0 < v) (hu : 0 < u)
    (hr : 0 < r) (hs : 0 < s) :
    Summable (fun ab : ℕ × ℕ => ∫ t in Ioi (0:ℝ),
      ‖Real.exp (-u*t^2) * besselTerm v (r*t) ab.1 * besselTerm v (s*t) ab.2 * t‖) := by
  apply ((coefficientHasSum hv ((r/2)^2/u) ((s/2)^2/u)).summable.mul_left
    (pref v u (r/2) (s/2))).congr
  rintro ⟨a,b⟩
  rw [← radial_moment hv hu hr hs a b]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (abs_signed (u := u) hv hr hs a b ht).symm.trans
    (congrArg norm (signed_eq v u r s (a,b) t))

private theorem diagToI {v z : ℝ} (hv : 0 < v) (hz : 0 < z) :
    z^v * (∑' k, diagTerm v (z^2) k) = modifiedBesselI v (2*z) := by
  rw [← (hdiag hv (z^2)).tsum_mul_left]
  apply tsum_congr
  intro k
  unfold diagTerm gc fac modifiedBesselTerm
  rw [show (2*z)/2 = z by ring, scalePower z hz]
  ring
/-- Weber's second exponential integral at arbitrary positive real order.
The time is the coefficient of the Gaussian, not its inverse. -/
theorem weberIntegral {v u r s : ℝ} (hv : 0 < v) (hu : 0 < u)
    (hr : 0 < r) (hs : 0 < s) :
    ∫ t in Ioi (0:ℝ), Real.exp (-u*t^2) * besselJ v (r*t) * besselJ v (s*t) * t =
      Real.exp (-(r^2+s^2)/(4*u)) / (2*u) * modifiedBesselI v (r*s/(2*u)) := by
  let x := (r/2)^2/u
  let y := (s/2)^2/u
  let z := (r/2)*(s/2)/u
  let C := pref v u (r/2) (s/2)
  have hz : 0 < z := by dsimp [z]; positivity
  have ha (ab : ℕ × ℕ) :
      IntegrableOn (signedTerm v u r s ab) (Ioi (0:ℝ)) := by
    exact (weber_integrable_term hv hu hr hs ab.1 ab.2).const_mul _
  have hb : Summable (fun ab : ℕ × ℕ => ∫ t in Ioi (0:ℝ), ‖signedTerm v u r s ab t‖) := by
    simpa only [signed_eq] using weber_summable_integral_norm hv hu hr hs
  have hF := hasSum_integral_of_summable_integral_norm ha hb
  have hR := (coefficientHasSum hv (-x) (-y)).mul_left C
  have hident : (∫ t in Ioi (0:ℝ), ∑' ab : ℕ × ℕ, signedTerm v u r s ab t) =
      ∫ t in Ioi (0:ℝ), Real.exp (-u*t^2) * besselJ v (r*t) * besselJ v (s*t) * t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have h1 := (summable_besselTerm hv.le (mul_nonneg hr.le (mem_Ioi.mp ht).le)).norm
    have h2 := (summable_besselTerm hv.le (mul_nonneg hs.le (mem_Ioi.mp ht).le)).norm
    have hp := summable_mul_of_summable_norm h1 h2
    dsimp only
    rw [show Real.exp (-u*t^2) * besselJ v (r*t) * besselJ v (s*t) * t =
       (Real.exp (-u*t^2)*t) * (besselJ v (r*t)*besselJ v (s*t)) by ring]
    unfold besselJ
    rw [tsum_mul_tsum_of_summable_norm h1 h2, ← hp.tsum_mul_left]
    apply tsum_congr
    intro ab
    rw [signed_eq]; ring
  have hS := hR.congr_fun (g := fun ab : ℕ × ℕ => ∫ t in Ioi (0:ℝ), signedTerm v u r s ab t)
    (by
      rintro ⟨a,b⟩
      simp only [signedTerm,integral_const_mul]
      rw [radial_moment hv hu hr hs]
      change (-1:ℝ)^a * (-1)^b * (C*(x^a*y^b*coeff v a b)) =
          C*((-x)^a*(-y)^b*coeff v a b)
      rw [show -x = (-1)*x by ring, show -y = (-1)*y by ring, mul_pow, mul_pow]
      ring)
  rw [← hident, hF.unique hS]
  have hz2 : (-x)*(-y) = z^2 := by dsimp [x,y,z]; field_simp
  have hxy : -x + -y = -(r^2+s^2)/(4*u) := by dsimp [x,y]; field_simp; ring
  have hzarg : 2*z = r*s/(2*u) := by dsimp [z]; field_simp
  rw [hz2, ← Real.exp_add, hxy, ← hzarg, ← diagToI hv hz]
  change z^v/(2*u) * _ = _
  ring

end HearingTetrahedra.Wave.LocalModel
