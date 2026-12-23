import HearingTetrahedra.CrossMoment.OUStopped
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration

/-! # Exact integration of the quadratic OU Taylor polynomial

The marginals and mixed moment are derived from the product law, and the
ordinary pointwise cubic Taylor remainder is integrated against that law.
-/

noncomputable section
namespace HearingTetrahedra.CrossMoment.OUStopped

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

def drift (h : ℝ) : ℝ := Real.exp (-h)-1
def spread (h : ℝ) : ℝ := Real.sqrt (1-Real.exp (-2*h))

/-- Displacement in one coordinate at a finite OU step. -/
def delta (h : ℝ) (x z : Plane) (i : Fin 2) : ℝ := drift h*x i + spread h*z i

theorem delta_eq (h : ℝ) (x z : Plane) (i : Fin 2) :
    delta h x z i = jump h x z i - x i := by simp only [jump,delta,drift,spread]; ring

private theorem coord_lp (i : Fin 2) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun z : Plane => z i) p noise :=
  (memLp_id_gaussianReal' (μ:=0) (v:=1) p hp).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i)

theorem coord_mean (i : Fin 2) : (∫ z, z i ∂noise) = 0 :=
  ((measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i).hasLaw.integral_eq).trans
    integral_id_gaussianReal

theorem coord_second (i j : Fin 2) :
    (∫ z, z i*z j ∂noise) = if i=j then 1 else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    have H := variance_fun_id_gaussianReal (μ:=(0:ℝ)) (v:=(1:ℝ≥0))
    rw [variance_eq_integral measurable_id'.aemeasurable] at H
    have H' : (∫ t : ℝ, t^2 ∂gaussianReal 0 1) = 1 := by
      simpa [integral_id_gaussianReal] using H
    have M := (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i).hasLaw
    calc
      _ = ∫ t : ℝ, t^2 ∂gaussianReal 0 1 := by
        have h := M.integral_comp (f:=fun t : ℝ => t^2) (by fun_prop)
        simp only [Function.comp_def,Function.eval,pow_two] at h ⊢
        exact h
      _ = _ := by simpa using H'
  · have H := (iIndepFun_pi (μ:=fun _ : Fin 2 => gaussianReal 0 1)
        (X:=fun _ => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)).indepFun hij
    simpa only [id_eq,coord_mean,zero_mul,if_neg hij] using
      H.integral_fun_mul_eq_mul_integral
        (coord_lp i 2 (by norm_num)).aestronglyMeasurable
        (coord_lp j 2 (by norm_num)).aestronglyMeasurable

private theorem coord_int (i : Fin 2) : Integrable (fun z : Plane => z i) noise :=
  (coord_lp i 2 (by norm_num)).integrable (by norm_num)

private theorem delta_lp (h : ℝ) (x : Plane) (i : Fin 2) :
    MemLp (fun z => delta h x z i) 2 noise :=
  (memLp_const (drift h*x i)).add ((coord_lp i 2 (by norm_num)).const_mul _)

theorem delta_mean (h : ℝ) (x : Plane) (i : Fin 2) :
    (∫ z, delta h x z i ∂noise) = drift h*x i := by
  simp only [delta,integral_add (integrable_const _) ((coord_int i).const_mul _),
    integral_const_mul,coord_mean,mul_zero,add_zero]
  simp

theorem delta_second (h : ℝ) (x : Plane) (i j : Fin 2) :
    (∫ z, delta h x z i*delta h x z j ∂noise) =
      drift h*x i*(drift h*x j) + spread h^2*(if i=j then 1 else 0) := by
  let a := drift h*x i
  let b := drift h*x j
  let c := spread h
  have hprod (z : Plane) : delta h x z i*delta h x z j =
      (a*b + (a*c)*z j + (b*c)*z i) + c^2*(z i*z j) := by
    unfold a b c delta
    ring
  have i0 := (integrable_const (a*b) : Integrable (fun _ : Plane => a*b) noise)
  have i1 := (coord_int j).const_mul (a*c)
  have i2 := (coord_int i).const_mul (b*c)
  have i3 : Integrable (fun z : Plane => c^2*(z i*z j)) noise :=
    ((coord_lp i 2 (by norm_num)).integrable_mul (coord_lp j 2 (by norm_num))).const_mul (c^2)
  have i01 : Integrable (fun z : Plane => a*b + (a*c)*z j) noise := i0.add i1
  have i012 : Integrable (fun z : Plane => a*b + (a*c)*z j + (b*c)*z i) noise := i01.add i2
  simp_rw [hprod]
  rw [integral_add i012 i3,integral_add i01 i2,integral_add i0 i1]
  simp [a,b,c,integral_const_mul,coord_mean,coord_second]

/-- Quadratic expansion in the displacement. -/
def jet (h : ℝ) (x : Plane) (f : ℝ) (g : Plane) (H : Fin 2 → Fin 2 → ℝ)
    (z : Plane) : ℝ :=
  f + (∑ i, g i*delta h x z i) + (1/2:ℝ) *
    ∑ i, ∑ j, H i j*(delta h x z i*delta h x z j)

def driftPair (x g : Plane) : ℝ := ∑ i, g i*x i
def radialHessian (x : Plane) (H : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j*(x i*x j)
def traceHessian (H : Fin 2 → Fin 2 → ℝ) : ℝ := ∑ i, H i i

def prediction (h : ℝ) (x : Plane) (f : ℝ) (g : Plane) (H : Fin 2 → Fin 2 → ℝ) : ℝ :=
  f + drift h*driftPair x g +
    (drift h^2*radialHessian x H + spread h^2*traceHessian H)/2

private theorem linInt (h : ℝ) (x g : Plane) (i : Fin 2) :
    Integrable (fun z => g i*delta h x z i) noise :=
  ((delta_lp h x i).integrable (by norm_num)).const_mul _

private theorem quadInt (h : ℝ) (x : Plane) (H : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    Integrable (fun z => H i j*(delta h x z i*delta h x z j)) noise :=
  ((delta_lp h x i).integrable_mul (delta_lp h x j)).const_mul _

theorem jet_integrable (h : ℝ) (x : Plane) (f : ℝ) (g : Plane) (H : Fin 2 → Fin 2 → ℝ) :
    Integrable (jet h x f g H) noise :=
  ((integrable_const f).add (integrable_finsetSum _ (fun i _ => linInt h x g i))).add
    ((integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => quadInt h x H i j))).const_mul _)

theorem jet_mean (h : ℝ) (x : Plane) (f : ℝ) (g : Plane) (H : Fin 2 → Fin 2 → ℝ) :
    (∫ z, jet h x f g H z ∂noise) = prediction h x f g H := by
  let il := integrable_finsetSum Finset.univ (fun i _ => linInt h x g i)
  have iq (i : Fin 2) := integrable_finsetSum Finset.univ (fun j _ => quadInt h x H i j)
  let iq' := integrable_finsetSum Finset.univ (fun i _ => iq i)
  have iqeq (i : Fin 2) : (∫ z, ∑ j, H i j*(delta h x z i*delta h x z j) ∂noise) =
      ∑ j, ∫ z, H i j*(delta h x z i*delta h x z j) ∂noise :=
    integral_finsetSum _ (fun j _ => quadInt h x H i j)
  have h1 : Integrable (fun z => f + ∑ i, g i*delta h x z i) noise := (integrable_const f).add il
  have h2 : Integrable (fun z => (1/2:ℝ) * ∑ i, ∑ j, H i j*(delta h x z i*delta h x z j)) noise :=
    iq'.const_mul _
  unfold jet
  rw [integral_add h1 h2,integral_add (integrable_const f) il,integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => linInt h x g i),
    integral_finsetSum Finset.univ (fun i _ => iq i)]
  simp_rw [iqeq]
  simp [prediction,driftPair,radialHessian,traceHessian,Fin.sum_univ_two,
    integral_const_mul,delta_mean,delta_second]; ring

/-- Time-independent integrable envelope for the cubic displacement. -/
def cubicEnvelope (R : ℝ) (z : Plane) : ℝ := (∑ i, (R+2*|z i|))^3

theorem cubicEnvelope_integrable {R : ℝ} (hR : 0 ≤ R) : Integrable (cubicEnvelope R) noise := by
  have row (i : Fin 2) : MemLp (fun z : Plane => R+2*|z i|) 3 noise := by
    exact (memLp_const (μ:=noise) (p:=(3:ℝ≥0∞)) R).add (((coord_lp i 3 (by norm_num)).norm).const_mul 2)
  have sum : MemLp (fun z : Plane => ∑ i, (R+2*|z i|)) 3 noise := by
    simp only [Fin.sum_univ_two]
    exact (row 0).add (row 1)
  have pos (z : Plane) : 0 ≤ ∑ i, (R+2*|z i|) := Finset.sum_nonneg fun _ _ => by positivity
  have H := sum.integrable_norm_pow (p:=3) (by decide)
  simp only [Real.norm_eq_abs,abs_of_nonneg (pos _)] at H
  exact H

theorem abs_drift_le {h : ℝ} (hh : 0 ≤ h) : |drift h| ≤ h := by
  have ne := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)
  have lo := Real.add_one_le_exp (-h)
  rw [drift,abs_of_nonpos (sub_nonpos.mpr ne)]
  linarith

theorem spread_sq {h : ℝ} (hh : 0 ≤ h) : spread h ^ 2 = 1-Real.exp (-2*h) :=
  Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

theorem cubic_displacement_le {h R : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (_hR : 0 ≤ R)
    (x z : Plane) (hx : ∀ i, |x i| ≤ R) :
    (∑ i, |delta h x z i|)^3 ≤ (h*Real.sqrt h)*cubicEnvelope R z := by
  have hs := Real.sq_sqrt hh
  have r := Real.sqrt_nonneg h
  have hr : h ≤ Real.sqrt h := (sq_le_sq₀ hh r).mp (by nlinarith [mul_nonneg hh (sub_nonneg.mpr h1)])
  have bs : 0 ≤ spread h := Real.sqrt_nonneg _
  have lower := Real.add_one_le_exp (-2*h)
  have hb : spread h ≤ 2*Real.sqrt h := (sq_le_sq₀ bs (by positivity)).mp
    (by nlinarith only [spread_sq hh,hs,hh,lower])
  have dc (i : Fin 2) : |delta h x z i| ≤ Real.sqrt h*(R+2*|z i|) := by
    calc
      _ ≤ |drift h*x i|+|spread h*z i| := abs_add_le _ _
      _ = |drift h| * |x i|+(spread h)*|z i| := by rw [abs_mul,abs_mul,abs_of_nonneg bs]
      _ ≤ Real.sqrt h*R+(2*Real.sqrt h)*|z i| := add_le_add
        (mul_le_mul ((abs_drift_le hh).trans hr) (hx i) (abs_nonneg _) r)
        (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      _ = _ := by ring
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => dc i)
  rw [← Finset.mul_sum] at sum
  calc
    _ ≤ (Real.sqrt h*(∑ i, (R+2*|z i|)))^3 :=
      pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) sum 3
    _ = _ := by rw [mul_pow,show (Real.sqrt h)^3 = h*Real.sqrt h by rw [pow_succ,hs]]; rfl

/-- After subtracting the explicit jet prediction, the integrated ordinary
Taylor error is at most a constant independent of the mesh times h√h. -/
theorem jet_residual {h R L : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (hR : 0 ≤ R) (hL : 0 ≤ L)
    {f : Plane → ℝ} (hf : Test f) (x g : Plane) (H : Fin 2 → Fin 2 → ℝ)
    (hx : ∀ i, |x i| ≤ R)
    (tay : ∀ z, |f (jump h x z)-jet h x (f x) g H z| ≤ L*(∑ i, |delta h x z i|)^3) :
    |(∫ z, f (jump h x z) ∂noise)-prediction h x (f x) g H| ≤
      (L*(∫ z, cubicEnvelope R z ∂noise))*(h*Real.sqrt h) := by
  obtain ⟨B,_,bound⟩ := hf.2
  have jm : Measurable (fun z => jump h x z) := by unfold jump; fun_prop
  have jf : Integrable (fun z => f (jump h x z)) noise := (integrable_const B).mono'
    (hf.1.comp jm).aestronglyMeasurable (.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using bound (jump h x z))
  rw [←jet_mean,←integral_sub jf (jet_integrable h x (f x) g H)]
  calc
    _ ≤ ∫ z, |f (jump h x z)-jet h x (f x) g H z| ∂noise := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=noise)
        (fun z => f (jump h x z)-jet h x (f x) g H z))
    _ ≤ ∫ z, (L*(h*Real.sqrt h))*cubicEnvelope R z ∂noise :=
      integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        ((cubicEnvelope_integrable hR).const_mul _) (.of_forall fun z => by
          simpa only [mul_assoc] using (tay z).trans
            (mul_le_mul_of_nonneg_left (cubic_displacement_le hh h1 hR x z hx) hL))
    _ = _ := by rw [integral_const_mul]; ring

end HearingTetrahedra.CrossMoment.OUStopped
