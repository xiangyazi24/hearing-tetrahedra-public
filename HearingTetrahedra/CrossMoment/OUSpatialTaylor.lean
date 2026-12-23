import HearingTetrahedra.CrossMoment.OUCompensation
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # A spatial third-derivative construction for the OU step

The deterministic remainder is obtained from the scalar Lagrange formula
on the affine segment. 
-/
noncomputable section
namespace HearingTetrahedra.CrossMoment.OUStopped
open Set
open scoped BigOperators

/-- Coordinate vectors for the two variance-one Cartesian axes. -/
def axis (i : Fin 2) : Plane := Pi.single i 1

def gradient (f : Plane → ℝ) (x : Plane) (i : Fin 2) : ℝ :=
  fderiv ℝ f x (axis i)

def hessian (f : Plane → ℝ) (x : Plane) (i j : Fin 2) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (axis i) (axis j)

private theorem expand_plane (v : Plane) : v = v 0 • axis 0+v 1 • axis 1 := by
  funext i
  fin_cases i <;> simp [axis]

private theorem first_expand (f : Plane → ℝ) (x v : Plane) :
    iteratedFDeriv ℝ 1 f x (fun _ => v) = ∑ i, gradient f x i*v i := by
  rw [iteratedFDeriv_one_apply]
  calc
    _ = fderiv ℝ f x (v 0 • axis 0+v 1 • axis 1) := congrArg (fderiv ℝ f x) (expand_plane v)
    _ = _ := by simp [gradient,Fin.sum_univ_two,map_add,map_smul,smul_eq_mul,mul_comm]

private theorem second_expand (f : Plane → ℝ) (x v : Plane) :
    iteratedFDeriv ℝ 2 f x (fun _ => v) = ∑ i, ∑ j, hessian f x i j*(v i*v j) := by
  rw [iteratedFDeriv_two_apply]
  let B := fderiv ℝ (fderiv ℝ f) x
  calc
    _ = B (v 0 • axis 0+v 1 • axis 1) (v 0 • axis 0+v 1 • axis 1) :=
      congrArg (fun w : Plane => B w w) (expand_plane v)
    _ = _ := by
      simp only [B,hessian,Fin.sum_univ_two,map_add,map_smul,
        add_apply,smul_apply,smul_eq_mul]
      ring

/-- The n-th derivative of the scalar restriction inserts v in every slot.
This uses only the chain rule for composition with a linear map and exact
translation invariance. -/
private theorem line_deriv {f : Plane → ℝ} (hf : ContDiff ℝ 3 f) (x v : Plane)
    (n : ℕ) (hn : n ≤ 3) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ => f (x+s • v)) t =
      iteratedFDeriv ℝ n f (x+t • v) (fun _ => v) := by
  let T : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g := fun w : Plane => f (x+w)
  have hg : ContDiff ℝ 3 g := hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv n (g ∘ T) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,T.iteratedFDeriv_comp_right hg t (by exact_mod_cast hn)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,g,T,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul,
    iteratedFDeriv_comp_add_left]

private theorem scalar_lagrange (γ : ℝ → ℝ) (hγ : ContDiff ℝ 3 γ) :
    ∃ t ∈ Set.uIoo (0:ℝ) 1,
      γ 1-(γ 0+iteratedDeriv 1 γ 0+(1/2:ℝ)*iteratedDeriv 2 γ 0) =
        iteratedDeriv 3 γ t/6 := by
  let s := Set.uIcc (0:ℝ) 1
  have hn : (0:ℝ) ≠ 1 := by norm_num
  have atZero (k : ℕ) (hk : k ≤ 3) :
      iteratedDerivWithin k γ s 0 = iteratedDeriv k γ 0 := by
    have ck : ContDiff ℝ k γ := hγ.of_le (by exact_mod_cast hk)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hn) ck.contDiffAt left_mem_uIcc]
  have poly : taylorWithinEval γ 2 s 0 1 =
      γ 0+iteratedDeriv 1 γ 0+(1/2:ℝ)*iteratedDeriv 2 γ 0 := by
    rw [taylorWithinEval_succ γ 1 s 0 1,taylorWithinEval_succ γ 0 s 0 1,
      taylor_within_zero_eval,atZero 1 (by decide),atZero 2 (by decide)]
    norm_num [Nat.factorial,smul_eq_mul]
  obtain ⟨t,ht,E⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) hn hγ.contDiffOn
  refine ⟨t,ht,?_⟩
  rw [←poly]
  calc
    _ = iteratedDeriv (2+1) γ t * ((1:ℝ)-0)^(2+1) / (Nat.factorial (2+1):ℝ) := E
    _ = _ := by norm_num [Nat.factorial]

private theorem plane_l1 (v : Plane) : ‖v‖ ≤ ∑ i, |v i| := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).mpr
  intro i
  simpa only [Real.norm_eq_abs] using
    (Finset.single_le_sum (s:=(Finset.univ : Finset (Fin 2)))
      (f:=fun j => |v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))

/-- The sharp scalar factor 1/6 is retained. Only a global C³ extension
and a uniform third Fréchet derivative bound are used. -/
theorem spatial_taylor {f : Plane → ℝ} (hf : ContDiff ℝ 3 f) {K : ℝ}
    (hK : 0 ≤ K) (hthird : ∀ y, ‖iteratedFDeriv ℝ 3 f y‖ ≤ K) (x y : Plane) :
    |f y-spatialJet x y (f x) (gradient f x) (hessian f x)| ≤
      (K/6)*(∑ i, |y i-x i|)^3 := by
  let v := y-x
  let γ := fun t : ℝ => f (x+t • v)
  have hγ : ContDiff ℝ 3 γ := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨t,_,E⟩ := scalar_lagrange γ hγ
  have e0 : γ 0 = f x := by simp [γ]
  have e1 : γ 1 = f y := by simp [γ,v]
  have d1 : iteratedDeriv 1 γ 0 = ∑ i, gradient f x i*v i := by
    simpa only [γ,line_deriv hf x v 1 (by decide),zero_smul,add_zero] using first_expand f x v
  have d2 : iteratedDeriv 2 γ 0 = ∑ i, ∑ j, hessian f x i j*(v i*v j) := by
    simpa only [γ,line_deriv hf x v 2 (by decide),zero_smul,add_zero] using second_expand f x v
  have d3 : |iteratedDeriv 3 γ t| ≤ K*(∑ i, |v i|)^3 := by
    rw [show iteratedDeriv 3 γ t = _ from line_deriv hf x v 3 (by decide) t]
    have M := (iteratedFDeriv ℝ 3 f (x+t • v)).le_opNorm (fun _ : Fin 3 => v)
    calc
      _ ≤ ‖iteratedFDeriv ℝ 3 f (x+t • v)‖*‖v‖^3 := by
        simpa only [Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using M
      _ ≤ K*(∑ i, |v i|)^3 := mul_le_mul (hthird _) (pow_le_pow_left₀ (norm_nonneg _) (plane_l1 v) 3)
        (pow_nonneg (norm_nonneg _) 3) hK
  rw [e0,e1,d1,d2] at E
  change |f y-(f x+(∑ i, gradient f x i*v i)+(1/2:ℝ)*∑ i, ∑ j, hessian f x i j*(v i*v j))| ≤ _
  rw [E,abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
  calc
    _ ≤ (K*(∑ i, |v i|)^3)/6 := div_le_div_of_nonneg_right d3 (by norm_num)
    _ = _ := by change (K*(∑ i, |v i|)^3)/6 = (K/6)*(∑ i, |v i|)^3; ring

/-- The jet data with all its bounds. The generator equation and
compact-guard norm estimates are supplied for the Cartesian derivatives. -/
theorem guardJets_of_contDiff {D : Set Plane} {lam R K M : ℝ} {f : Plane → ℝ}
    (hf : ContDiff ℝ 3 f) (hK : 0 ≤ K) (hthird : ∀ y, ‖iteratedFDeriv ℝ 3 f y‖ ≤ K)
    (radius : ∀ x ∈ D, ∀ i, |x i| ≤ R) (value : ∀ x ∈ D, |f x| ≤ M)
    (driftBound : ∀ x ∈ D, |driftPair x (gradient f x)| ≤ M)
    (radialBound : ∀ x ∈ D, |radialHessian x (hessian f x)| ≤ M)
    (traceBound : ∀ x ∈ D, |traceHessian (hessian f x)| ≤ M)
    (generator : ∀ x ∈ D, traceHessian (hessian f x)-driftPair x (gradient f x) = -lam*f x) :
    GuardJets D lam R (K/6) M f (gradient f) (hessian f) where
  radius := radius
  value := value
  driftBound := driftBound
  radialBound := radialBound
  traceBound := traceBound
  generator := generator
  remainder := fun x _ y => spatial_taylor hf hK hthird x y

end HearingTetrahedra.CrossMoment.OUStopped
