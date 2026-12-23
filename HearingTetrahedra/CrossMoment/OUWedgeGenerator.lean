import HearingTetrahedra.CrossMoment.OUAngularLine
import HearingTetrahedra.CrossMoment.OUSpatialTaylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! # The Cartesian OU generator on wedge modes

On the slit plane, the imaginary part of z^m is the homogeneous angular
mode. The cancellation in its two Cartesian second derivatives and Euler's
identity hold on that sheet. No derivative at the apex is
used. The same calculation applies to any smooth cutoff equal near the point.
The physical orientation is x₀ = r sin φ, x₁ = r cos φ.
-/
noncomputable section
namespace HearingTetrahedra.CrossMoment.OUWedgeGenerator
open Set Filter Polynomial OUStopped OUPolynomial OUAngularLine
open scoped Topology BigOperators Polynomial

def coord (x : Plane) : ℂ := (x 1:ℂ)+(x 0:ℂ)*Complex.I

def radiusVar (x : Plane) : ℝ := ((x 0)^2+(x 1)^2)/2

def direction (i : Fin 2) : ℂ := if i=0 then Complex.I else 1

def chart : Set Plane := coord ⁻¹' Complex.slitPlane

/-- Before any cutoff or extension, this is the separated solution on the
standard chart. Its values away from the chart are not used. -/
def mode (m : ℝ) (j : ℕ) (x : Plane) : ℝ :=
  A (m:ℂ) (coord x)*(eigenpoly m j).eval (radiusVar x)

@[simp] theorem coord_re (x : Plane) : (coord x).re = x 1 := by simp [coord,Complex.mul_re]
@[simp] theorem coord_im (x : Plane) : (coord x).im = x 0 := by simp [coord,Complex.mul_im]

private theorem coord_line (x : Plane) (i : Fin 2) (t : ℝ) :
    coord (x+t • axis i) = zline (coord x) (direction i) t := by
  fin_cases i <;> apply Complex.ext <;>
    simp [coord,zline,direction,axis,Complex.mul_re,Complex.mul_im]

private theorem radius_line (x : Plane) (i : Fin 2) (t : ℝ) :
    radiusVar (x+t • axis i) = radialLine (radiusVar x) (x i) t := by
  fin_cases i <;> simp [radiusVar,radialLine,axis] <;> ring

private theorem line_is_jet (m : ℝ) (j : ℕ) (x : Plane) (hx : x ∈ chart) (i : Fin 2) :
    let p := eigenpoly m j
    let s := radiusVar x
    let z := coord x
    let v := direction i
    LineJet (fun t : ℝ => mode m j (x+t • axis i)) 0
      (A1 (m:ℂ) z v*p.eval s + A (m:ℂ) z*(p.derivative.eval s*x i))
      (A2 (m:ℂ) z v*p.eval s+2*A1 (m:ℂ) z v*(p.derivative.eval s*x i)+
        A (m:ℂ) z*(p.derivative.derivative.eval s*(x i)^2+p.derivative.eval s)) := by
  dsimp only
  simpa only [mode,coord_line,radius_line] using
    product_jet (m:ℂ) (coord x) (direction i) hx (eigenpoly m j) (radiusVar x) (x i)

private theorem axis_deriv_on {V : Set Plane} (hV : IsOpen V) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ 3 f V) (x : Plane) (hx : x ∈ V) (v : Plane) (n : ℕ) (hn : n ≤ 3) :
    iteratedDeriv n (fun t : ℝ => f (x+t • v)) 0 = iteratedFDeriv ℝ n f x (fun _ => v) := by
  let T : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let G := fun w : Plane => f (x+w)
  let S : Set Plane := (fun w : Plane => x+w) ⁻¹' V
  have oS : IsOpen S := hV.preimage (continuous_const.add continuous_id)
  have op : IsOpen (T ⁻¹' S) := oS.preimage T.continuous
  have h0 : T 0 ∈ S := by simpa [S] using hx
  have hg : ContDiffOn ℝ 3 G S := hf.comp (contDiff_const.add contDiff_id).contDiffOn
    (fun _ hw => hw)
  have ider := T.iteratedFDerivWithin_comp_right hg oS.uniqueDiffOn op.uniqueDiffOn h0
    (i:=n) (by exact_mod_cast hn)
  rw [iteratedFDerivWithin_of_isOpen n op h0,iteratedFDerivWithin_of_isOpen n oS h0] at ider
  change iteratedDeriv n (G ∘ T) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,ider]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,G,T,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,zero_smul,one_smul,
    iteratedFDeriv_comp_add_left,add_zero]

/-- Euler's radial first-order term and the two second derivatives are
computed using coordinate-line jets of the mode or of any extension
agreeing with the mode on a neighborhood. -/
private theorem pointwise_generator {V : Set Plane} (hV : IsOpen V) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ 3 f V) (m : ℝ) (j : ℕ) (x : Plane) (hx : x ∈ chart) (hxV : x ∈ V)
    (heq : f =ᶠ[𝓝 x] mode m j) :
    traceHessian (hessian f x)-driftPair x (gradient f x) = -(m+2*(j:ℝ))*f x := by
  let p := eigenpoly m j
  let s := radiusVar x
  let z := coord x
  let c := A (m:ℂ) z
  let a := fun i => A1 (m:ℂ) z (direction i)
  let b := fun i => A2 (m:ℂ) z (direction i)
  have matchLine (i : Fin 2) : (fun t : ℝ => f (x+t • axis i)) =ᶠ[𝓝 0]
      (fun t : ℝ => mode m j (x+t • axis i)) := by
    have cont : Continuous (fun t : ℝ => x+t • axis i) := by fun_prop
    have lim : Tendsto (fun t : ℝ => x+t • axis i) (𝓝 0) (𝓝 x) := by
      have h : Tendsto (fun t : ℝ => x+t • axis i) (𝓝 0) (𝓝 (x+(0:ℝ) • axis i)) := cont.tendsto 0
      simpa only [zero_smul,add_zero] using h
    exact heq.comp_tendsto lim
  have gval (i : Fin 2) : gradient f x i = a i*p.eval s+c*(p.derivative.eval s*x i) := by
    calc
      _ = iteratedFDeriv ℝ 1 f x (fun _ => axis i) := by simp [gradient]
      _ = iteratedDeriv 1 (fun t : ℝ => f (x+t • axis i)) 0 :=
        (axis_deriv_on hV hf x hxV _ 1 (by decide)).symm
      _ = _ := ((matchLine i).iteratedDeriv_eq 1).trans (by
        simpa only [iteratedDeriv_one] using (line_is_jet m j x hx i).first.deriv)
  have hval (i : Fin 2) : hessian f x i i = b i*p.eval s+
      2*a i*(p.derivative.eval s*x i)+c*(p.derivative.derivative.eval s*(x i)^2+p.derivative.eval s) := by
    calc
      _ = iteratedFDeriv ℝ 2 f x (fun _ => axis i) := by rw [iteratedFDeriv_two_apply]; rfl
      _ = iteratedDeriv 2 (fun t : ℝ => f (x+t • axis i)) 0 :=
        (axis_deriv_on hV hf x hxV _ 2 (by decide)).symm
      _ = _ := ((matchLine i).iteratedDeriv_eq 2).trans (by
        change iteratedDeriv (1+1) (fun t : ℝ => mode m j (x+t • axis i)) 0 = _
        rw [iteratedDeriv_succ,iteratedDeriv_one]
        exact (line_is_jet m j x hx i).second.deriv)
  have zm : z ≠ 0 := Complex.slitPlane_ne_zero hx
  have hem : x 0*a 0+x 1*a 1 = m*c := by
    simpa [a,c,z,direction,add_comm] using euler m (coord x) zm
  have hha : b 0+b 1=0 := by simpa [b,direction,add_comm] using harmonic (m:ℂ) z
  have hr : (x 0)^2+(x 1)^2 = 2*s := by dsimp only [s,radiusVar]; ring
  have hp := congrArg (fun q : ℝ[X] => q.eval s) (radialOp_eigenpoly m j)
  change (radialOp m p).eval s = (Polynomial.C (-(m+2*(j:ℝ)))*p).eval s at hp
  simp only [radialOp,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X] at hp
  have fv : f x = c*p.eval s := heq.self_of_nhds
  simp only [traceHessian,driftPair,Fin.sum_univ_two,hval,gval,fv]
  linear_combination (p.eval s)*hha + (2*p.derivative.eval s-p.eval s)*hem + c*hp +
    c*(p.derivative.derivative.eval s-p.derivative.eval s)*hr

/-- The same identity supplies the local generator for any globally
smooth annular extension agreeing with the germ on the guard. -/
theorem cutoff_generator {f : Plane → ℝ} (hf : ContDiff ℝ 3 f) (m : ℝ) (j : ℕ)
    {x : Plane} (hx : x ∈ chart) (heq : f =ᶠ[𝓝 x] mode m j) :
    traceHessian (hessian f x)-driftPair x (gradient f x) = -(m+2*(j:ℝ))*f x :=
  pointwise_generator isOpen_univ hf.contDiffOn m j x hx (mem_univ _) heq

/-- Exact identification of the principal-power representation with the
real separated wave. Here the norm is the complex plane's Euclidean norm. -/
theorem mode_polar (m : ℝ) (j : ℕ) (x : Plane) : mode m j x =
    ‖coord x‖^m * Real.sin ((coord x).arg*m) * (eigenpoly m j).eval (radiusVar x) := by
  rw [mode,A,Complex.cpow_ofReal_im]

/-- Both open rays are Dirichlet zeros at the physical angular orders. -/
theorem mode_wall {θ : ℝ} (hθ : θ ≠ 0) (k j : ℕ) (x : Plane)
    (hx : (coord x).arg = 0 ∨ (coord x).arg = θ) :
    mode ((k:ℝ)*Real.pi/θ) j x = 0 := by
  rw [mode_polar]
  rcases hx with h | h
  · simp [h]
  · rw [h,show θ*((k:ℝ)*Real.pi/θ) = (k:ℝ)*Real.pi by field_simp,
      Real.sin_nat_mul_pi,mul_zero,zero_mul]

end HearingTetrahedra.CrossMoment.OUWedgeGenerator
